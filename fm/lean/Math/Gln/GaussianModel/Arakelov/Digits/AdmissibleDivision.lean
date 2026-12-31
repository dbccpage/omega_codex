import Gln.GaussianModel.Arakelov.Digits.AdmissiblePolynomials

noncomputable section
namespace Arakelov
open Finset MvPolynomial Filter Digit
variable {R I ι : Type} [CommRing R] {u : I → ℕ} {n : ℕ}

namespace Digit

def mass (K : ℕ) (f : MvPolynomial (Fin n) ℤ) : ℕ := ∑ m ∈ f.support, (f.coeff m).natAbs * weight m ^ K

variable {K : ℕ} {f g : MvPolynomial (Fin n) ℤ}

theorem mass_eq {s} (h : f.support ⊆ s) : mass K f = ∑ m ∈ s, (f.coeff m).natAbs * weight m ^ K := sum_subset h (by simp +contextual)

theorem mass_add : mass K (f + g) ≤ mass K f + mass K g := by
  rw [mass_eq support_add, mass_eq (f := f) subset_union_left, mass_eq (f := g) subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun m _ => by rw [← add_mul]; gcongr; simpa using Int.natAbs_add_le ..

theorem mass_monomial (m : Fin n →₀ ℕ) (c) : mass K (monomial m c) = c.natAbs * weight m ^ K := by simp [mass_eq support_monomial_subset]

theorem mass_step {p q} {e : ℤ} (h : q ∈ g.support) (m : p + q ∈ f.support) (unit : e.natAbs = 1) (l : (f.coeff (p + q) + e * g.coeff q).natAbs < (f.coeff (p + q)).natAbs)
    (tail : ∑ r ∈ g.support.erase q, (g.coeff r).natAbs * weight r ^ K < weight q ^ K) : mass K (f + monomial p e * g) < mass K f := by
  have a : mass K (f + monomial (p + q) (e * g.coeff q)) + weight (p + q) ^ K ≤ mass K f := by
    rw [mass_eq (support_add.trans (union_subset subset_rfl (support_monomial_subset.trans (singleton_subset_iff.2 m)))), mass, ← sum_erase_add _ _ m,
      ← sum_erase_add _ _ m, add_assoc, ← add_one_mul]
    exact add_le_add (sum_le_sum fun r z => by simp [(ne_of_mem_erase z).symm]) (by gcongr; simpa using l)
  have b : mass K (∑ r ∈ g.support.erase q, monomial (p + r) (e * g.coeff r)) < weight (p + q) ^ K :=
    (le_sum_of_subadditive (mass K) (by simp [mass]) (fun _ _ => mass_add) ..).trans_lt <| by
      simp only [mass_monomial, weight_add, mul_pow, Int.natAbs_mul, unit, one_mul, mul_left_comm _ (weight p ^ K), ← mul_sum]
      exact Nat.mul_lt_mul_of_pos_left tail (pow_pos (weight_pos p) K)
  rw [g.as_sum, ← add_sum_erase _ _ h]
  simp only [mul_add, mul_sum, monomial_mul_monomial, ← add_assoc]
  exact mass_add.trans_lt (by omega)

theorem divide_int (J : Ideal (MvPolynomial (Fin n) ℤ)) {f : I → _} (h : Digits u f) (mem : ∀ i, f i ∈ J) :
    ∃ (α : Type) (_ : Fintype α) (g : α → J) (c : α → I → MvPolynomial (Fin n) ℤ), (∀ a, Digits u (c a)) ∧ ∀ i, f i = ∑ a, c a i * (g a).1 := by
  classical
  obtain ⟨s, low⟩ := exists_finite_below fun p : {p : J × _ // Leads p.2 p.1.1} => (p.1.2, (p.1.1.1.coeff p.1.2).natAbs)
  obtain ⟨K, pos, tail⟩ := ((eventually_ne_atTop 0).and (s.eventually_all.2 fun p _ => 
    eventually_weight (s := p.1.1.1.support.erase p.1.2) (fun q m => (mem_erase.1 m).imp_right (p.2.2 q)) (p.1.1.1.coeff · |>.natAbs))).exists
  have key (f) (m : f ∈ J) : ∃ c : s → MvPolynomial (Fin n) ℤ, (∀ a, HasGeneratedWeightLeCost (.range X) (c a) (mass K f ^ 2)) ∧ f = ∑ a, c a * a.1.1.1.1 := by
    induction e : mass K f using Nat.strong_induction_on generalizing f with | _ N ih
    subst e
    obtain rfl | z := eq_or_ne f 0
    · exact ⟨0, fun _ => HasGeneratedWeightLeCost.zero.le (by simp), by simp⟩
    obtain ⟨r, lead⟩ := exists_leads z
    obtain ⟨g, hg, l, l'⟩ := low ⟨(⟨f, m⟩, r), lead⟩
    obtain ⟨p, rfl : r = p + g.1.2⟩ := le_iff_exists_add'.1 l
    obtain ⟨e, unit, lt⟩ : ∃ e : ℤ, e.natAbs = 1 ∧ (f.coeff (p + g.1.2) + e * g.1.1.1.coeff g.1.2).natAbs < (f.coeff (p + g.1.2)).natAbs := by
      have := mem_support_iff.1 g.2.1
      by_contra! h
      have a := h 1 rfl; have b := h (-1) rfl
      dsimp only at l'; omega
    replace lt := mass_step g.2.1 lead.1 unit lt (tail g hg)
    obtain ⟨c, cost, eq⟩ := ih _ lt _ (add_mem m (J.mul_mem_left _ g.1.1.2)) rfl
    have : HasGeneratedWeightLeCost (.range X) (monomial p e) (mass K f) := by
      refine .le (m := e.natAbs * 2 ^ p.degree) (by simpa only [← eq_intCast C, C_mul_monomial, mul_one] using (HasGeneratedWeightLeCost.intCast e).mul (.monomial (R := ℤ) Set.mem_range_self p)) ?_
      rw [unit, one_mul]
      refine (le_weight p).trans (.trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) lead.1))
      exact ((Nat.le_mul_of_pos_right _ (weight_pos _)).trans ((weight_add ..).ge.trans (Nat.le_self_pow pos _))).trans (Nat.le_mul_of_pos_left _ (by simpa using lead.1))
    refine ⟨fun a => c a - if a = ⟨g, hg⟩ then monomial p e else 0, fun a => ((cost a).sub (n := mass K f) ?_).le (by nlinarith), ?_⟩
    · split; exacts [this, HasGeneratedWeightLeCost.zero.le (by simp)]
    · simp only [sub_mul, sum_sub_distrib, ← eq, ite_mul, zero_mul]; rw [sum_eq_single ⟨g, hg⟩] <;> simp +contextual
  choose c cost e using fun i => key _ (mem i)
  suffices few : HasFewDigits u (mass K <| f ·) from ⟨s, _, (·.1.1.1), fun a i => c i a, fun a => .cost_digits_of_hasFewDigits (Set.finite_range X) (few.pow 2) (cost · a), e⟩
  have ints {I : Type} {u : I → ℕ} {f : I → ℤ} (h : Digits u f) : HasFewDigits u (f · |>.natAbs) := by
    obtain ⟨S, n, fin, few, h⟩ := h.cost
    obtain ⟨c, l⟩ := (fin.image Int.natAbs).bddAbove
    have {f : ℤ} {n} (h : HasGeneratedWeightLeCost ∅ f n) : f.natAbs ≤ n := by
      induction h with
      | mul _ _ a b => exact Int.natAbs_mul .. ▸ Nat.mul_le_mul a b
      | mem m => exact m.elim
      | _ => omega
    exact (few.pow (c + 1)).mono fun i => this ((h i).map (.id _) fun s m => (HasGeneratedWeightLeCost.intCast s).le (((l ⟨s, m, rfl⟩).trans c.le_succ).trans Nat.lt_two_pow_self.le))
  obtain ⟨C, l⟩ := (ints ((h.comp Sigma.fst).coeff fun p : Σ i, (f i).support => p.2)).mul ((((h.degree.mul _).pow 2).mono fun _ => weight_le _).pow K)
  exact (h.support.mul ⟨C, fun _ => le_rfl⟩).mono fun i => sum_le_card_nsmul _ _ _ fun m z => l ⟨i, m, z⟩

end Digit

theorem Digits.ideal {J : Ideal R} {f : I → R} (h : Digits u f) (m : ∀ i, f i ∈ J) :
    ∃ (α : Type) (_ : Fintype α) (g : α → J) (c : α → I → R), (∀ a, Digits u (c a)) ∧ ∀ i, f i = ∑ a, c a i * (g a).1 := by
  obtain ⟨S, N, fin, few, h⟩ := h.cost
  obtain ⟨n, s, -, rfl⟩ := fin.fin_param
  let φ := eval₂Hom (Int.castRingHom R) s
  choose p cost e using fun i => HasGeneratedWeightLeCost.lift φ (S := .range X) ((h i).mono (Set.range_subset_iff.2 fun j => ⟨X j, by simp [φ]⟩))
  obtain ⟨α, _, g, c, h, k⟩ := divide_int (J.comap φ) (.cost_digits_of_hasFewDigits (Set.finite_range X) few cost) (by simp [e, m])
  exact ⟨α, ‹_›, fun a => ⟨_, (g a).2⟩, _, fun a => (h a).map φ, fun i => by simp [← e, k]⟩

theorem Digits.divide [Finite ι] {K : Submodule R (ι → R)} {f : I → ι → R} (h : ∀ j, Digits u (f · j)) (m : ∀ i, f i ∈ K) :
    ∃ (n : ℕ) (g : Fin n → K) (c : Fin n → I → R), (∀ p, Digits u (c p)) ∧ ∀ i, f i = ∑ p, c p i • (g p).1 := by
  classical
  have := Fintype.ofFinite ι
  have (s : Finset ι) : ∃ (α : Type) (_ : Fintype α) (g : α → K) (c : α → I → R), (∀ p, Digits u (c p)) ∧ ∀ i, ∀ j ∈ s, f i j = ∑ p, c p i * (g p).1 j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Empty, inferInstance, 0, 0, by simp⟩
    | insert j s _ ih =>
      obtain ⟨α, _, g, c, hc, e⟩ := ih
      obtain ⟨β, _, w, d, hd, k⟩ := ((h j).sub (.finset_sum (s := univ) fun a _ => (hc a).mul (.const ((g a).1 j)))).ideal (J := (K ⊓ .pi s fun _ => ⊥).map (.proj j))
        fun i => ⟨f i - ∑ a, c a i • (g a).1, ⟨sub_mem (m i) (sum_mem fun a _ => K.smul_mem _ (g a).2), fun j z => by simp [e i j z]⟩, by simp⟩
      choose v mem eq using fun a => (w a).2
      refine ⟨α ⊕ β, inferInstance, Sum.elim g fun b => ⟨v b, (mem b).1⟩, Sum.elim c d, Sum.rec hc hd, fun i => (forall_mem_insert ..).2 ⟨?_, fun l z => ?_⟩⟩
      · simpa [← eq, sub_eq_iff_eq_add'] using k i
      · simp [e i l z, show ∀ b, v b l = 0 from fun b => (mem b).2 l z]
  obtain ⟨α, _, g, c, h, e⟩ := this univ
  let q := (Fintype.equivFin α).symm
  exact ⟨_, (g <| q ·), (c <| q ·), fun _ => h _, fun i => .trans (by ext; simp [e]) (q.sum_comp fun a => c a i • (g a).1).symm⟩

theorem Digits.span [Finite ι] {κ : Type} [Fintype κ] {g : κ → ι → R} {f : I → ι → R} (h : ∀ j, Digits u (f · j)) (m : ∀ i, f i ∈ Submodule.span R (.range g)) :
    ∃ c : κ → I → R, (∀ p, Digits u (c p)) ∧ ∀ i, f i = ∑ p, c p i • g p := by
  obtain ⟨n, v, c, h, e⟩ := divide h m
  choose a k using fun p => (Submodule.mem_span_range_iff_exists_fun R).1 (v p).2
  exact ⟨fun q i => ∑ p, c p i * a p q, fun q => .finset_sum fun p _ => (h p).mul (.const _), fun i => by simpa [e, ← k, sum_smul, smul_sum, mul_smul] using sum_comm⟩

end Arakelov
