import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.FiniteFieldTori
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.Approximation
noncomputable section
open Classical Fintype MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open TorusFixedPointSum HE HR
theorem finsum_forall_eq_sum_piFinset {F A : Type} [AddCommMonoid A] {M : ℕ} (s : Finset F) (P : F → Prop) (h : ∀ x, x ∈ s ↔ P x) (G : (Fin M → F) → A) :
    ∑ᶠ (z : Fin M → F) (_ : ∀ i, P (z i)), G z = ∑ z ∈ piFinset (fun _ => s), G z := by
  rw [← finsum_mem_coe_finset]
  simp only [Finset.mem_coe, mem_piFinset, h]
private theorem ps {F ι : Type} [CommRing F] [Fintype ι] [DecidableEq ι] (y : ι → F) (j : ι) : ∏ i, y i ^ (Pi.single j 1 : ι → ℕ) i = y j := by
  rw [Finset.prod_eq_single j (fun i _ h => by simp [h]) (by simp)]; simp
private theorem addChar_map_sum_eq_prod₃ {F A ι : Type} [CommRing F] [CommRing A] (χ : AddChar F A) (s : Finset ι) (g : ι → F) : χ (∑ i ∈ s, g i) = ∏ i ∈ s, χ (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, AddChar.map_add_eq_mul, ih]
variable {K : Type} [Field K] {C : CoordinateChart K} [hp : Fact C.p.Prime] {e : ℕ} {σ : Type}
private abbrev TeichmullerFrobeniusTrace (C : CoordinateChart K) [Fact C.p.Prime] (n : ℕ) (a : Cl K) := ∑ i ∈ Finset.range (C.f * n), WittVector.teichmuller C.p (a ^ C.p ^ i)
private theorem term (hf : 1 ≤ C.f) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (a : HR.Qb) (ga : HR.Qbˣ) (ha : Cyc a) (ψ : κ → AddChar (WittVector C.p (Cl K)) HR.Qb)
    (c : κ → Cl K) (u : κ → σ →₀ ℕ) (v : κ → ι → ℕ) (h1 : ∀ k, ∃ j, ∀ w, ψ k (C.p ^ j • w) = 1) (h2 : ∀ k, Fx C e (c k)) (h3 : ∀ k, ∃ i, v k i ≠ 0) :
    ∃ T : Term C e σ, (∀ y ∈ T.L, ∃ u c, y.2 = monomial u c ∧ ∃ i, u (Sum.inr i) ≠ 0) ∧ ∀ n, 1 ≤ n → ∀ x : σ → Cl K,
      T.a * (T.ga : HR.Qb) ^ (n / e) * ∑ᶠ (z : Fin T.M → Cl K) (_ : ∀ i, Fx C n (z i) ∧ z i ≠ 0), (T.L.map fun y => y.1 (TeichmullerFrobeniusTrace C n (eval (Sum.elim x z) y.2))).prod =
      a * (ga : HR.Qb) ^ (n / e) * ∑ z ∈ piFinset (fun _ : ι => (ff C.p (Cl K) (C.f * n)).erase 0),
        ∏ k, ψ k (TeichmullerFrobeniusTrace C n (c k * ((u k).prod fun i n => x i ^ n) * ∏ i, z i ^ v k i)) := by
  let q := (equivFin ι).symm
  refine ⟨⟨a, ga, card ι, Finset.univ.toList.map fun k => (ψ k, monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm
    (u k, Finsupp.equivFunOnFinite.symm fun i => v k (q i))) (c k)), ha, fun y hy => ?_⟩, fun y hy => ?_, fun n hn x => ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    refine ⟨h1 k, fun d => ?_⟩
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial]
    split_ifs
    · exact h2 k
    · exact zero_pow (pow_ne_zero _ hp.out.ne_zero)
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi⟩ := h3 k
    exact ⟨_, _, rfl, q.symm i, by simpa using hi⟩
  · dsimp only
    rw [finsum_forall_eq_sum_piFinset ((ff C.p (Cl K) (C.f * n)).erase 0) (fun x => Fx C n x ∧ x ≠ 0) fun x => by rw [Finset.mem_erase, mem_finiteSubfieldFinset_iff (Nat.mul_pos hf hn), and_comm]; rfl]
    congr 1
    refine Finset.sum_equiv (q.arrowCongr (Equiv.refl _)) (fun z => ?_) fun z _ => ?_
    · simp only [mem_piFinset]; exact (q.symm.forall_congr_right (q := fun i => z i ∈ _)).symm
    · rw [List.map_map, Finset.prod_map_toList]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Function.comp_apply, eval_monomial_sum_variables, Equiv.apply_symm_apply, ← q.prod_comp]
      simp
omit hp in
theorem fx_of_degree_dvd {n : ℕ} (h : e ∣ n) {x : Cl K} (hx : Fx C e x) : Fx C n x := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp [Fx]
  | succ k ih => rw [Fx, mul_add, mul_add, pow_add, pow_mul x, ih, mul_one, hx]
theorem tor_holds : Tor := by
  intro ka K _ _ _ C hp S e h he σ T
  have := charP_cl_of_ok h
  have hf := (DegreeCharacterDensity.chr h).2.2
  obtain ⟨ψ₀, p1, p2⟩ := orth (p := C.p) (Ω := Cl K) HR.Qb
  let J := Fin T.L.length
  let κ := J ⊕ J ⊕ (j : J) × (T.L[j]).2.support
  let ψ : κ → AddChar (WittVector C.p (Cl K)) HR.Qb := Sum.elim (fun j => (T.L[j]).1) fun _ => ψ₀
  let c : κ → Cl K := Sum.elim 1 (Sum.elim 1 fun d => -(T.L[d.1]).2.coeff d.2)
  let u : κ → σ →₀ ℕ := Sum.elim 0 (Sum.elim 0 fun d => (Finsupp.sumFinsuppEquivProdFinsupp d.2.1).1)
  let v : κ → Fin T.M ⊕ J ⊕ J → ℕ := Sum.elim (fun j => Sum.elim 0 (Sum.elim (Pi.single j 1) 0)) (Sum.elim (fun j => Sum.elim 0 (Sum.elim (Pi.single j 1) (Pi.single j 1)))
    fun d => Sum.elim (fun i => d.2.1 (Sum.inr i)) (Sum.elim 0 (Pi.single d.1 1)))
  have h1 : ∀ k, ∃ j, ∀ w, ψ k (C.p ^ j • w) = 1 := by
    rintro (j | _)
    exacts [(T.hL _ (List.getElem_mem _)).1, ⟨1, p1⟩]
  have h2 : ∀ k, Fx C e (c k) := by
    rintro (j | j | d)
    exacts [one_pow _, one_pow _, (map_neg (iterateFrobenius _ C.p _) _).trans (congrArg _ ((T.hL _ (List.getElem_mem _)).2 _))]
  have h3 : ∀ k, ∃ i, v k i ≠ 0 := by
    rintro (j | j | d)
    exacts [⟨.inr (.inl j), by simp [v]⟩, ⟨.inr (.inl j), by simp [v]⟩, ⟨.inr (.inr d.1), by simp [v]⟩]
  have p0 : (C.p : HR.Qb) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  choose T' t1 t2 using fun B : Finset (Fin T.M ⊕ J ⊕ J) => term (κ := {k // ∀ i ∉ B, v k i = 0}) (ι := B) hf T.a (T.ga * (Units.mk0 _ p0 ^ (card J * (C.f * e)))⁻¹) T.ha
    (fun k => ψ k) (fun k => c k) (fun k => u k) (fun k i => v k i) (fun k => h1 k) (fun k => h2 k) fun k => by
      obtain ⟨i, hi⟩ := h3 k
      exact ⟨⟨i, by_contra fun h => hi (k.2 i h)⟩, hi⟩
  refine ⟨Finset.univ.toList.map T', fun y hy => ?_, fun n hn hen x hx => ?_⟩
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    exact t1 k
  have hr := Nat.mul_pos hf hn
  obtain ⟨χ, c1, c2⟩ := p2 _ hr
  rw [List.map_map, Finset.sum_map_toList]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun B _ => (t2 B n hn x).symm)
  rw [← Finset.mul_sum, ← tori _ ((mem_finiteSubfieldFinset_iff hr).2 (zero_pow (pow_ne_zero _ hp.out.ne_zero))) (fun k a => ψ k (TeichmullerFrobeniusTrace C n a))
    (fun k => by simp [TeichmullerFrobeniusTrace, hp.out.ne_zero]) (fun k => c k * (u k).prod fun i n => x i ^ n) v, sum_sum, Term.val,
    finsum_forall_eq_sum_piFinset (ff C.p (Cl K) (C.f * n)) (Fx C n) fun _ => mem_finiteSubfieldFinset_iff hr, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hb : ∀ j : J, eval (Sum.elim x z) (T.L[j]).2 ∈ ff C.p (Cl K) (C.f * n) := fun j => (mem_finiteSubfieldFinset_iff hr).2 (by
    refine eval_mem (s := (iterateFrobenius (Cl K) C.p (C.f * n)).eqLocus (RingHom.id _)) (fun d _ => (fx_of_degree_dvd hen ((T.hL T.L[j] (List.getElem_mem _)).2 d) :)) ?_
    rintro (i | i)
    exacts [hx i, (mem_finiteSubfieldFinset_iff hr).1 (mem_piFinset.1 hz i)])
  have := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => c2 _ (hb j) fun a => (T.L[j]).1 (TeichmullerFrobeniusTrace C n a)
  rw [Finset.prod_univ_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at this
  simp only [Finset.prod_univ_sum] at this
  rw [sum_sum, Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_, this, ← Fin.prod_univ_fun_getElem]
  · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0, mul_pow, inv_pow, ← pow_mul]
    rw [mul_assoc _ _ (n / e), mul_assoc _ _ (n / e), Nat.mul_div_cancel' hen, mul_comm (card J), mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ p0)]
    rfl
  · rw [prod_sum_type, prod_sum_type, prod_sigma, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [ψ, c, u, v, Sum.elim_inl, Sum.elim_inr, prod_sum_type, ps, Pi.zero_apply, Pi.one_apply, pow_zero, Finset.prod_const_one, one_mul, mul_one,
      Finsupp.prod_zero_index, c1]
    rw [← addChar_map_sum_eq_prod₃, ← AddChar.map_add_eq_mul]
    congr 2
    conv_rhs => rw [(T.L[j]).2.as_sum, map_sum, ← Finset.sum_coe_sort, mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval_monomial_sum_variables]; ring
end PadicSections.G.FunctionFieldLanglands.DworkTheory
