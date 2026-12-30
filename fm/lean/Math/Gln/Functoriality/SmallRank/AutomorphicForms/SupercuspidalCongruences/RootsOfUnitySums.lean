import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.GeometricSums
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.WeightedAdjoint
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.DoubleCosets
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.CongruentCharacters
section

namespace TameTaylorWilesSystems.SupercuspidalCongruence
open Finset

theorem coprime_k (Pr : Finset ℕ) (hP : ∀ p ∈ Pr, p.Prime) (a : ℕ → ℕ) (ha : ∀ p ∈ Pr, 1 ≤ a p ∧ a p < p) :
    (∑ p ∈ Pr, (∏ q ∈ Pr.erase p, q) * a p).Coprime (∏ p ∈ Pr, p) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd (hP q hq)).2 ?_)
  intro hd
  rw [← add_sum_erase Pr _ hq] at hd
  have h2 : q ∣ ∑ p ∈ Pr.erase q, (∏ r ∈ Pr.erase p, r) * a p :=
    dvd_sum fun p hp => dvd_mul_of_dvd_left
      (dvd_prod_of_mem _ (mem_erase.2 ⟨(ne_of_mem_erase hp).symm, hq⟩)) _
  have h3 := (Nat.dvd_add_left h2).1 hd
  rcases (Nat.Prime.dvd_mul (hP q hq)).1 h3 with h | h
  · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finset_prod_iff (hP q hq).prime _).1 h
    have := (Nat.prime_dvd_prime_iff_eq (hP q hq) (hP r (mem_of_mem_erase hr))).1 hqr
    exact ne_of_mem_erase hr this.symm
  · have := ha q hq
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

theorem shortN (Pr : Finset ℕ) (hP : ∀ p ∈ Pr, p.Prime) {J : Type} (s : Finset J) (ξ : J → ℂ)
    (hξ : ∀ j ∈ s, ξ j ^ (∏ p ∈ Pr, p) = 1) (hpos : 0 < s.card) (hlt : ∀ p ∈ Pr, s.card < p) :
    ∑ j ∈ s, ξ j ≠ 0 := by
  classical
  intro h0
  have hN : (∏ p ∈ Pr, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hP p hp).ne_zero
  obtain ⟨j₀, hj₀⟩ := card_pos.mp hpos
  have hne0 : ξ j₀ ≠ 0 := by
    intro h; have := hξ j₀ hj₀; rw [h, zero_pow hN] at this; exact zero_ne_one this
  let η : J → ℂ := fun j => ξ j / ξ j₀
  have hη : ∀ j ∈ s, η j ^ (∏ p ∈ Pr, p) = 1 := fun j hj => by
    simp only [η, div_pow, hξ j hj, hξ j₀ hj₀, div_one]
  have hη0 : ∑ j ∈ s, η j = 0 := by simp only [η, ← sum_div, h0, zero_div]
  let e : ℕ → ℕ := fun p => ∏ q ∈ Pr.erase p, q
  have key : ∀ x ∈ Pr.pi (fun p => Ico 1 p),
      ∑ j ∈ s, ∏ i ∈ Pr.attach, (η j ^ e i) ^ (x i i.2) = 0 := by
    intro x hx
    let a : ℕ → ℕ := fun p => if h : p ∈ Pr then x p h else 0
    have ha : ∀ p ∈ Pr, 1 ≤ a p ∧ a p < p := fun p hp => by
      have := mem_pi.1 hx p hp
      simp only [a, dif_pos hp]; exact ⟨(mem_Ico.1 this).1, (mem_Ico.1 this).2⟩
    rw [← CellEstimates.HeckeCongruences.sum_pow_coprime hN s η hη hη0 _ (coprime_k Pr hP a ha)]
    refine sum_congr rfl fun j _ => ?_
    rw [← prod_pow_eq_pow_sum, ← prod_attach Pr (fun p => η j ^ (e p * a p))]
    refine prod_congr rfl fun i _ => ?_
    simp only [a, dif_pos i.2, pow_mul]
  let c : J → ℤ := fun j => ∏ p ∈ Pr, (if η j ^ e p = 1 then (p : ℤ) - 1 else -1)
  have hc : ((∑ j ∈ s, c j : ℤ) : ℂ) = 0 := by
    have : ∑ x ∈ Pr.pi (fun p => Ico 1 p), ∑ j ∈ s, ∏ i ∈ Pr.attach, (η j ^ e i) ^ (x i i.2) = 0 :=
      sum_eq_zero key
    rw [← this, sum_comm, Int.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [show (∑ x ∈ Pr.pi (fun p => Ico 1 p), ∏ i ∈ Pr.attach, (η j ^ e i) ^ (x i i.2)) =
        ∏ p ∈ Pr, ∑ a ∈ Ico 1 p, (η j ^ e p) ^ a from
      (prod_sum Pr (fun p => Ico 1 p) (fun p a => (η j ^ e p) ^ a)).symm, Int.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [CellEstimates.HeckeCongruences.geom_Ico _ _ (hP p hp).pos (by rw [← pow_mul, prod_erase_mul _ _ hp]; exact hη j hj)]
    split_ifs <;> push_cast <;> ring
  have hc' : ∑ j ∈ s, c j = 0 := by exact_mod_cast hc
  set Q : ℤ := ∏ p ∈ Pr, ((p : ℤ) - 1) with hQ
  have hQ1 : 1 ≤ Q := by
    calc (1 : ℤ) = ∏ p ∈ Pr, (1 : ℤ) := by simp
      _ ≤ Q := prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by have := (hP p hp).two_le; omega
  have hj : c j₀ = Q := by
    simp only [c, η, div_self hne0, one_pow, if_true]; rfl
  have hlow : ∀ j, -Q ≤ (s.card : ℤ) * c j := by
    intro j
    by_cases hall : ∀ p ∈ Pr, η j ^ e p = 1
    · have : c j = Q := prod_congr rfl fun p hp => if_pos (hall p hp)
      rw [this]; nlinarith
    push Not at hall
    obtain ⟨p₀, hp₀, hne⟩ := hall
    have habs : |c j| ≤ ∏ p ∈ Pr.erase p₀, ((p : ℤ) - 1) := by
      rw [abs_prod, ← mul_prod_erase Pr _ hp₀, if_neg hne, abs_neg, abs_one, one_mul]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
      have := (hP p (mem_of_mem_erase hp)).two_le
      split_ifs
      · rw [abs_of_nonneg (by omega)]
      · rw [abs_neg, abs_one]; omega
    have hcard : (s.card : ℤ) ≤ (p₀ : ℤ) - 1 := by have := hlt p₀ hp₀; omega
    have hQ' : Q = ((p₀ : ℤ) - 1) * ∏ p ∈ Pr.erase p₀, ((p : ℤ) - 1) := (mul_prod_erase Pr _ hp₀).symm
    have hnn : 0 ≤ ∏ p ∈ Pr.erase p₀, ((p : ℤ) - 1) :=
      prod_nonneg fun p hp => by have := (hP p (mem_of_mem_erase hp)).two_le; omega
    have h1 := neg_abs_le (c j)
    have h2 : (0 : ℤ) ≤ s.card := by positivity
    nlinarith [mul_le_mul hcard habs (abs_nonneg _) (by have := (hP p₀ hp₀).two_le; omega)]
  have hsum : (s.card : ℤ) * ∑ j ∈ s, c j ≥ Q := by
    rw [← add_sum_erase s c hj₀, mul_add, mul_sum, hj]
    have h3 := card_nsmul_le_sum (s.erase j₀) (fun j => (s.card : ℤ) * c j) (-Q) fun j _ => hlow j
    rw [card_erase_of_mem hj₀, nsmul_eq_mul, Nat.cast_sub hpos] at h3
    push_cast at h3
    linarith
  rw [hc', mul_zero] at hsum
  omega

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

namespace TameTaylorWilesSystems.SupercuspidalCongruence
open scoped ComplexConjugate
open Finset CellEstimates.HeckeCongruences

variable {O : Type} [CommRing O] [IsDomain O] [Algebra O ℂ]

lemma map_adjoin_le {ι : Type} [Fintype ι] [DecidableEq ι] (s : O →+* ℂ) (S : Set (Matrix ι ι O))
    {X : Matrix ι ι O} (hX : X ∈ Algebra.adjoin O S) :
    s.mapMatrix X ∈ Algebra.adjoin ℂ (s.mapMatrix '' S) := by
  induction hX using Algebra.adjoin_induction with
  | mem X hX => exact Algebra.subset_adjoin ⟨X, hX, rfl⟩
  | algebraMap r =>
    have : s.mapMatrix (algebraMap O (Matrix ι ι O) r) = algebraMap ℂ (Matrix ι ι ℂ) (s r) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
      split_ifs <;> simp
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem thm62N (hsmall : ∀ z : O, (∀ s : O →+* ℂ, ‖s z‖ < 1) → z = 0)
    (hinj : Function.Injective (algebraMap O ℂ))
    (Pr : Finset ℕ) (hP : ∀ p ∈ Pr, p.Prime)
    (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (hw : ∀ a, 0 < w a)
    (S : Set (Matrix ι ι O)) (hcomm : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (hadj : ∀ s : O →+* ℂ, ∀ X ∈ S, ∃ Y ∈ Algebra.adjoin O S,
      ∀ a b, (w a : ℂ) * s (Y b a) = (w b : ℂ) * conj (s (X a b)))
    (W : Type) (T : W → Matrix ι ι O) (n : W → ι → ι → ℕ) (hT : ∀ k, T k ∈ S)
    (hn : ∀ k a b, (∀ p ∈ Pr, n k a b < p) ∧ ∃ ξ : Fin (n k a b) → ℂ,
      (∀ j, ξ j ^ (∏ p ∈ Pr, p) = 1) ∧ algebraMap O ℂ (T k a b) = ∑ j, ξ j)
    (hconn : ∀ a b, Relation.EqvGen (fun a b => ∃ k, 0 < n k a b) a b) :
    (∀ e ∈ Algebra.adjoin O S, e * e = e → e = 0 ∨ e = 1) ∧
    (∀ x ∈ Algebra.adjoin O S, IsNilpotent x → x = 0) := by
  have star : ∀ s : O →+* ℂ, ∀ Z ∈ Algebra.adjoin ℂ (s.mapMatrix '' S),
      adj w Z ∈ Algebra.adjoin ℂ (s.mapMatrix '' S) := by
    intro s Z hZ
    induction hZ using Algebra.adjoin_induction with
    | mem Z hZ =>
      obtain ⟨X, hX, rfl⟩ := hZ
      obtain ⟨Y, hY, h⟩ := hadj s X hX
      have : adj w (s.mapMatrix X) = s.mapMatrix Y := by
        ext b a
        simp only [adj, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [div_eq_iff (weight_coe_ne_zero hw a), mul_comm _ (w a : ℂ)]; exact (h a b).symm
      rw [this]; exact map_adjoin_le s S hY
    | algebraMap c =>
      have : adj w (algebraMap ℂ (Matrix ι ι ℂ) c) = algebraMap ℂ (Matrix ι ι ℂ) (conj c) := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, adj_smul, adj_one hw]
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [adj_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [adj_mul hw]; exact mul_mem hy hx
  have commA : ∀ s : O →+* ℂ, ∀ X ∈ s.mapMatrix '' S, ∀ Y ∈ s.mapMatrix '' S, X * Y = Y * X := by
    rintro s _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩; rw [← map_mul, ← map_mul, hcomm X hX Y hY]
  have normal : ∀ s : O →+* ℂ, ∀ X ∈ Algebra.adjoin O S,
      Commute (s.mapMatrix X) (adj w (s.mapMatrix X)) := fun s X hX =>
    adjoin_comm (commA s) (map_adjoin_le s S hX) (star s _ (map_adjoin_le s S hX))
  let M := (algebraMap O ℂ).mapMatrix (m := ι)
  have hM : Function.Injective M := fun X Y h => by
    ext a b; exact hinj (congrFun (congrFun h a) b)
  constructor
  · intro e he hee
    have hs' : ∀ s : O →+* ℂ, adj w (s.mapMatrix e) = s.mapMatrix e := fun s =>
      adj_eq_self_of_idempotent_of_commute hw _ (by rw [← map_mul, hee]) (normal s e he)
    have hy : ∀ a, e a a * (1 - e a a) = 0 := fun a =>
      hsmall _ fun s => by
        have := (proj_diag hw (s.mapMatrix e) (by rw [← map_mul, hee]) (hs' s) a).1
        simpa using this
    have hdiag : ∀ a b, b ≠ a → e a b = 0 := fun a b hb => by
      have := (proj_diag hw (M e) (by rw [← map_mul, hee]) (hs' _) a).2
        (by have := congrArg (algebraMap O ℂ) (hy a); simpa [M] using this) b hb
      exact hinj (by rw [map_zero]; simpa [M] using this)
    have hedge : ∀ a b, (∃ k, 0 < n k a b) → e a a = e b b := by
      rintro a b ⟨k, hk⟩
      obtain ⟨hlt, ξ, hξ, hsum⟩ := hn k a b
      have hT0 : T k a b ≠ 0 := by
        intro h0
        refine shortN Pr hP univ ξ (fun j _ => hξ j) (by simpa using hk)
          (fun p hp => by simpa using hlt p hp) ?_
        rw [← hsum, h0, map_zero]
      have hc := congrFun (congrFun (adjoin_comm hcomm he (Algebra.subset_adjoin (hT k))).eq a) b
      rw [Matrix.mul_apply, Matrix.mul_apply,
        sum_eq_single a (fun c _ hc => by rw [hdiag a c hc, zero_mul]) (by simp),
        sum_eq_single b (fun c _ hc => by rw [hdiag c b hc.symm, mul_zero]) (by simp),
        mul_comm] at hc
      exact mul_left_cancel₀ hT0 hc
    have hall : ∀ a b, e a a = e b b := by
      intro a b
      induction hconn a b with
      | rel a b h => exact hedge a b h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨a₀⟩⟩
    · left; exact Subsingleton.elim _ _
    rcases mul_eq_zero.mp (hy a₀) with h | h
    · left; ext1 a b
      by_cases hab : b = a
      · rw [hab, hall a a₀, h]; rfl
      · exact hdiag a b hab
    · right; ext1 a b
      by_cases hab : b = a
      · rw [hab, hall a a₀, Matrix.one_apply_eq]; exact (sub_eq_zero.mp h).symm
      · rw [hdiag a b hab, Matrix.one_apply_ne' hab]
  · have sq : ∀ x ∈ Algebra.adjoin O S, x * x = 0 → x = 0 := fun x hx h =>
      hM ((nil_zero hw _ (normal _ x hx) (by rw [← map_mul, h, map_zero])).trans M.map_zero.symm)
    rintro x hx ⟨k, hk⟩
    have : ∀ k : ℕ, x ^ (k + 1) = 0 → x = 0 := by
      intro k
      induction k with
      | zero => intro h; simpa using h
      | succ k ih =>
        intro h
        refine ih (sq _ (pow_mem hx _) ?_)
        rw [← pow_add, show k + 1 + (k + 1) = k + 1 + 1 + k by ring, pow_add, h, zero_mul]
    exact this k (by rw [pow_succ, hk, zero_mul])

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

namespace TameTaylorWilesSystems.SupercuspidalCongruence
open scoped ComplexConjugate
open Finset CellEstimates.HeckeCongruences

section
variable {G : Type} [Group G] {O : Type} [CommRing O] (s : O →+* ℂ) {Γ K : Subgroup G} {θ : K →* O}

lemma stabTrivN (Pr : Finset ℕ) (hP : ∀ p ∈ Pr, p.Prime) (hθ : ∀ k, θ k ^ (∏ p ∈ Pr, p) = 1)
    (hf : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ Γ}.Finite)
    (ho : ∀ γ ∈ Γ, ∀ p ∈ Pr, orderOf γ ≠ p) : StabTriv Γ K θ := by
  intro x k hk
  have hfin : IsOfFinOrder (k : G) := by
    rw [← finite_powers]
    refine (hf x).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨pow_mem k.2 n, by simpa [← conj_pow] using pow_mem hk n⟩
  have hord : orderOf (x * k * x⁻¹) = orderOf k := by
    rw [← Subgroup.orderOf_coe]
    exact (MulAut.conj x).orderOf_eq (k : G)
  have hpos : orderOf k ≠ 0 := by rw [← Subgroup.orderOf_coe]; exact hfin.orderOf_pos.ne'
  have hc : ∀ t : ℕ, t.Prime → (∀ γ ∈ Γ, orderOf γ ≠ t) → (orderOf k).Coprime t := by
    intro t ht h
    rw [Nat.coprime_comm, ht.coprime_iff_not_dvd, ← hord]
    intro hd
    exact h _ (pow_mem hk _) (orderOf_pow_orderOf_div (hord ▸ hpos) hd)
  have h3 : (orderOf k).Coprime (∏ p ∈ Pr, p) :=
    Nat.Coprime.prod_right fun p hp => hc p (hP p hp) fun γ h => ho γ h p hp
  have h4 : θ k ^ orderOf k = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have h5 := pow_gcd_eq_one.mpr ⟨h4, hθ k⟩
  rwa [h3, pow_one] at h5

open Classical in
noncomputable def th1 (θ : K →* O) (y : G) : ℂ := if h : y ∈ K then s (θ ⟨y, h⟩) else 0

lemma extendByZero_coe (k : K) : th1 s θ k = s (θ k) := by simp [th1]
lemma extendByZero_of_not_mem {y : G} (h : y ∉ K) : th1 s θ y = 0 := by simp [th1, h]

lemma phi_eq1 {p : Place K θ} {g : G} {J : Finset G} {T : Module.End _ (forms Γ K θ)}
    (h : IsHecke p g J T) (y : G) {j : G} (hj : j ∈ J) (k : K) (e : y⁻¹ * j = k) :
    ∑ i ∈ J, th1 s θ (y⁻¹ * i) = s (θ k) := by
  rw [sum_eq_single j, e, extendByZero_coe]
  · intro i hi hne
    refine extendByZero_of_not_mem s fun hk => hne (hecke_uniq h hi hj ?_)
    have : i⁻¹ * j = (y⁻¹ * i)⁻¹ * k := by rw [← e]; group
    rw [this]; exact mul_mem (inv_mem hk) k.2
  · intro h; exact (h hj).elim

lemma phi_inv1 {N : ℕ} (hN : N ≠ 0) (hθ : ∀ k, θ k ^ N = 1) {p : Place K θ} {g : G}
    {J J' : Finset G} {T T' : Module.End _ (forms Γ K θ)}
    (h : IsHecke p g J T) (h' : IsHecke p g⁻¹ J' T') (y : G) :
    ∑ i ∈ J', th1 s θ (y⁻¹⁻¹ * i) = conj (∑ i ∈ J, th1 s θ (y⁻¹ * i)) := by
  by_cases hy : ∃ j ∈ J, y⁻¹ * j ∈ K
  · obtain ⟨j, hj, hk⟩ := hy
    obtain ⟨j', hj', k', e', hθ'⟩ := hecke_inv h h' y hj ⟨_, hk⟩ rfl
    rw [phi_eq1 s h y hj ⟨_, hk⟩ rfl, phi_eq1 s h' y⁻¹ hj' k' (by rw [inv_inv, e'])]
    have h1 : s (θ ⟨_, hk⟩) ^ N = 1 := by rw [← map_pow, hθ, map_one]
    have h2 : s (θ k') * s (θ ⟨_, hk⟩) = 1 := by rw [← map_mul, hθ', map_one]
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h1 hN)]
    exact eq_inv_of_mul_eq_one_left h2
  · rw [sum_eq_zero fun j hj => extendByZero_of_not_mem s fun hk => hy ⟨j, hj, hk⟩, map_zero]
    refine sum_eq_zero fun j' hj' => extendByZero_of_not_mem s fun hk => hy ?_
    obtain ⟨j, hj, k, e, -⟩ := hecke_inv h' (by rwa [inv_inv]) y⁻¹ hj' ⟨_, hk⟩ rfl
    exact ⟨j, hj, e ▸ k.2⟩

lemma finsum_extendByZero_eq_ncard_fibre_mul (H : StabTriv Γ K θ) (hf : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ Γ}.Finite)
    [DecidableEq (DoubleCosetSpace₂ Γ K)] (b : DoubleCosetSpace₂ Γ K) (z : G) :
    (Function.support fun γ : Γ => th1 s θ (((γ : G) * b.out)⁻¹ * z)).Finite ∧
    ∑ᶠ γ : Γ, th1 s θ (((γ : G) * b.out)⁻¹ * z) = ((fib Γ K b.out b.out).ncard : ℂ) *
      s (if DoubleCoset.mk Γ K z = b then cc Γ θ z else 0) := by
  have val : ∀ γ ∈ fib Γ K b.out z, DoubleCoset.mk Γ K z = b ∧
      th1 s θ (((γ : G) * b.out)⁻¹ * z) = s (cc Γ θ z) := by
    intro γ hγ
    have := cc_spec H γ.2 b ⟨_, hγ⟩
    rw [mul_inv_cancel_left] at this
    exact ⟨this.1, by rw [this.2]; exact extendByZero_coe s ⟨_, hγ⟩⟩
  have supp : (Function.support fun γ : Γ => th1 s θ (((γ : G) * b.out)⁻¹ * z)) ⊆
      fib Γ K b.out z := fun γ hγ => by
    by_contra h; exact hγ (extendByZero_of_not_mem s h)
  split_ifs with hz
  · obtain ⟨k, γ₀, hγ₀, e⟩ := exists_dec Γ K z
    rw [hz] at e
    have h1 := fib_eq b.out ⟨γ₀, hγ₀⟩ k
    rw [← e] at h1
    have h2 : (fib Γ K b.out z).Finite := h1 ▸ (fib_finite hf _).image _
    refine ⟨h2.subset supp, ?_⟩
    rw [finsum_eq_sum_of_support_subset (s := h2.toFinset) _ (by simpa using supp),
      sum_congr rfl fun γ hγ => (val γ (by simpa using hγ)).2, sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ h2, h1,
      Set.ncard_image_of_injective _ (mul_right_injective _)]
  · have h0 : fib Γ K b.out z = ∅ := Set.eq_empty_of_forall_notMem fun γ h => hz (val γ h).1
    rw [h0, Set.subset_empty_iff] at supp
    refine ⟨supp ▸ Set.finite_empty, ?_⟩
    rw [Function.support_eq_empty_iff.mp supp, map_zero, mul_zero]; exact finsum_zero

lemma adjoint_formula1 [Fintype (DoubleCosetSpace₂ Γ K)] [DecidableEq (DoubleCosetSpace₂ Γ K)] (H : StabTriv Γ K θ)
    (hf : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ Γ}.Finite)
    {N : ℕ} (hN : N ≠ 0) (hθ : ∀ k, θ k ^ N = 1) {p : Place K θ} {g : G}
    {J J' : Finset G} {T T' : Module.End _ (forms Γ K θ)}
    (h : IsHecke p g J T) (h' : IsHecke p g⁻¹ J' T') (a b : DoubleCosetSpace₂ Γ K) :
    ((fib Γ K a.out a.out).ncard : ℂ) * s (mat H T' b a) =
      ((fib Γ K b.out b.out).ncard : ℂ) * conj (s (mat H T a b)) := by
  have key : ∀ {g : G} {J : Finset G} {T : Module.End _ (forms Γ K θ)}, IsHecke p g J T →
      ∀ a b : DoubleCosetSpace₂ Γ K, ((fib Γ K b.out b.out).ncard : ℂ) * s (mat H T a b) =
        ∑ᶠ γ : Γ, ∑ j ∈ J, th1 s θ ((a.out⁻¹ * γ * b.out)⁻¹ * j) := by
    intro g J T h a b
    have e : ∀ (γ : Γ) (j : G), (a.out⁻¹ * γ * b.out)⁻¹ * j =
        ((γ : G) * b.out)⁻¹ * (a.out * j) := fun γ j => by group
    simp_rw [e]
    rw [mat_hecke H h, finsum_sum_comm _ _ fun j _ => (finsum_extendByZero_eq_ncard_fibre_mul s H hf b _).1, map_sum, mul_sum]
    exact sum_congr rfl fun j _ => (finsum_extendByZero_eq_ncard_fibre_mul s H hf b _).2.symm
  rw [← Complex.conj_natCast (fib Γ K b.out b.out).ncard, ← map_mul, key h, key h',
    ← finsum_comp_equiv (Equiv.inv Γ)]
  refine Eq.trans ?_ ((starRingAut (R := ℂ)).toAddEquiv.map_finsum _).symm
  refine finsum_congr fun γ => ?_
  refine Eq.trans ?_ (phi_inv1 s hN hθ h h' _)
  refine sum_congr rfl fun j _ => ?_
  congr 1
  simp [mul_assoc]

end
end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

namespace TameTaylorWilesSystems.SupercuspidalCongruence
open scoped ComplexConjugate
open Finset CellEstimates.HeckeCongruences

structure NDatum (O : Type) [CommRing O] (Pr : Finset ℕ) (G : Type) [Group G] where
  Γ : Subgroup G
  K : Subgroup G
  θ : K →* O
  θ_pow : ∀ k, θ k ^ (∏ p ∈ Pr, p) = 1
  finite_cosets : ∃ X : Finset G, ∀ x, ∃ γ ∈ Γ, ∃ a ∈ X, ∃ k ∈ K, x = γ * a * k
  finite_stab : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ Γ}.Finite
  no_order : ∀ γ ∈ Γ, ∀ p ∈ Pr, orderOf γ ≠ p
  I : Type
  p : I → Place K θ
  g : I → G
  J : I → Finset G
  T : I → Module.End O (forms Γ K θ)
  hecke : ∀ i, IsHecke (p i) (g i) (J i) (T i)
  comm : ∀ i i', T i * T i' = T i' * T i
  inv_mem : ∀ i, ∃ J' S, IsHecke (p i) (g i)⁻¹ J' S ∧ S ∈ Algebra.adjoin O (Set.range T)
  W : Set I
  card_lt : ∀ i ∈ W, ∀ q ∈ Pr, (J i).card < q
  gen : ∀ x : G, ∃ γ ∈ Γ, ∃ h ∈ Subgroup.closure ((K : Set G) ∪ g '' W), x = γ * h

abbrev NDatum.alg {O : Type} [CommRing O] {Pr : Finset ℕ} {G : Type} [Group G] (D : NDatum O Pr G) :
    Subalgebra O (Module.End O (forms D.Γ D.K D.θ)) := Algebra.adjoin O (Set.range D.T)

variable {O : Type} [CommRing O] [IsDomain O] [Algebra O ℂ] {Pr : Finset ℕ} {G : Type} [Group G]

lemma NDatum.finite (D : NDatum O Pr G) : Finite (DoubleCosetSpace₂ D.Γ D.K) := by
  obtain ⟨X, hX⟩ := D.finite_cosets
  refine Finite.of_surjective (fun a : X => (DoubleCoset.mk D.Γ D.K a : DoubleCosetSpace₂ D.Γ D.K)) fun b => ?_
  obtain ⟨γ, hγ, a, ha, k, hk, e⟩ := hX b.out
  refine ⟨⟨a, ha⟩, ?_⟩
  change DoubleCoset.mk D.Γ D.K a = b
  rw [← mk_eq hγ a hk, ← e]; exact CompatibilityTheory.DoubleCoset.out_eq' _ _ b

theorem thm62G (hsmall : ∀ z : O, (∀ s : O →+* ℂ, ‖s z‖ < 1) → z = 0)
    (hinj : Function.Injective (algebraMap O ℂ)) (hP : ∀ p ∈ Pr, p.Prime) (D : NDatum O Pr G) :
    Nontrivial (forms D.Γ D.K D.θ) ∧ Module.Free O (forms D.Γ D.K D.θ) ∧
    Module.Finite O (forms D.Γ D.K D.θ) ∧
    (∀ e ∈ D.alg, e * e = e → e = 0 ∨ e = 1) ∧ (∀ x ∈ D.alg, IsNilpotent x → x = 0) := by
  classical
  have H : StabTriv D.Γ D.K D.θ := stabTrivN Pr hP D.θ_pow D.finite_stab D.no_order
  have hN : (∏ p ∈ Pr, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hP p hp).ne_zero
  haveI := D.finite
  letI := Fintype.ofFinite (DoubleCosetSpace₂ D.Γ D.K)
  haveI : Nonempty (DoubleCosetSpace₂ D.Γ D.K) := ⟨DoubleCoset.mk _ _ 1⟩
  refine ⟨(evalEquiv H).toEquiv.nontrivial, Module.Free.of_equiv (evalEquiv H).symm,
    Module.Finite.equiv (evalEquiv H).symm, ?_⟩
  have hmap : ∀ x ∈ D.alg, mat H x ∈ Algebra.adjoin O (mat H '' Set.range D.T) := by
    intro x hx
    have := Subalgebra.mem_map.mpr ⟨x, hx, (rfl : (mat H).toAlgHom x = _)⟩
    rwa [AlgHom.map_adjoin] at this
  let s : D.W → DoubleCosetSpace₂ D.Γ D.K → DoubleCosetSpace₂ D.Γ D.K → Finset G := fun i a b =>
    (D.J i).filter fun j => DoubleCoset.mk D.Γ D.K (a.out * j) = b
  have main := thm62N hsmall hinj Pr hP (DoubleCosetSpace₂ D.Γ D.K)
    (fun a => (fib D.Γ D.K a.out a.out).ncard)
    (fun a => (Set.ncard_pos (fib_finite D.finite_stab _)).mpr ⟨1, by simp [fib]⟩)
    (mat H '' Set.range D.T)
    (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩; rw [← map_mul, ← map_mul, D.comm])
    (by
      rintro σ _ ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨J', S, hS, hS'⟩ := D.inv_mem i
      exact ⟨_, hmap S hS', adjoint_formula1 σ H D.finite_stab hN D.θ_pow (D.hecke i) hS⟩)
    D.W (fun i => mat H (D.T i)) (fun i a b => (s i a b).card)
    (fun i => ⟨_, ⟨i, rfl⟩, rfl⟩)
    (by
      intro i a b
      refine ⟨fun q hq => lt_of_le_of_lt (card_filter_le _ _) (D.card_lt i i.2 q hq),
        fun j => algebraMap O ℂ (cc D.Γ D.θ (a.out * ((s i a b).equivFin.symm j : G))), fun j => ?_, ?_⟩
      · rw [← map_pow, cc, D.θ_pow, map_one]
      · rw [mat_hecke H (D.hecke i), ← sum_filter, map_sum, ← sum_coe_sort]
        exact ((s i a b).equivFin.symm.sum_comp
          fun j : s i a b => algebraMap O ℂ (cc D.Γ D.θ (a.out * j))).symm)
    (by
      have step : ∀ h ∈ Subgroup.closure ((D.K : Set G) ∪ D.g '' D.W), ∀ x : G,
          Relation.EqvGen (fun a b => ∃ i, 0 < (s i a b).card)
            (DoubleCoset.mk D.Γ D.K x) (DoubleCoset.mk D.Γ D.K (x * h)) := by
        intro h hh
        induction hh using Subgroup.closure_induction with
        | mem h hh =>
          intro x
          rcases hh with hh | ⟨i, hi, rfl⟩
          · have := mk_eq D.Γ.one_mem x hh
            rw [one_mul] at this
            rw [this]; exact .refl _
          · obtain ⟨j, hj, e⟩ := hecke_edge (D.hecke i) x
            exact .rel _ _ ⟨⟨i, hi⟩, card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, e⟩⟩⟩
        | one => intro x; rw [mul_one]; exact .refl _
        | mul a b _ _ iha ihb =>
          intro x; rw [← mul_assoc]; exact .trans _ _ _ (iha x) (ihb _)
        | inv a _ ih =>
          intro x
          have := ih (x * a⁻¹)
          rw [inv_mul_cancel_right] at this
          exact .symm _ _ this
      have base : ∀ a : DoubleCosetSpace₂ D.Γ D.K, Relation.EqvGen (fun a b => ∃ i, 0 < (s i a b).card)
          (DoubleCoset.mk D.Γ D.K 1) a := by
        intro a
        obtain ⟨γ, hγ, h, hh, e⟩ := D.gen a.out
        have h3 := step h hh 1
        have h4 := mk_eq hγ h D.K.one_mem
        rw [mul_one, ← e, DoubleCoset.out_eq'] at h4
        rwa [one_mul, ← h4] at h3
      exact fun a b => .trans _ _ _ (.symm _ _ (base a)) (base b))
  constructor
  · intro e he hee
    rcases main.1 _ (hmap e he) (by rw [← map_mul, hee]) with h | h
    · exact .inl ((mat H).injective (h.trans (map_zero _).symm))
    · exact .inr ((mat H).injective (h.trans (map_one _).symm))
  · intro x hx hn
    exact (mat H).injective ((main.2 _ (hmap x hx) (hn.map _)).trans (map_zero _).symm)


section
variable {O : Type} [CommRing O] [IsDedekindDomain O] [Algebra.IsIntegral ℤ O] [Algebra O ℂ]

lemma cor64Sub' (hinj : Function.Injective (algebraMap O ℂ)) {M : Type} [AddCommGroup M]
    [Module O M] [Module.Free O M] [Module.Finite O M]
    (S : Set (Module.End O M)) (hS : ∀ X ∈ S, ∀ Y ∈ S, X * Y = Y * X)
    (hid : ∀ e ∈ Algebra.adjoin O S, e * e = e → e = 0 ∨ e = 1) :
    AllOrNone O (Algebra.adjoin O S) := by
  letI : CommRing (Algebra.adjoin O S) :=
    { (inferInstance : Ring (Algebra.adjoin O S)) with
      mul_comm := fun x y => Subtype.ext (adjoin_comm hS x.2 y.2).eq }
  haveI : Module.Finite O (Algebra.adjoin O S) :=
    Module.Finite.of_injective (Algebra.adjoin O S).val.toLinearMap Subtype.val_injective
  refine allOrNone (fun x => ?_) (fun n hn => ?_) fun e he => ?_
  · have h1 : IsIntegral O x := Algebra.IsIntegral.isIntegral x
    exact isIntegral_trans (R := ℤ) x h1
  · rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    have h1 : (n : O) • (x : Module.End O M) = 0 := by
      rw [Algebra.smul_def, map_intCast]; exact_mod_cast congrArg Subtype.val hx
    have hn' : (n : O) ≠ 0 := fun h => hn (by
      have := congrArg (algebraMap O ℂ) h; rw [map_intCast, map_zero] at this; exact_mod_cast this)
    exact Subtype.ext ((smul_eq_zero.mp h1).resolve_left hn')
  · exact (hid e e.2 (congrArg Subtype.val he)).imp Subtype.ext Subtype.ext

theorem cor64G {Pr : Finset ℕ} {G : Type} [Group G]
    (hsmall : ∀ z : O, (∀ s : O →+* ℂ, ‖s z‖ < 1) → z = 0)
    (hinj : Function.Injective (algebraMap O ℂ)) (hP : ∀ p ∈ Pr, p.Prime) (D : NDatum O Pr G) :
    AllOrNone O D.alg := by
  obtain ⟨-, hfree, hfin, hid, -⟩ := thm62G hsmall hinj hP D
  exact cor64Sub' hinj _ (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact D.comm i j) hid
end

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField
open NumberField

namespace TameTaylorWilesSystems.SupercuspidalCongruence

noncomputable abbrev zN (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

noncomputable def CyclotomicCompositum₂ (M : IntermediateField ℚ ℂ) (N : ℕ) : IntermediateField ℚ ℂ := M ⊔ IntermediateField.adjoin ℚ {zN N}

section
variable (L : IntermediateField ℚ ℂ)
noncomputable instance algO : Algebra (𝓞 L) ℂ := ((algebraMap L ℂ).comp (algebraMap (𝓞 L) L)).toAlgebra

theorem algebraMap_ringOfIntegers_complex_apply (z : 𝓞 L) : algebraMap (𝓞 L) ℂ z = ((z : L) : ℂ) := rfl

theorem algebraMap_integers_injective₆ : Function.Injective (algebraMap (𝓞 L) ℂ) := fun a b h =>
  RingOfIntegers.ext (Subtype.ext (by simpa [algebraMap_ringOfIntegers_complex_apply] using h))

variable [FiniteDimensional ℚ L]
instance nfL : NumberField L := {}

theorem eq_zero_of_forall_embedding_norm_lt_one (z : 𝓞 L) (hz : ∀ s : 𝓞 L →+* ℂ, ‖s z‖ < 1) : z = 0 := by
  by_contra h0
  have h1 : (z : L) ≠ 0 := fun h => h0 (RingOfIntegers.ext h)
  obtain ⟨n, hn, h3⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one L ℂ h1 z.2
    fun φ => (hz (φ.comp (algebraMap (𝓞 L) L))).le
  have h4 : (algebraMap (𝓞 L) ℂ z) ^ n = 1 := by
    rw [algebraMap_ringOfIntegers_complex_apply, ← IntermediateField.coe_pow, h3]; rfl
  exact (hz (algebraMap (𝓞 L) ℂ)).ne (Complex.norm_eq_one_of_pow_eq_one h4 hn.ne')

theorem algEquiv_apply_eq_of_mem_field (σ : ℂ ≃ₐ[𝓞 L] ℂ) (z : ℂ) (hz : z ∈ L) : σ z = z := by
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (⟨z, hz⟩ : L)
  have e' : z = algebraMap (𝓞 L) ℂ a / algebraMap (𝓞 L) ℂ b := by
    rw [algebraMap_ringOfIntegers_complex_apply, algebraMap_ringOfIntegers_complex_apply, ← IntermediateField.coe_div]; exact (congrArg Subtype.val e).symm
  rw [e', map_div₀, AlgEquiv.commutes, AlgEquiv.commutes]
end

theorem rootOfUnity_mem_range_ringOfIntegers (M : IntermediateField ℚ ℂ) {N : ℕ} (hN : N ≠ 0) (z : ℂ) (hz : z ^ N = 1) :
    ∃ o : 𝓞 (CyclotomicCompositum₂ M N), algebraMap (𝓞 (CyclotomicCompositum₂ M N)) ℂ o = z := by
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨a, -, ha⟩ := (Complex.isPrimitiveRoot_exp N hN).eq_pow_of_pow_eq_one hz
  have hmem : zN N ∈ CyclotomicCompositum₂ M N := le_sup_right (a := M) (IntermediateField.mem_adjoin_simple_self ℚ (zN N))
  have hint : IsIntegral ℤ (⟨zN N, hmem⟩ : CyclotomicCompositum₂ M N) := by
    refine IsIntegral.of_pow (Nat.pos_of_ne_zero hN) ?_
    have : (⟨zN N, hmem⟩ : CyclotomicCompositum₂ M N) ^ N = 1 :=
      Subtype.ext (by simpa using (Complex.isPrimitiveRoot_exp N hN).pow_eq_one)
    rw [this]; exact isIntegral_one
  let o : 𝓞 (CyclotomicCompositum₂ M N) := ⟨⟨zN N, hmem⟩, (mem_integralClosure_iff ℤ _).2 hint⟩
  refine ⟨o ^ a, ?_⟩
  rw [map_pow, ← ha]; rfl

end TameTaylorWilesSystems.SupercuspidalCongruence
end
