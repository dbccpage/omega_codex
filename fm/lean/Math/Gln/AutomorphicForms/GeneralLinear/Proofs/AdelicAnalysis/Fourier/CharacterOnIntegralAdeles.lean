import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PureTensorFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

structure AdditiveCharacterProperties (k : Type) [Field k] [NumberField k] : Prop where
  add : ∀ x y : Ad k, psi (x + y) = psi x * psi y
  nrm : ∀ x : Ad k, ‖psi x‖ = 1
  cont : Continuous (psi (k := k))
  rat : ∀ ξ : k, psi (algebraMap k (Ad k) ξ) = 1
  itg : ∀ x : Ad k, IsIntegralAdele₂ x → psi x = ee (pinf x)

theorem ps_of (h : St_psi) : AdditiveCharacterProperties k := by
  obtain ⟨a, b, c, d, e⟩ := h k
  exact ⟨a, b, c, d, e⟩

theorem integralAdele_add (B : AdeleComponentProperties k) {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x + y) := fun v => by
  rw [map_add]; exact ((B.nrm v _).2.2 _).2.trans (max_le (hx v) (hy v))
theorem mul_integralAdele {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x * y) := fun v => by
  rw [map_mul, norm_mul]; exact mul_le_one₀ (hx v) (norm_nonneg _) (hy v)
theorem neg_integralAdele {x : Ad k} (hx : IsIntegralAdele₂ x) : IsIntegralAdele₂ (-x) := fun v => by rw [map_neg, norm_neg]; exact hx v
theorem integral_adele_einf (B : AdeleComponentProperties k) (p : EE k) : IsIntegralAdele₂ (infiniteInclusion p : Ad k) := fun v => by
  rw [(B.infiniteEmbeddingComponents p).2 v, norm_zero]; exact zero_le_one

theorem psi_zero (P : AdditiveCharacterProperties k) : psi (0 : Ad k) = 1 := by simpa using P.rat 0
theorem psi_sum (P : AdditiveCharacterProperties k) {ι : Type} (s : Finset ι) (f : ι → Ad k) : psi (∑ i ∈ s, f i) = ∏ i ∈ s, psi (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using psi_zero P
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, P.add, ih]
theorem archAddChar_eq_additiveCharacter_infiniteAdele (B : AdeleComponentProperties k) (P : AdditiveCharacterProperties k) (p : EE k) : ee p = psi (infiniteInclusion p : Ad k) := by
  rw [P.itg _ (integral_adele_einf B p), (B.infiniteEmbeddingComponents p).1]
theorem archAddChar_sum (B : AdeleComponentProperties k) (P : AdditiveCharacterProperties k) {ι : Type} (s : Finset ι) (f : ι → EE k) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  simp only [archAddChar_eq_additiveCharacter_infiniteAdele B P]; rw [map_sum, psi_sum P]
theorem continuous_archAddChar_of_properties (B : AdeleComponentProperties k) (P : AdditiveCharacterProperties k) : Continuous (ee (k := k)) := by
  have : (ee (k := k)) = fun p => psi (infiniteInclusion p : Ad k) := funext (archAddChar_eq_additiveCharacter_infiniteAdele B P)
  rw [this]; exact P.cont.comp B.cont.2.1

theorem infinitePart_inv_eq_one {M : (Ad k)ˣ} (h : pinf M.val = 1) : pinf (M⁻¹).val = 1 := by
  have := congrArg pinf M.mul_inv
  rwa [map_mul, h, one_mul, map_one] at this

theorem localPart_sum_localAdele (B : AdeleComponentProperties k) (S : Finset (Pl k)) (w : Ad k) (u : Pl k) :
    pv u (∑ v ∈ S, ev v (pv v w)) = if u ∈ S then pv u w else 0 := by
  rw [map_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single u]
    · exact (B.ev u _).2.1
    · intro b _ hb; exact (B.ev b _).2.2 u (Ne.symm hb)
    · exact fun h' => absurd h h'
  · refine Finset.sum_eq_zero fun b hb => (B.ev b _).2.2 u ?_
    rintro rfl; exact h hb

theorem psi_fin (B : AdeleComponentProperties k) (P : AdditiveCharacterProperties k) {D : (Ad k)ˣ} (hD : IsDif D) {w : Ad k} (hw : IsIntegralAdele₂ w) (h0 : pinf w = 0) :
    psi (D.val * w) = 1 := by
  have hfin := Filter.eventually_cofinite.1 (B.ae D.val)
  set S : Finset (Pl k) := hfin.toFinset with hS
  have e : D.val * w = D.val * (w - ∑ v ∈ S, ev v (pv v w)) + ∑ v ∈ S, D.val * ev v (pv v w) := by
    rw [← Finset.mul_sum, ← mul_add, sub_add_cancel]
  have h1 : IsIntegralAdele₂ (D.val * (w - ∑ v ∈ S, ev v (pv v w))) := fun u => by
    rw [map_mul, map_sub, localPart_sum_localAdele B]
    split_ifs with h
    · simp
    · rw [sub_zero, norm_mul]
      have : ‖pv u D.val‖ ≤ 1 := by
        by_contra hc; exact h (by rw [hS, Set.Finite.mem_toFinset]; exact hc)
      exact mul_le_one₀ this (norm_nonneg _) (hw u)
  have h2 : pinf (D.val * (w - ∑ v ∈ S, ev v (pv v w))) = 0 := by
    rw [map_mul, map_sub, h0, map_sum, Finset.sum_eq_zero fun v _ => (B.ev v _).1]; simp
  rw [e, P.add, P.itg _ h1, h2, psi_sum P, Finset.prod_eq_one, mul_one, archAddChar_eq_additiveCharacter_infiniteAdele B P, map_zero, psi_zero P]
  intro v _
  have := (hD.2.2 v 1).2 (by simp) (pv v w) (hw v)
  rwa [one_mul] at this

theorem psi_dif (B : AdeleComponentProperties k) (P : AdditiveCharacterProperties k) {D : (Ad k)ˣ} (hD : IsDif D) {u : Ad k} (hu : IsIntegralAdele₂ u) :
    psi (D.val * u) = ee (pinf u) := by
  have e : D.val * u = infiniteInclusion (pinf u) + D.val * (u - infiniteInclusion (pinf u)) := by
    have : D.val * infiniteInclusion (pinf u) = infiniteInclusion (pinf u) := by
      refine B.ext _ _ ?_ fun v => ?_
      · rw [map_mul, hD.1, one_mul]
      · rw [map_mul, (B.infiniteEmbeddingComponents _).2 v, mul_zero]
    rw [mul_sub, this]; ring
  rw [e, P.add, psi_fin B P hD (by simpa [sub_eq_add_neg] using integralAdele_add B hu (neg_integralAdele (integral_adele_einf B _))), mul_one, ← archAddChar_eq_additiveCharacter_infiniteAdele B P]
  rw [map_sub, (B.infiniteEmbeddingComponents _).1, sub_self]

theorem psi_key (B : AdeleComponentProperties k) (P : AdditiveCharacterProperties k) {m : ℕ} {D M : (Ad k)ˣ} {e x y : Fin m → Ad k} (hD : IsDif D) (hM : pinf M.val = 1)
    (he : ∀ i, pinf (e i) = 0) (hx : ∀ i, IsIntegralAdele₂ ((M⁻¹).val * (x i - e i))) (hy : ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i)) :
    psi (x ⬝ᵥ y) = psi (e ⬝ᵥ y) * ee ((pinf ∘ x) ⬝ᵥ (pinf ∘ y)) := by
  have e1 : x ⬝ᵥ y = e ⬝ᵥ y + ∑ i, D.val * ((M⁻¹).val * (x i - e i) * ((M * D⁻¹).val * y i)) := by
    simp only [dotProduct]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a1 : D.val * (D⁻¹).val = 1 := D.mul_inv
    have a2 : M.val * (M⁻¹).val = 1 := M.mul_inv
    rw [Units.val_mul]
    linear_combination (-(x i - e i) * y i * M.val * (M⁻¹).val) * a1 - ((x i - e i) * y i) * a2
  rw [e1, P.add, psi_sum P]
  simp only [dotProduct]
  rw [archAddChar_sum B P]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [psi_dif B P hD (mul_integralAdele (hx i) (hy i))]
  congr 1
  simp only [map_mul, map_sub, Units.val_mul, infinitePart_inv_eq_one hM, infinitePart_inv_eq_one hD.1, hM, he i, Function.comp]
  ring

theorem psi_non (B : AdeleComponentProperties k) {m : ℕ} {D M : (Ad k)ˣ} {y : Fin m → Ad k} (hD : IsDif D)
    (hy : ¬ ∀ i, IsIntegralAdele₂ ((M * D⁻¹).val * y i)) :
    ∃ t : Fin m → Ad k, (∀ i, pinf (t i) = 0) ∧ (∀ i, IsIntegralAdele₂ ((M⁻¹).val * t i)) ∧ psi (t ⬝ᵥ y) ≠ 1 := by
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  unfold IsIntegralAdele₂ at hi
  push Not at hi
  obtain ⟨v, hv⟩ := hi
  have h := (hD.2.2 v (pv v ((M * D⁻¹).val * y i))).not.2 (not_le.2 hv)
  push Not at h
  obtain ⟨x0, hx0, hne⟩ := h
  have a1 : D.val * (D⁻¹).val = 1 := D.mul_inv
  have a2 : (M⁻¹).val * M.val = 1 := M.inv_mul
  refine ⟨Pi.single i (M.val * ev v x0), fun j => ?_, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same, map_mul, (B.ev v x0).1, mul_zero]
    · rw [Pi.single_eq_of_ne hj, map_zero]
  · by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same, ← mul_assoc, a2, one_mul]
      intro u
      by_cases hu : u = v
      · subst hu; rw [(B.ev u x0).2.1]; exact hx0
      · rw [(B.ev v x0).2.2 u hu, norm_zero]; exact zero_le_one
    · rw [Pi.single_eq_of_ne hj, mul_zero]; intro u; rw [map_zero, norm_zero]; exact zero_le_one
  · rw [single_dotProduct]
    convert hne using 2
    refine B.ext _ _ ?_ fun u => ?_
    · simp only [map_mul, (B.ev v _).1, mul_zero, zero_mul]
    · by_cases hu : u = v
      · subst hu
        have a1' := congrArg (pv u) a1
        simp only [map_mul, map_one] at a1'
        simp only [map_mul, (B.ev u _).2.1, Units.val_mul]
        linear_combination (-(pv u M.val) * x0 * pv u (y i)) * a1'
      · simp only [map_mul, (B.ev v _).2.2 u hu, mul_zero, zero_mul]

end GeneralLinearForms.Proofs₂.PureTensorFourierTransform
