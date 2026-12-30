import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.CartierOperator.Coefficients

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res MvPowerSeries AbsoluteGrothendieck.ClassGroupPTorsion.C TensorProduct Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {g : ℕ}
def coeffFunctional₂ (ϑ : Y.F →ₐ[k] LaurentSeries k) (n : ℤ) : Y.F →ₗ[k] k where
  toFun a := (ϑ a).coeff n
  map_add' a b := by simp
  map_smul' c a := by simp [laurent_coeff_algHom_smul]
omit [IsAlgClosed k] in
theorem coeffFunctional_one (ϑ : Y.F →ₐ[k] LaurentSeries k) {n : ℤ} (h : n ≠ 0) : coeffFunctional₂ ϑ n 1 = 0 := by
  show (ϑ 1).coeff n = 0
  rw [map_one, HahnSeries.coeff_one, if_neg h]
omit [IsAlgClosed k] in
theorem sum_range_eq_sum_componentVector {S : Type} [CommRing S] [Algebra k S] (θ : Fin g → Y.F →ₐ[k] LaurentSeries k) (n : ℕ) (π : MvPowerSeries (Fin g) k →ₐ[k] S) (l : Fin g × Fin (n + 1) → S) (h : Y.F) :
    ∑ i, ∑ r ∈ Finset.range (n + 1), (if hr : r < n + 1 then l (i, ⟨r, hr⟩) else 0) * π (al θ (n + 1) i r h) = ∑ b, l b * π (componentVector θ (n + 1) h b) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [dif_pos r.2]
  rfl
def dualFunctionProperty (p : ℕ) (d : Derivation k Y.F Y.F) (K D : Dv k Y.F) (θ : Fin g → Y.F →ₐ[k] LaurentSeries k) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra k S] [IsLocalRing S] [Module.Finite k S] (π : MvPowerSeries (Fin g) k →ₐ[k] S) (q : ℕ) (l : Fin g → ℕ → S) o, l o q = 1 →
  (∀ h ∈ LL (K + (q + 1) • D), ∑ i, ∑ r ∈ Finset.range (q + 1), l i r * π (al θ (q + 1) i r h) = 0) → ∃ f f' : S ⊗[k] Y.F, f * f' = 1 ∧ f' ∈ (RiemannRochSubmodule₅ ((q + 1) • D)).baseChange S ∧
    (∀ i (φ : Y.F →ₗ[k] k), (∀ a, φ a = (θ i a).coeff (-(q + 1))) → Associated (cf S φ f') (π (.X i))) ∧ (q + 1 = p → (d : Y.F →ₗ[k] Y.F).lTensor S f * f' ∈ IsLocalRing.maximalIdeal S • (RiemannRochSubmodule₅ K).baseChange S)
def boundedOrderProperty (p g : ℕ) (d : Derivation k Y.F Y.F) (K D : Dv k Y.F) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra k S] [IsLocalRing S] [Module.Finite k S] (f f' : S ⊗[k] Y.F), f * f' = 1 → f' ∈ (RiemannRochSubmodule₅ (p • D)).baseChange S →
  (d : Y.F →ₗ[k] Y.F).lTensor S f * f' ∈ IsLocalRing.maximalIdeal S • (RiemannRochSubmodule₅ K).baseChange S → ∀ φ : Y.F →ₗ[k] k, φ 1 = 0 → cf S φ f' ^ p ^ g = 0
variable {d : Derivation k Y.F Y.F} {K D : Dv k Y.F} {P : Fin g → Place k Y.F} {u : Fin g → Y.F} {θ : Fin g → Y.F →ₐ[k] LaurentSeries k}
theorem eq_smul_one_of_mem_LS (H : ijD d K D P u θ) {a : Y.F} (ha : a ∈ RiemannRochSubmodule₅ D) : ∃ c : k, a = c • 1 := by
  have one : (1 : Y.F) ∈ RiemannRochSubmodule₅ D := (mem_riemannRochSpace D 1).2 (Or.inr fun V => by
    rw [ord_one, H.hD, Finsupp.finsetSum_apply, Left.neg_nonpos_iff]
    exact Finset.sum_nonneg fun i _ => by
      classical
      rw [Finsupp.single_apply]
      split_ifs <;> norm_num)
  have fr : Module.finrank k (RiemannRochSubmodule₅ D) = 1 := H.ns
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, one⟩ : RiemannRochSubmodule₅ D) fun h => one_ne_zero (congrArg Subtype.val h)).1 fr ⟨a, ha⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩
theorem smul_single_mem_sectionComponentModule_one (H : ijD d K D P u θ) {p : ℕ} (du : dualFunctionProperty p d K D θ) (o i : Fin g) :
    (X i : MvPowerSeries (Fin g) k) • (Pi.single (o, Fin.last 0) 1 : Fin g × Fin (0 + 1) → MvPowerSeries (Fin g) k) ∈ sectionComponentModule θ (K + (0 + 1) • D) (0 + 1) :=
  noExactForm_key _ _ (sectionComponentModule_sup_span_eq_top H 0 o) (constantCoeff_eq_zero_of_mem_sectionComponentModule H 0 o) _ fun S _ _ _ _ π l hl hw => by
    obtain ⟨f, f', -, m', as, -⟩ := du S π 0 (fun i r => if hr : r < 0 + 1 then l (i, ⟨r, hr⟩) else 0) o (by
      rw [dif_pos (Nat.lt_succ_self 0)]
      exact hl) (fun h hh => by
      rw [sum_range_eq_sum_componentVector]
      exact hw _ (Submodule.subset_span ⟨h, hh, rfl⟩))
    have kz : ∀ a ∈ RiemannRochSubmodule₅ ((0 + 1) • D), coeffFunctional₂ (θ i) (-(((0 : ℕ) : ℤ) + 1)) a = 0 := fun a ha => by
      rw [zero_add, one_smul] at ha
      obtain ⟨c, rfl⟩ := eq_smul_one_of_mem_LS H ha
      rw [map_smul, coeffFunctional_one _ (by norm_num), smul_zero]
    have a1 := as i (coeffFunctional₂ (θ i) (-(((0 : ℕ) : ℤ) + 1))) fun a => rfl
    rw [cf_eq_zero_of_mem_baseChange _ _ kz m'] at a1
    exact (associated_zero_iff_eq_zero _).1 a1.symm
theorem pow_smul_single_mem_sectionComponentModule (H : ijD d K D P u θ) (n : ℕ) (du : dualFunctionProperty (n + 1) d K D θ) (pr : boundedOrderProperty (n + 1) g d K D) (o i : Fin g) :
    (X i : MvPowerSeries (Fin g) k) ^ (n + 1) ^ g • (Pi.single (o, Fin.last n) 1 : Fin g × Fin (n + 1) → MvPowerSeries (Fin g) k) ∈ sectionComponentModule θ (K + (n + 1) • D) (n + 1) :=
  noExactForm_key _ _ (sectionComponentModule_sup_span_eq_top H n o) (constantCoeff_eq_zero_of_mem_sectionComponentModule H n o) _ fun S _ _ _ _ π l hl hw => by
    obtain ⟨f, f', e1, m', as, dl⟩ := du S π n (fun i r => if hr : r < n + 1 then l (i, ⟨r, hr⟩) else 0) o (by
      rw [dif_pos (Nat.lt_succ_self n)]
      exact hl) (fun h hh => by
      rw [sum_range_eq_sum_componentVector]
      exact hw _ (Submodule.subset_span ⟨h, hh, rfl⟩))
    have z := pr S f f' e1 m' (dl rfl) (coeffFunctional₂ (θ i) (-((n : ℤ) + 1))) (coeffFunctional_one _ (by omega))
    obtain ⟨υ, hυ⟩ := as i (coeffFunctional₂ (θ i) (-((n : ℤ) + 1))) fun a => rfl
    rw [map_pow, ← hυ, mul_pow, z, zero_mul]
theorem mem_sectionComponentModule_one_iff (H : ijD d K D P u θ) {p : ℕ} (du : dualFunctionProperty p d K D θ) (o : Fin g) (r : MvPowerSeries (Fin g) k) :
    r • (Pi.single (o, Fin.last 0) 1 : Fin g × Fin (0 + 1) → MvPowerSeries (Fin g) k) ∈ sectionComponentModule θ (K + (0 + 1) • D) (0 + 1) ↔ constantCoeff r = 0 := by
  refine ⟨constantCoeff_eq_zero_of_mem_sectionComponentModule H 0 o r, fun h => ?_⟩
  have le : Ideal.span (Set.range (X : Fin g → MvPowerSeries (Fin g) k)) ≤
      (sectionComponentModule θ (K + (0 + 1) • D) (0 + 1)).comap (LinearMap.toSpanSingleton (MvPowerSeries (Fin g) k) _ (Pi.single (o, Fin.last 0) 1)) := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    simpa using smul_single_mem_sectionComponentModule_one H du o i)
  have hm : r ∈ Ideal.span (Set.range (X : Fin g → MvPowerSeries (Fin g) k)) := by
    rw [← maximalIdeal_eq_span_X₂]
    exact mem_maximalIdeal_iff_constantCoeff.2 h
  simpa using le hm
def componentMatrix (θ : Fin g → Y.F →ₐ[k] LaurentSeries k) {E : Dv k Y.F} (q : ℕ) {a : ℕ} (b : Module.Basis (Fin a) k (RiemannRochSubmodule₅ E)) : Matrix (Fin g × Fin q) (Fin a) (MvPowerSeries (Fin g) k) :=
  Matrix.of fun y j => componentVector θ q (b j : Y.F) y
omit [IsAlgClosed k] in
theorem componentVector_eq_mulVec (θ : Fin g → Y.F →ₐ[k] LaurentSeries k) {E : Dv k Y.F} (q : ℕ) {a : ℕ} (b : Module.Basis (Fin a) k (RiemannRochSubmodule₅ E)) (h : RiemannRochSubmodule₅ E) :
    componentVector θ q (h : Y.F) = componentMatrix θ q b *ᵥ fun j => C (b.repr h j) := by
  conv_lhs => rw [← b.sum_repr h]
  ext1 y
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, componentMatrix, Matrix.of_apply, smul_eq_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
theorem mem_sectionComponentModule_iff (θ : Fin g → Y.F →ₐ[k] LaurentSeries k) {E : Dv k Y.F} (q : ℕ) {a : ℕ} (b : Module.Basis (Fin a) k (RiemannRochSubmodule₅ E)) (x : Fin g × Fin q → MvPowerSeries (Fin g) k) :
    x ∈ sectionComponentModule θ E q ↔ ∃ v, x = componentMatrix θ q b *ᵥ v := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, hh, rfl⟩ := hx
      exact ⟨_, componentVector_eq_mulVec θ q b ⟨h, Submodule.subset_span hh⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨v + w, (Matrix.mulVec_add _ _ _).symm⟩
    | smul r x _ hx =>
      obtain ⟨v, rfl⟩ := hx
      exact ⟨r • v, (Matrix.mulVec_smul _ _ _).symm⟩
  · rintro ⟨v, rfl⟩
    have e : componentMatrix θ q b *ᵥ v = ∑ j, v j • componentVector θ q (b j : Y.F) := by
      ext1 y
      simp [Matrix.mulVec, dotProduct, componentMatrix, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b j : Y.F), (mem_riemannRochSpace _ _).1 (b j).2, rfl⟩)
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
