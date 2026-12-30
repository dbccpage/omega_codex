import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.FourierCube
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.QuasiPeriod

open Abc.Holomorphic
namespace Abc.ThetaFunction

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

section
open MeasureTheory Filter Topology

variable {k : ℝ} {F : RealVector n → ℂ}

noncomputable def fourierCoefficient (k : ℝ) (F : RealVector n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in unitCube 0,
    expPiI (-(k * (complexOfReal a ⬝ᵥ complexOfReal x) + 2 * (complexOfInt l ⬝ᵥ complexOfReal x))) *
    F (a, x)

structure IsQuasiPeriodic (k : ℝ) (F : RealVector n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + realOfInt m) = expPiI (k * (complexOfReal a ⬝ᵥ complexOfInt m)) * F (a, x)
  p₂ : ∀ x m, F (realOfInt m, x) = expPiI (-(k * (complexOfInt m ⬝ᵥ complexOfReal x))) * F (0, x)

omit [DecidableEq n] in
theorem ofReal_dotProduct (a b : n → ℝ) :
    ((a ⬝ᵥ b : ℝ) : ℂ) = complexOfReal a ⬝ᵥ complexOfReal b := by simp [dotProduct, complexOfReal]

omit [DecidableEq n] in
theorem isQuasiPeriodic_of_levelTranslate {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 →
    e l = 0)
    (h : ∀ l, levelTranslate k (latticeVector l) F = (-1 : ℂ) ^ e l • F) : IsQuasiPeriodic k F := by
  have l1 (m : n → ℤ) : latticeVector (0, m) = (0, realOfInt m) := by
    ext i <;> simp [latticeVector, realOfInt]
  have l2 (m : n → ℤ) : latticeVector (m, 0) = (realOfInt m, 0) := by
    ext i <;> simp [latticeVector, realOfInt]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, levelTranslate, l1, realSymplectic] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, ofReal_dotProduct, complexOfReal_realOfInt,
      Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← expPiI_add, dotProduct_comm]
    simp [expPiI_zero]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, levelTranslate, l2, realSymplectic] at this
    simp only [zero_dotProduct, sub_zero, ofReal_dotProduct, complexOfReal_realOfInt,
      Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← expPiI_add]
    simp [expPiI_zero]

theorem fourierCoefficient_eq_mul (h : IsPeriodMatrix Ω) (hF : IsHolomorphicSection Ω k F)
    (hi : IsQuasiPeriodic k F) (a : n → ℝ) (l : n → ℤ) :
    fourierCoefficient k F a l = expPiI (k * (complexOfReal a ⬝ᵥ Ω *ᵥ complexOfReal a) + 2 *
      (complexOfInt l ⬝ᵥ Ω *ᵥ complexOfReal a)) * fourierCoefficient k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  have p (z : n → ℂ) (m : n → ℤ) : f (z + complexOfInt m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, periodPoint, complexOfReal_add_eq, complexOfReal_realOfInt, ← add_assoc] at this
    rw [dotProduct_add _ _ (complexOfInt m), mul_add, expPiI_add, mul_comm (expPiI _),
      mul_assoc] at this
    simpa only [hP, periodPoint] using mul_left_cancel₀ (expPiI_apply_ne_zero _)
      (mul_left_cancel₀ (expPiI_apply_ne_zero _) this)
  have c := integral_unitCube_add_complexOfReal (h := fun z =>
    expPiI (-(2 * (complexOfInt l ⬝ᵥ z))) * f z)
    (analyticOnNhd_of_differentiableOn isOpen_univ (Differentiable.differentiableOn (by
      refine (differentiable_expPiI.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, expPiI_add, ← mul_neg _ (_ ⬝ᵥ complexOfInt m),
        ← dotProduct_neg, show -complexOfInt m = complexOfInt (-m) from funext fun i => by
          simp [complexOfInt], expPiI_two_mul_dotProduct_complexOfInt, mul_one])
    (Ω *ᵥ complexOfReal a)
  simp only [fourierCoefficient, e, periodPoint, complexOfReal_zero, mulVec_zero, zero_dotProduct,
    mul_zero, zero_add, expPiI_zero, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← expPiI_add, ← expPiI_add]
  simp only [dotProduct_add]
  ring_nf

theorem eq_zero_of_fourierCoefficient_eq_zero {k : ℕ} (hk : k ≠ 0) (h : IsPeriodMatrix Ω)
    (hF : IsHolomorphicSection Ω k F) (hi : IsQuasiPeriodic k F)
    (h0 : ∀ r : n → Fin k, fourierCoefficient k F 0 (fun i => r i) = 0) : F = 0 := by
  have k0 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : fourierCoefficient k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) k0
      have := Int.emod_nonneg (l i) k0.ne'
      omega⟩
    have e : complexOfInt l = complexOfInt (fun i => r i) + (k : ℂ) • complexOfInt fun i =>
      l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) k0.ne'), Int.emod_add_mul_ediv]
      simp only [complexOfInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := fourierCoefficient_eq_mul h hF hi (realOfInt fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, fourierCoefficient, fourierCoefficient]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← expPiI_add, e, complexOfReal_realOfInt, complexOfReal_zero]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuous
  have := eq_zero_of_integral_unitCube_eq_zero (g := fun x =>
    expPiI (-(k * (complexOfReal a ⬝ᵥ complexOfReal x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, complexOfReal_add_eq, complexOfReal_realOfInt, dotProduct_add, ← mul_assoc,
      ← expPiI_add, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := fourierCoefficient_eq_mul h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [fourierCoefficient, ← mul_assoc, ← expPiI_add, neg_add, add_comm,
        ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (expPiI_apply_ne_zero _)

omit [DecidableEq n] in
theorem fourierCoefficient_sum {α : Type} [Fintype α] {F : α → RealVector n → ℂ} (c : ∀ i,
    Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) :
      fourierCoefficient k (∑ i, g i • F i) a l = ∑ i, g i * fourierCoefficient k (F i) a l := by
  simp only [fourierCoefficient, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => integrableOn_unitCube (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem IsQuasiPeriodic.sum {α : Type} [Fintype α] {F : α → RealVector n → ℂ} (h : ∀ i,
    IsQuasiPeriodic k (F i)) (g : α → ℂ) :
    IsQuasiPeriodic k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem isHolomorphicSection_sum {α : Type} [Fintype α] {F : α → RealVector n → ℂ} (h : ∀ i,
    IsHolomorphicSection Ω k (F i)) (g : α → ℂ) :
    IsHolomorphicSection Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (IsHolomorphicSection Ω k) (fun _ _ => IsHolomorphicSection.add) ⟨0,
    differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem isQuasiPeriodic_realTheta (h : IsPeriodMatrix Ω) : IsQuasiPeriodic 1 (realTheta Ω) :=
  isQuasiPeriodic_of_levelTranslate (fun _ => id) h.levelTranslate_latticeVector_realTheta

theorem fourierCoefficient_realTheta (h : IsPeriodMatrix Ω) (a : n → ℝ) :
    fourierCoefficient 1 (realTheta Ω) a 0 = expPiI (complexOfReal a ⬝ᵥ Ω *ᵥ complexOfReal a) := by
  have z : complexOfInt (0 : n → ℤ) = 0 := funext fun i => by simp [complexOfInt]
  have e (l : n → ℤ) (x : n → ℝ) :
    expPiI (complexOfInt l ⬝ᵥ (Ω *ᵥ complexOfInt l + 2 • complexOfReal x)) =
      expPiI (complexOfInt l ⬝ᵥ Ω *ᵥ complexOfInt l) * expPiI
        (2 * (complexOfInt l ⬝ᵥ complexOfReal x)) := by
    rw [dotProduct_add, expPiI_add, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖expPiI (2 * (complexOfInt l ⬝ᵥ complexOfReal x))‖ = 1 := by
    rw [← complexOfReal_realOfInt, ← ofReal_dotProduct, expPiI, norm_exp]
    simp
  have n2 (l : n → ℤ) : ‖expPiI (complexOfInt l ⬝ᵥ Ω *ᵥ complexOfInt l)‖ =
      Real.exp (-(Real.pi * (realOfInt l ⬝ᵥ Ω.map im *ᵥ realOfInt l))) := by
    rw [expPiI, norm_exp]
    simp [complexOfInt, realOfInt, dotProduct, mulVec]
  have h1 : fourierCoefficient 1 (realTheta Ω) 0 0 = 1 := by
    simp only [fourierCoefficient, realTheta, riemannTheta, periodPoint, complexOfReal_zero, z,
      zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, expPiI_zero, one_mul]
    change ∫ x in unitCube 0, ∑' l :
      n → ℤ, expPiI (complexOfInt l ⬝ᵥ (Ω *ᵥ complexOfInt l + 2 • complexOfReal x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => integrableOn_unitCube (by fun_prop)) (by
      simpa [n1, n2, measureReal_def, volume_unitCube] using summable_exp_neg_quadratic h.2)]
    simp only [integral_const_mul, integral_unitCube_expPiI]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, expPiI_zero]
  rw [fourierCoefficient_eq_mul h h.isHolomorphicSection_realTheta (isQuasiPeriodic_realTheta h),
    h1]
  simp [z]

theorem hasDerivAt_expPiI_comp {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => expPiI (q u)) (Real.pi * I * q' * expPiI (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end

theorem IsPeriodMatrix.realTheta_ne_zero (h : IsPeriodMatrix Ω) : realTheta Ω ≠ 0 := by
  intro e
  have := fourierCoefficient_realTheta h 0
  rw [e] at this
  exact expPiI_apply_ne_zero _ (this.symm.trans (by simp [fourierCoefficient]))

theorem IsPeriodMatrix.card_le_pow_of_linearIndependent (h : IsPeriodMatrix Ω) {k : ℕ} (hk : k ≠ 0)
    {α : Type} [Fintype α] {F : α → RealVector n → ℂ}
    (hF : ∀ i, IsHolomorphicSection Ω k (F i))
    (hl : ∀ i l, levelTranslate k (latticeVector l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have i1 := fun i => isQuasiPeriodic_of_levelTranslate (k := k) (e := fun l =>
    k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => fourierCoefficient k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (eq_zero_of_fourierCoefficient_eq_zero hk h (isHolomorphicSection_sum hF g)
        (IsQuasiPeriodic.sum i1 g) fun r => by
        rw [fourierCoefficient_sum fun i => (hF i).continuous]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem IsPeriodMatrix.exists_eq_smul_realTheta (h : IsPeriodMatrix Ω) {F : RealVector n →
    ℂ} (hF : IsHolomorphicSection Ω 1 F)
    (hl : ∀ l, levelTranslate 1 (latticeVector l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) :
      ∃ c : ℂ, F = c • realTheta Ω := by
  have h1 : ∀ i : Fin 2, IsHolomorphicSection Ω 1 (![F, realTheta Ω] i) :=
    Fin.forall_fin_two.2 ⟨hF, h.isHolomorphicSection_realTheta⟩
  have h2 : ∀ i : Fin 2, IsQuasiPeriodic 1 (![F, realTheta Ω] i) :=
    Fin.forall_fin_two.2 ⟨isQuasiPeriodic_of_levelTranslate (fun _ => id) hl,
      isQuasiPeriodic_realTheta h⟩
  have := eq_zero_of_fourierCoefficient_eq_zero (k := 1) one_ne_zero h (F := ∑ i,
    ![1, -fourierCoefficient 1 F 0 0] i • ![F, realTheta Ω] i)
    (by rw [Nat.cast_one]; exact isHolomorphicSection_sum h1 _) (by
      rw [Nat.cast_one]; exact IsQuasiPeriodic.sum h2 _) fun r => by
      rw [Nat.cast_one, fourierCoefficient_sum fun i => (h1 i).continuous,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [fourierCoefficient_realTheta h, complexOfReal_zero, expPiI_zero]
  exact ⟨fourierCoefficient 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem deriv_eq_zero_of_deriv_realTheta {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U,
      IsPeriodMatrix (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsRationalVector a → deriv (fun u => realTheta (W u) a) τ = c * realTheta
      (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    expPiI (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * riemannTheta (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have z1 : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have an : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analyticOnNhd_of_differentiableOn o (differentiable_expPiI.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 z1 j)))).mul (analyticOnNhd_riemannTheta o w z1 fun z hz => h _ hz.1)
  have e1 : (fun a : RealVector n => fderiv ℂ Φ (τ, complexOfReal a.1, complexOfReal a.2) (1,
    0)) = fun a => c * realTheta (W τ) a :=
    Continuous.ext_on dense_isRationalVector ((continuousOn_fderiv_fst an).comp_continuous
      (f := fun a : RealVector n => (τ, complexOfReal a.1, complexOfReal a.2)) (by
        fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).isHolomorphicSection_realTheta.continuous)
      fun a ha => (hasDerivAt_fst_of_analyticOnNhd an hτ (complexOfReal a.1,
        complexOfReal a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (complexOfReal a ⬝ᵥ D *ᵥ complexOfReal a) = c := by
    have d1 := hasDerivAt_integral_unitCube hU an (p := fun x => (complexOfReal a, complexOfReal x))
      (by fun_prop)
      (w := fun x =>
        expPiI (-((1 : ℝ) * (complexOfReal a ⬝ᵥ complexOfReal x) + 2 *
          (complexOfInt 0 ⬝ᵥ complexOfReal x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => complexOfReal a ⬝ᵥ W u *ᵥ complexOfReal a)
      (complexOfReal a ⬝ᵥ D *ᵥ complexOfReal a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((hasDerivAt_expPiI_comp d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => fourierCoefficient_realTheta (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * fourierCoefficient 1 (realTheta (W τ)) a 0 = _ at d3
    rw [fourierCoefficient_realTheta (h τ hτ)] at d3
    exact (mul_right_cancel₀ (expPiI_apply_ne_zero _) d3).symm
  have c0 : c = 0 := by simpa [complexOfReal_zero] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (eq_zero_of_quadratic_eq_zero s fun a => by simpa [c0] using e2 a) i) j

end Abc.ThetaFunction
