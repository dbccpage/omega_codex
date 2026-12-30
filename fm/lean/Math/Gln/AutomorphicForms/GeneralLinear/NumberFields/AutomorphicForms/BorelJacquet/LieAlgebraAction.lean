import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Basic
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace LieAlgebraAction₂
open NormedSpace
section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {Φ : A → ℂ}
theorem at_unit (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) {x : A} (u : IsUnit x) : ContDiffAt ℝ (⊤ : ℕ∞) Φ x :=
  h.contDiffAt (Units.isOpen.mem_nhds u)
theorem der (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) {x : A} (u : IsUnit x) (X : A) :
    HasDerivAt (fun t : ℝ => Φ (x * exp (t • X))) (fderiv ℝ Φ x (x * X)) 0 := by
  have a : HasDerivAt (fun t : ℝ => x * exp (t • X)) (x * X) 0 := by
    simpa using (hasDerivAt_exp_smul_const X (0 : ℝ)).const_mul x
  exact ((at_unit h u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)
theorem fd (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) {x : A} (u : IsUnit x) : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) x :=
  (at_unit h u).fderiv_right (by simp)
theorem der_smooth (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) (X : A) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ Φ x (x * X)) {x | IsUnit x} := fun _ u =>
  ((fd h u).clm_apply (contDiffAt_id.mul contDiffAt_const)).contDiffWithinAt
theorem second (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) (X Y : A) :
    fderiv ℝ (fun x => fderiv ℝ Φ x (x * Y)) 1 X = fderiv ℝ (fderiv ℝ Φ) 1 X Y + fderiv ℝ Φ 1 (X * Y) := by
  have := (((fd h isUnit_one).differentiableAt (by simp)).hasFDerivAt.clm_apply ((hasFDerivAt_id (1 : A)).mul_const' Y)).fderiv
  simp only [id] at this
  rw [this]; simp [add_comm]
theorem bracket (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) (X Y : A) : fderiv ℝ Φ 1 (X * Y - Y * X) =
    fderiv ℝ (fun x => fderiv ℝ Φ x (x * Y)) 1 X - fderiv ℝ (fun x => fderiv ℝ Φ x (x * X)) 1 Y := by
  rw [second h, second h, ((at_unit h isUnit_one).isSymmSndFDerivAt (by simp)).eq X Y, map_sub]; ring
theorem conjugation₂ (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) (y : Aˣ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Φ ((y⁻¹).val * x * y.val)) {x | IsUnit x} :=
  h.comp ((contDiff_const.mul contDiff_id).mul contDiff_const).contDiffOn fun _ u => (y⁻¹.isUnit.mul u).mul y.isUnit
end

theorem swap (x : (Lie k n)ˣ) (y : G k n) : atInf x * y = y * atInf ((infPart y)⁻¹ * x * infPart y) :=
  (adelicAnalysis_aux_three_holds k n).ext _ _ (by simp only [← infPart_eq, map_mul (infPart (k := k)), inf_at]; group) fun v => by
    simp only [map_mul (gv v), atInf_eq, ((adelicAnalysis_aux_three_holds k n).jE _).2 v, one_mul, mul_one]
theorem comm (x : (Lie k n)ˣ) {y : G k n} (h : infPart y = 1) (g : G k n) : g * y * atInf x = g * atInf x * y := by
  rw [mul_assoc g _ y, swap, h, inv_one, one_mul, mul_one, mul_assoc]

theorem ex_conj (y : (Lie k n)ˣ) (X : Lie k n) :
    y⁻¹ * (Matrix.isUnit_exp X).unit * y = (Matrix.isUnit_exp (y.inv * X * y.val)).unit :=
  Units.ext (by simp only [Units.val_mul, IsUnit.unit_spec]; exact (Matrix.exp_units_conj' y X).symm)
theorem ex_swap (g y : G k n) (X : Lie k n) (t : ℝ) : g * ex (t • X) * y = g * y * ex (t • ((infPart y).inv * X * (infPart y).val)) := by
  rw [← smul_mul_assoc, ← mul_smul_comm, ex, ex, mul_assoc g, swap, ← mul_assoc g, ex_conj]

variable {φ : G k n → ℂ} {g : G k n} {Φ : Lie k n → ℂ}
theorem hasDerivAt_exp_fderiv (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) (e : ∀ h, φ (g * atInf h) = Φ h.val) (x : (Lie k n)ˣ) (X : Lie k n) :
    HasDerivAt (fun t : ℝ => φ (g * atInf x * ex (t • X))) (fderiv ℝ Φ x.val (x.val * X)) 0 := by
  refine (der h x.isUnit X).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [ex, mul_assoc g, ← map_mul, e]; rfl
theorem D_rep (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) (e : ∀ h, φ (g * atInf h) = Φ h.val) (X : Lie k n) (x : (Lie k n)ˣ) :
    D X φ (g * atInf x) = fderiv ℝ Φ x.val (x.val * X) := (hasDerivAt_exp_fderiv h e x X).deriv
theorem D_one (h : ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}) (e : ∀ h, φ (g * atInf h) = Φ h.val) (X : Lie k n) :
    D X φ g = fderiv ℝ Φ 1 X := by
  have := D_rep h e X 1
  rwa [map_one, mul_one, Units.val_one, one_mul] at this
theorem hasDerivAt_exp_lieDerivative (h : IsSmooth φ) (X : Lie k n) (g : G k n) : HasDerivAt (fun t : ℝ => φ (g * ex (t • X))) (D X φ g) 0 := by
  obtain ⟨Φ, h, e⟩ := h g
  have := hasDerivAt_exp_fderiv h e 1 X
  rw [map_one, mul_one] at this
  exact this.differentiableAt.hasDerivAt

theorem toLev (N : Set (G k n)) (hN : N ∈ 𝓝 (1 : G k n)) : ∃ M, ∀ φ, FixedBy N φ → Lev Set.univ M φ := by
  obtain ⟨ε, M, hε, -, h⟩ := (adelicAnalysis_aux_three_holds k n).nhd' N hN
  exact ⟨M, fun φ f y g hy => congrFun (f y (h y ⟨hy.1.trans hε.le, hy.2⟩) (inf_near hy)) g⟩

theorem cont (h : IsSmoothWithLevel φ) : Continuous φ := continuous_iff_continuousAt.2 fun g => by
  have C := adelicAnalysis_aux_three_holds k n
  obtain ⟨s, N, hN, f⟩ := h
  obtain ⟨Φ, h, e⟩ := s g
  have ci : Continuous (infPart : G k n → (Lie k n)ˣ) := C.cont.1
  have ca : Continuous (atInf : (Lie k n)ˣ → G k n) := C.cont.2.1
  have c0 : Continuous fun z : G k n => infPart (g⁻¹ * z) := ci.comp (continuous_const_mul _)
  have c1 : ContinuousAt (fun z : G k n => Φ (infPart (g⁻¹ * z)).val) g :=
    ContinuousAt.comp (f := fun z : G k n => (infPart (g⁻¹ * z)).val) (at_unit h (Units.isUnit _)).continuousAt
      (Units.continuous_val.comp c0).continuousAt
  have c2 : Tendsto (fun z : G k n => (g * atInf (infPart (g⁻¹ * z)))⁻¹ * z) (𝓝 g) (𝓝 1) :=
    ((continuous_const.mul (ca.comp c0)).inv.mul continuous_id).tendsto' _ _ (by simp)
  refine c1.congr ?_
  filter_upwards [c2.eventually hN] with z hz
  have := congrFun (f _ hz (by simp only [map_mul (infPart (k := k)), map_inv (infPart (k := k)), inf_at]; group))
    (g * atInf (infPart (g⁻¹ * z)))
  rw [R, mul_inv_cancel_left, e] at this
  exact this.symm

theorem cc_R (h : IsSmoothWithLevel φ) (y : G k n) : IsSmoothWithLevel (R y φ) := by
  obtain ⟨s, N, hN, f⟩ := h
  refine ⟨fun g => ?_, (fun z => y⁻¹ * z * y) ⁻¹' N, ?_, fun z hz hi => ?_⟩
  · obtain ⟨Φ, h, e⟩ := s (g * y)
    exact ⟨_, conjugation₂ h (infPart y), fun x => by rw [R, mul_assoc, swap, ← mul_assoc, e]; rfl⟩
  · exact ((continuous_const_mul _).mul continuous_const).tendsto' _ _ (by simp) hN
  · have := f _ hz (by simp [hi])
    conv_rhs => rw [← this]
    rw [R_R, R_R]; congr 1; group

theorem cc_D (h : IsSmoothWithLevel φ) (X : Lie k n) : IsSmoothWithLevel (D X φ) := by
  obtain ⟨s, N, hN, f⟩ := h
  refine ⟨fun g => ?_, N, hN, fun z hz hi => funext fun g => ?_⟩
  · obtain ⟨Φ, h, e⟩ := s g
    exact ⟨_, der_smooth h X, D_rep h e X⟩
  · simp only [R, D, ex, comm _ hi]
    congr 1; funext t; exact congrFun (f z hz hi) _

variable (k n) in
def P : Submodule ℂ (G k n → ℂ) where
  carrier := {φ | IsSmoothWithLevel φ}
  zero_mem' := ⟨fun _ => ⟨0, contDiffOn_const, fun _ => rfl⟩, Set.univ, univ_mem, fun _ _ _ => rfl⟩
  add_mem' := fun ⟨s, N, hN, f⟩ ⟨s', N', hN', f'⟩ =>
    ⟨fun g => let ⟨_, h, e⟩ := s g; let ⟨_, h', e'⟩ := s' g; ⟨_, h.add h', fun x => congrArg₂ (· + ·) (e x) (e' x)⟩,
      _, inter_mem hN hN', fun y hy hi => congrArg₂ (· + ·) (f y hy.1 hi) (f' y hy.2 hi)⟩
  smul_mem' := fun c _ ⟨s, N, hN, f⟩ =>
    ⟨fun g => let ⟨_, h, e⟩ := s g; ⟨_, contDiffOn_const.mul h, fun x => congrArg (c * ·) (e x)⟩,
      N, hN, fun y hy hi => congrArg (c • ·) (f y hy hi)⟩

def d0 (X : Lie k n) : Module.End ℂ (P k n) where
  toFun φ := ⟨D X φ.1, cc_D φ.2 X⟩
  map_add' φ ψ := Subtype.ext (funext fun g => ((hasDerivAt_exp_lieDerivative φ.2.1 X g).add (hasDerivAt_exp_lieDerivative ψ.2.1 X g)).deriv)
  map_smul' c φ := Subtype.ext (funext fun g => ((hasDerivAt_exp_lieDerivative φ.2.1 X g).const_mul c).deriv)

def d : Lie k n →ₗ[ℝ] Module.End ℂ (P k n) where
  toFun := d0
  map_add' X Y := LinearMap.ext fun φ => Subtype.ext (funext fun g => by
    obtain ⟨Φ, h, e⟩ := φ.2.1 g
    change D (X + Y) φ.1 g = D X φ.1 g + D Y φ.1 g
    simp only [D_one h e, map_add])
  map_smul' c X := LinearMap.ext fun φ => Subtype.ext (funext fun g => by
    obtain ⟨Φ, h, e⟩ := φ.2.1 g
    change D (c • X) φ.1 g = c • D X φ.1 g
    simp only [D_one h e, map_smul])
end LieAlgebraAction₂

open LieAlgebraAction₂ in
theorem borelJacquet_lie_algebra_action (hn : 0 < n) (h2 : St_gen k n) :
    St_lie k n := by
  refine ⟨toLev, fun M φ l => ⟨⟨_, (adelicAnalysis_aux_three_holds k n).opn 1 M one_pos, fun y hy hi => funext fun g => l y g ⟨?_, hy.2⟩⟩,
    fun X y g hy => ?_, fun x y g hy => ?_⟩, fun φ h => ⟨cont h, hasDerivAt_exp_lieDerivative h.1, fun y => ⟨cc_R h y, fun X => funext fun g => ?_⟩⟩,
    P k n, d, fun _ => Iff.rfl, fun _ _ => rfl, fun X Y => LinearMap.ext fun φ => Subtype.ext (funext fun g => ?_)⟩
  · rw [← infPart_eq, hi]; simp
  · simp only [D, ex, comm _ (inf_near hy), l y _ hy]
  · simp only [R, comm _ (inf_near hy), l y _ hy]
  · simp only [R, D, ex_swap]
  · obtain ⟨Φ, h, e⟩ := φ.2.1 g
    change D (X * Y - Y * X) φ.1 g = D X (D Y φ.1) g - D Y (D X φ.1) g
    rw [D_one h e, D_one (der_smooth h Y) (D_rep h e Y), D_one (der_smooth h X) (D_rep h e X)]
    exact LieAlgebraAction₂.bracket h X Y
end GeneralLinearForms.BorelJacquet
