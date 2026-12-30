import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Steps
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.TranslateDifferenceBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace Lie
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {π : Aˣ →* (V →L[ℂ] V)}

variable (π) in
def dr (X : A) (v : V) : V := fderiv ℝ (SmoothVectorOrbitMap.orb π v) 1 X
variable (π) in
def wr (L : List A) (v : V) : V := L.foldr (dr π) v

omit [FiniteDimensional ℝ A] in
theorem ds {v} (h : SmoothVectorOrbitMap.IsSmoothVector₂ π v) : (v, fderiv ℝ (SmoothVectorOrbitMap.orb π v) 1) ∈ SmoothVectorOrbitMap.OrbitDerivativeGraph π := ((h 1).differentiableAt (by simp)).hasFDerivAt
omit [FiniteDimensional ℝ A] in
theorem deriv_eq_of_mem_graph {p : V × (A →L[ℝ] V)} (h : p ∈ SmoothVectorOrbitMap.OrbitDerivativeGraph π) (X) : dr π X p.1 = p.2 X := by
  rw [dr, HasFDerivAt.fderiv h]
omit [FiniteDimensional ℝ A] in
theorem dr_translate_eq_conj {v L} (h : (v, L) ∈ SmoothVectorOrbitMap.OrbitDerivativeGraph π) (g : Aˣ) (X) : dr π X (π g v) = π g (dr π (↑g⁻¹ * X * g) v) := by
  rw [deriv_eq_of_mem_graph h]; exact deriv_eq_of_mem_graph (SmoothVectorOrbitMap.dpi_mem_DS h g) X
omit [FiniteDimensional ℝ A] in
theorem fd_at {v L} (h : (v, L) ∈ SmoothVectorOrbitMap.OrbitDerivativeGraph π) (g : Aˣ) (X) : fderiv ℝ (SmoothVectorOrbitMap.orb π v) g X = π g (dr π (↑g⁻¹ * X) v) := by
  rw [(SmoothVectorOrbitMap.hasFDerivAt_orb_of_mem_DS h g.isUnit).fderiv, deriv_eq_of_mem_graph h, SmoothVectorOrbitMap.dd, SmoothVectorOrbitMap.orb_unit, Ring.inverse_unit]
  simp [SmoothVectorOrbitMap.dπ, mul_assoc]
theorem orb_dr_eventuallyEq_fderiv {v L} (h : (v, L) ∈ SmoothVectorOrbitMap.OrbitDerivativeGraph π) (Y) : SmoothVectorOrbitMap.orb π (dr π Y v) =ᶠ[𝓝 1] fun m => fderiv ℝ (SmoothVectorOrbitMap.orb π v) m (m * Y) :=
  (SmoothVectorOrbitMap.nh (1 : Aˣ)).mono (by rintro _ ⟨g, rfl⟩; simp only [fd_at h, SmoothVectorOrbitMap.orb_unit, Units.inv_mul_cancel_left])
theorem smooth_lieDeriv {v} (h : SmoothVectorOrbitMap.IsSmoothVector₂ π v) (Y) : SmoothVectorOrbitMap.IsSmoothVector₂ π (dr π Y v) := fun r =>
  (((h (r + 1)).fderiv_right (by simp)).clm_apply (contDiffAt_id.mul contDiffAt_const)).congr_of_eventuallyEq (orb_dr_eventuallyEq_fderiv (ds h) Y)
theorem smooth_wr {v} (h : SmoothVectorOrbitMap.IsSmoothVector₂ π v) (L) : SmoothVectorOrbitMap.IsSmoothVector₂ π (wr π L v) := by
  induction L with
  | nil => exact h
  | cons X L ih => exact smooth_lieDeriv ih X
omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
theorem orbit_smul_add (c : ℂ) (v w) : SmoothVectorOrbitMap.orb π (c • v + w) = fun m => c • SmoothVectorOrbitMap.orb π v m + SmoothVectorOrbitMap.orb π w m := funext fun m => by
  simp only [SmoothVectorOrbitMap.orb]; split_ifs <;> simp
omit [FiniteDimensional ℝ A] in
theorem lin {v w} (c : ℂ) (a : SmoothVectorOrbitMap.IsSmoothVector₂ π v) (b : SmoothVectorOrbitMap.IsSmoothVector₂ π w) : SmoothVectorOrbitMap.IsSmoothVector₂ π (c • v + w) ∧ ∀ X, dr π X (c • v + w) = c • dr π X v + dr π X w :=
  ⟨fun r => by rw [orbit_smul_add]; exact ((a r).const_smul c).add (b r), fun X => deriv_eq_of_mem_graph (add_mem ((SmoothVectorOrbitMap.OrbitDerivativeGraph π).smul_mem c (ds a)) (ds b)) X⟩
omit [FiniteDimensional ℝ A] in
theorem map (T : V →L[ℂ] V) (hT : ∀ y, T * π y = π y * T) {v} (h : SmoothVectorOrbitMap.IsSmoothVector₂ π v) (X) : dr π X (T v) = T (dr π X v) := by
  have : SmoothVectorOrbitMap.orb π (T v) = T.restrictScalars ℝ ∘ SmoothVectorOrbitMap.orb π v := funext fun m => by
    simp only [SmoothVectorOrbitMap.orb, Function.comp]; split_ifs with c
    · exact (DFunLike.congr_fun (hT c.unit) v).symm
    · simp
  rw [dr, this, ((T.restrictScalars ℝ).hasFDerivAt.comp 1 (ds h)).fderiv]; rfl
theorem br {v} (h : SmoothVectorOrbitMap.IsSmoothVector₂ π v) (X Y) : dr π X (dr π Y v) - dr π Y (dr π X v) = dr π (X * Y - Y * X) v := by
  have d : HasFDerivAt (fderiv ℝ (SmoothVectorOrbitMap.orb π v)) (fderiv ℝ (fderiv ℝ (SmoothVectorOrbitMap.orb π v)) 1) 1 :=
    (((h 2).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have e : ∀ X Y, dr π X (dr π Y v) = dr π (X * Y) v + fderiv ℝ (fderiv ℝ (SmoothVectorOrbitMap.orb π v)) 1 X Y := fun X Y => by
    rw [dr, (orb_dr_eventuallyEq_fderiv (ds h) Y).fderiv_eq, (d.clm_apply (u := fun m => m * Y) ((hasFDerivAt_id (1 : A)).mul_const' Y)).fderiv]
    simp [dr]
  rw [e, e, (h 2).isSymmSndFDerivAt (by simp) X Y]
  simp [dr]
omit [FiniteDimensional ℝ A] in
theorem mem (S : Submodule ℂ V) (hS : IsClosed (S : Set V)) (i : ∀ g, ∀ v ∈ S, π g v ∈ S) {v} (hv : v ∈ S) (h : SmoothVectorOrbitMap.IsSmoothVector₂ π v) (X) : dr π X v ∈ S := by
  have o : ∀ m, SmoothVectorOrbitMap.orb π v m ∈ S := fun m => by unfold SmoothVectorOrbitMap.orb; split_ifs; exacts [i _ _ hv, S.zero_mem]
  exact hS.mem_of_tendsto (HasFDerivAt.lim_real (ds h) X) (.of_forall fun t => S.smul_of_tower_mem _ (sub_mem (o _) (o _)))
theorem word_translate_conj {v} (h : SmoothVectorOrbitMap.IsSmoothVector₂ π v) (g : Aˣ) (L) : wr π L (π g v) = π g (wr π (L.map fun X => ↑g⁻¹ * X * g) v) := by
  induction L with
  | nil => rfl
  | cons X L ih => exact (congrArg (dr π X) ih).trans (dr_translate_eq_conj (ds (smooth_wr h _)) g X)
omit [FiniteDimensional ℝ A] in
theorem lieDeriv_eq_sum_basis {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ A) (X v) : dr π X v = ∑ i, b.repr X i • dr π (b i) v := by
  conv_lhs => rw [← b.sum_repr X]
  simp only [dr, map_sum, map_smul]

def SmoothVectorSubmodule₂ (π : Aˣ →* (V →L[ℂ] V)) : Submodule ℂ V where
  carrier := {v | SmoothVectorOrbitMap.IsSmoothVector₂ π v}
  add_mem' a b := by simpa using (lin 1 a b).1
  zero_mem' r := by
    rw [show SmoothVectorOrbitMap.orb π 0 = fun _ => 0 from funext fun m => by simp [SmoothVectorOrbitMap.orb]]; exact contDiffAt_const
  smul_mem' c v a := by simpa [sub_smul] using (lin (c - 1) a a).1
theorem exists_linearMap_wr (L) : ∃ f : SmoothVectorSubmodule₂ π →ₗ[ℂ] SmoothVectorSubmodule₂ π, ∀ v, (f v).1 = wr π L v := by
  induction L with
  | nil => exact ⟨.id, fun _ => rfl⟩
  | cons X L ih =>
    obtain ⟨f, hf⟩ := ih
    let d : SmoothVectorSubmodule₂ π →ₗ[ℂ] SmoothVectorSubmodule₂ π :=
      { toFun := fun v => ⟨dr π X v, smooth_lieDeriv v.2 X⟩
        map_add' := fun v w => Subtype.ext (by simpa using (lin 1 v.2 w.2).2 X)
        map_smul' := fun c v => Subtype.ext (by simpa [sub_smul] using (lin (c - 1) v.2 v.2).2 X) }
    exact ⟨d ∘ₗ f, fun v => congrArg (dr π X) (hf v)⟩
theorem wr_sum_smul {ι : Type} [Fintype ι] (L) (c : ι → ℝ) (v : ι → V) (h : ∀ i, SmoothVectorOrbitMap.IsSmoothVector₂ π (v i)) : wr π L (∑ i, c i • v i) = ∑ i, c i • wr π L (v i) := by
  obtain ⟨f, hf⟩ := exists_linearMap_wr (π := π) L
  have := hf (∑ i, (c i : ℂ) • ⟨v i, h i⟩)
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, hf] at this
  simpa only [Complex.coe_smul] using this.symm
theorem contDiffAt_wr_orb (L : List A) : ∀ {v}, SmoothVectorOrbitMap.IsSmoothVector₂ π v → ∀ (g : Aˣ) (r : ℕ), ContDiffAt ℝ r (fun y => wr π L (SmoothVectorOrbitMap.orb π v y)) g := by
  have := FiniteDimensional.complete ℝ A
  induction L using List.reverseRecOn with
  | nil => exact fun h g r => h.at g r
  | append_singleton L X ih =>
    intro v h g r
    let b := Module.finBasis ℝ A
    refine (ContDiffAt.sum (s := Finset.univ) (f := fun i y => b.repr (Ring.inverse y * X * y) i • wr π L (SmoothVectorOrbitMap.orb π (dr π (b i) v) y)) fun i _ =>
      ContDiffAt.smul (f := fun y => b.repr (Ring.inverse y * X * y) i) ((b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp _
        (((contDiffAt_ringInverse ℝ g).mul contDiffAt_const).mul contDiffAt_id)) (ih (smooth_lieDeriv h _) g r)).congr_of_eventuallyEq ((SmoothVectorOrbitMap.nh g).mono ?_)
    rintro _ ⟨y, rfl⟩
    simp only [SmoothVectorOrbitMap.orb_unit, Ring.inverse_unit]
    rw [← wr_sum_smul L _ _ fun i => (smooth_lieDeriv h _).tr y, wr, List.foldr_append, List.foldr_cons, List.foldr_nil, dr_translate_eq_conj (ds h), lieDeriv_eq_sum_basis b]
    simp only [map_sum, ContinuousLinearMap.map_smul_of_tower, wr]

section int
variable [CompleteSpace V] {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
theorem lieDeriv_integral (md : SmoothVectorOrbitMap.Mod π) {v : Y → V} (s : ∀ y, SmoothVectorOrbitMap.IsSmoothVector₂ π (v y)) (i0 : Integrable v μ) (i1 : ∀ X, Integrable (fun y => dr π X (v y)) μ) :
    ∃ L, (∫ y, v y ∂μ, L) ∈ SmoothVectorOrbitMap.OrbitDerivativeGraph π ∧ ∀ X, dr π X (∫ y, v y ∂μ) = ∫ y, dr π X (v y) ∂μ := by
  let b := Module.finBasis ℝ A
  have i2 : Integrable (fun y => fderiv ℝ (SmoothVectorOrbitMap.orb π (v y)) 1) μ := (integrable_finsetSum Finset.univ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ A V (b.coord i).toContinuousLinearMap).integrable_comp (i1 (b i))).congr (.of_forall fun y => by
      ext X; refine Eq.trans ?_ (lieDeriv_eq_sum_basis b X (v y)).symm; simp)
  have m := SmoothVectorOrbitMap.int_mem (μ := μ) _ md.closed fun y => ds (s y)
  rw [integral_pair i0 i2] at m
  exact ⟨_, m, fun X => (deriv_eq_of_mem_graph m X).trans (ContinuousLinearMap.integral_apply i2 X)⟩
theorem word_integral (md : SmoothVectorOrbitMap.Mod π) {v : Y → V} (s : ∀ y, SmoothVectorOrbitMap.IsSmoothVector₂ π (v y)) (i : ∀ L, Integrable (fun y => wr π L (v y)) μ) (L) :
    wr π L (∫ y, v y ∂μ) = ∫ y, wr π L (v y) ∂μ := by
  induction L with
  | nil => rfl
  | cons X L ih => exact (congrArg (dr π X) ih).trans ((lieDeriv_integral md (fun y => smooth_wr (s y) L) (i L) fun X => i (X :: L)).choose_spec.2 X)
theorem contDiffAt_orbit_integral (md : SmoothVectorOrbitMap.Mod π) (r : ℕ) : ∀ {v : Y → V}, (∀ y, SmoothVectorOrbitMap.IsSmoothVector₂ π (v y)) → (∀ L, Integrable (fun y => wr π L (v y)) μ) →
    ContDiffAt ℝ r (SmoothVectorOrbitMap.orb π (∫ y, v y ∂μ)) 1 := by
  have := FiniteDimensional.complete ℝ A
  induction r with
  | zero =>
    intro v s i
    obtain ⟨L, d, -⟩ := lieDeriv_integral md s (i []) fun X => i [X]
    exact contDiffAt_zero.2 ⟨_, SmoothVectorOrbitMap.nh (1 : Aˣ), fun m c => (SmoothVectorOrbitMap.hasFDerivAt_orb_of_mem_DS d c).continuousAt.continuousWithinAt⟩
  | succ r ih =>
    intro v s i
    obtain ⟨L, d, e⟩ := lieDeriv_integral md s (i []) fun X => i [X]
    let b := Module.finBasis ℝ A
    refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨fderiv ℝ _, ⟨_, SmoothVectorOrbitMap.nh (1 : Aˣ), fun m c => (SmoothVectorOrbitMap.hasFDerivAt_orb_of_mem_DS d c).differentiableAt.hasFDerivAt⟩, ?_⟩
    refine (ContDiffAt.sum (s := Finset.univ) (f := fun i y => ((b.coord i).toContinuousLinearMap.comp
      (ContinuousLinearMap.mul ℝ A (Ring.inverse y))).smulRight (SmoothVectorOrbitMap.orb π (∫ y, dr π (b i) (v y) ∂μ) y)) fun j _ =>
      ContDiffAt.smulRight (contDiffAt_const.clm_comp ((ContinuousLinearMap.mul ℝ A).contDiff.contDiffAt.comp _ (contDiffAt_ringInverse ℝ (1 : Aˣ))))
        (ih (fun y => smooth_lieDeriv (s y) _) fun L => by simpa [wr] using i (L ++ [b j]))).congr_of_eventuallyEq ((SmoothVectorOrbitMap.nh (1 : Aˣ)).mono ?_)
    rintro _ ⟨y, rfl⟩
    ext X
    rw [fd_at d, lieDeriv_eq_sum_basis b]
    simp [SmoothVectorOrbitMap.orb_unit, e]
end int
end Lie
end GeneralLinearForms.Growth
