import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SmoothVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.SmoothFunctions

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothDerivativeStability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (V U uv vl ex ex_deriv ex_zero U_open mem_U)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

abbrev MM (k : Type) [Field k] [NumberField k] (n : ℕ) := Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)

theorem orb_u (v : AdelicBoundedContinuous k n) (u : GL (Fin n) (RankinSelbergDefinitions.EE k)) : RankinSelbergDefinitions.orb v u.val = RankinSelbergDefinitions.RightTranslationOperator₂ (jE u) v := by
  unfold RankinSelbergDefinitions.orb
  rw [dif_pos u.isUnit, IsUnit.unit_of_val_units]

theorem rightTranslate_mul_comp (y y' : G k n) (v : AdelicBoundedContinuous k n) : RankinSelbergDefinitions.RightTranslationOperator₂ (y * y') v = RankinSelbergDefinitions.RightTranslationOperator₂ y (RankinSelbergDefinitions.RightTranslationOperator₂ y' v) := by
  ext g; simp [RankinSelbergDefinitions.RightTranslationOperator₂, mul_assoc]

theorem rightTranslate_apply₄ (y g : G k n) (v : AdelicBoundedContinuous k n) : RankinSelbergDefinitions.RightTranslationOperator₂ y v g = v (g * y) := rfl

theorem s_cont (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (A.s i) := by
  have h : Continuous (fun x : 𝕜 => (Pi.single i x : ι → 𝕜)) := by
    refine continuous_pi fun l => ?_
    by_cases h : l = i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simp only [Pi.single_eq_of_ne h]; exact continuous_const
  exact A.conti.comp h

def T (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : V 𝕜 n →L[ℝ] MM k n :=
  AddMonoidHom.toRealLinearMap
    { toFun := fun x => (Matrix.of x).map (A.s i)
      map_zero' := Matrix.ext fun a b => by simp [Matrix.map_apply]
      map_add' := fun x y => Matrix.ext fun a b => by simp [Matrix.map_apply] }
    (by
      show Continuous fun x : V 𝕜 n => (Matrix.of x).map (A.s i)
      exact Continuous.matrix_map continuous_id (s_cont A i))

def P (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : V 𝕜 n) : MM k n := 1 + T A i (x - uv 1)

theorem affinePlaceMap_toMatrix (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (h : GL (Fin n) 𝕜) : P A i (vl h) = (A.infinitePlaceEmbedding₃ i h).val := rfl

theorem contDiff_affinePlaceMap (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : ContDiff ℝ ∞ (P A i : V 𝕜 n → MM k n) :=
  contDiff_const.add ((T A i).contDiff.comp (contDiff_id.sub contDiff_const))

theorem P_unit (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : V 𝕜 n) (hx : x ∈ U 𝕜 n) : IsUnit (P A i x) := by
  have : x = vl (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx) := rfl
  rw [this, affinePlaceMap_toMatrix]; exact Units.isUnit _

theorem P_der (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (X : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => P A i (vl (ex X t))) (T A i (uv X)) 0 := by
  have h := (T A i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((ex_deriv X).sub_const (uv (1 : Matrix (Fin n) (Fin n) 𝕜)))
  exact h.const_add 1

theorem uo : IsOpen {y : MM k n | IsUnit y} := Units.isOpen

theorem chain {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) (u : GL (Fin n) (RankinSelbergDefinitions.EE k)) {c : ℝ → MM k n} {Y : MM k n} (hc : HasDerivAt c Y 0) (h0 : c 0 = u.val) :
    HasDerivAt (fun t => RankinSelbergDefinitions.orb v (c t)) (fderiv ℝ (RankinSelbergDefinitions.orb v) u.val Y) 0 := by
  have hd : DifferentiableAt ℝ (RankinSelbergDefinitions.orb v) (c 0) := by
    rw [h0]
    exact (hv.differentiableOn (by simp)).differentiableAt (uo.mem_nhds u.isUnit)
  have := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  rwa [h0] at this

theorem Ri_eq_orb (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (h : GL (Fin n) 𝕜) (v : AdelicBoundedContinuous k n) : RepresentationAtInfinitePlace A i h v = RankinSelbergDefinitions.orb v (P A i (vl h)) := by
  rw [affinePlaceMap_toMatrix, orb_u]; rfl

theorem der (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) (X : Matrix (Fin n) (Fin n) 𝕜) (y : GL (Fin n) (RankinSelbergDefinitions.EE k)) :
    HasDerivAt (fun t : ℝ => RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) (RepresentationAtInfinitePlace A i (ex X t) v)) (fderiv ℝ (RankinSelbergDefinitions.orb v) y.val (y.val * T A i (uv X))) 0 := by
  have hc : HasDerivAt (fun t : ℝ => y.val * P A i (vl (ex X t))) (y.val * T A i (uv X)) 0 := (P_der A i X).const_mul y.val
  have h := chain hv y hc (by simp [ex_zero, affinePlaceMap_toMatrix])
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show _ = RankinSelbergDefinitions.orb v (y.val * P A i (vl (ex X t)))
  rw [affinePlaceMap_toMatrix, ← Units.val_mul, orb_u, map_mul, rightTranslate_mul_comp]; rfl

def RealBasisMatrix₂ (𝕜 : Type) [RCLike 𝕜] {n : ℕ} (p : Fin n × Fin n × Bool) : Matrix (Fin n) (Fin n) 𝕜 := single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)

theorem derivedAction_eq_deriv (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (p : Fin n × Fin n × Bool) (v : AdelicBoundedContinuous k n) : vectorDerivative (RepresentationAtInfinitePlace A i) p v = deriv (fun t : ℝ => RepresentationAtInfinitePlace A i (ex (RealBasisMatrix₂ 𝕜 p) t) v) 0 := rfl

theorem der1 (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) (p : Fin n × Fin n × Bool) :
    HasDerivAt (fun t : ℝ => RepresentationAtInfinitePlace A i (ex (RealBasisMatrix₂ 𝕜 p) t) v) (vectorDerivative (RepresentationAtInfinitePlace A i) p v) 0 := by
  have h := der A i hv (RealBasisMatrix₂ 𝕜 p) 1
  have e : (fun t : ℝ => RankinSelbergDefinitions.RightTranslationOperator₂ (jE (1 : GL (Fin n) (RankinSelbergDefinitions.EE k))) (RepresentationAtInfinitePlace A i (ex (RealBasisMatrix₂ 𝕜 p) t) v)) = fun t : ℝ => RepresentationAtInfinitePlace A i (ex (RealBasisMatrix₂ 𝕜 p) t) v := by
    funext t; ext g; simp [rightTranslate_apply₄]
  rw [e] at h
  rw [derivedAction_eq_deriv, h.deriv]; exact h

theorem clm {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (L : AdelicBoundedContinuous k n →L[ℂ] W) {f : ℝ → AdelicBoundedContinuous k n} {f' : AdelicBoundedContinuous k n} (h : HasDerivAt f f' 0) :
    HasDerivAt (fun t => L (f t)) (L f') 0 :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

theorem orbit_derivedAction_eq_fderiv (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) (p : Fin n × Fin n × Bool) (y : GL (Fin n) (RankinSelbergDefinitions.EE k)) :
    RankinSelbergDefinitions.orb (vectorDerivative (RepresentationAtInfinitePlace A i) p v) y.val = fderiv ℝ (RankinSelbergDefinitions.orb v) y.val (y.val * T A i (uv (RealBasisMatrix₂ 𝕜 p))) := by
  rw [orb_u]
  exact (clm (RankinSelbergDefinitions.RightTranslationOperator₂ (jE y)) (der1 A i hv p)).unique (der A i hv (RealBasisMatrix₂ 𝕜 p) y)

theorem contDiffOn_fderiv_apply_mul {B W : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : B → W}
    (hf : ContDiffOn ℝ ∞ f {y | IsUnit y}) (Z : B) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (y * Z)) {y | IsUnit y} := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) {y : B | IsUnit y} := ContDiffOn.fderiv_of_isOpen hf Units.isOpen le_rfl
  have h2 : ContDiffOn ℝ ∞ (fun y : B => y * Z) {y : B | IsUnit y} := (contDiff_id.mul contDiff_const).contDiffOn
  exact h1.clm_apply h2

theorem smooth_derivedAction (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) (p : Fin n × Fin n × Bool) : IsSmoothVector₃ (vectorDerivative (RepresentationAtInfinitePlace A i) p v) := by
  refine (contDiffOn_fderiv_apply_mul hv (T A i (uv (RealBasisMatrix₂ 𝕜 p)))).congr fun y hy => ?_
  exact orbit_derivedAction_eq_fderiv A i hv p hy.unit

theorem Sm_Rt_jE {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) (y : GL (Fin n) (RankinSelbergDefinitions.EE k)) : IsSmoothVector₃ (RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) v) := by
  have h2 : ContDiffOn ℝ ∞ (fun m : MM k n => m * y.val) {m : MM k n | IsUnit m} := (contDiff_id.mul contDiff_const).contDiffOn
  have h := ContDiffOn.comp hv h2 (fun m hm => IsUnit.mul hm y.isUnit)
  refine h.congr fun m hm => ?_
  obtain ⟨u, rfl⟩ := hm
  show _ = RankinSelbergDefinitions.orb v (u.val * y.val)
  rw [← Units.val_mul, orb_u, orb_u, map_mul, rightTranslate_mul_comp]

end GeneralLinearForms.Proofs₂.SmoothDerivativeStability
