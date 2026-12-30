import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.DerivativesOfTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.SmoothFunctions

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OrbitDifferentiability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (V U uv vl ex ex_deriv ex_zero U_open mem_U curve1)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

abbrev MM (k : Type) [Field k] [NumberField k] (n : ℕ) := Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)
abbrev ArchimedeanMatrixSpace₂ (k : Type) [Field k] [NumberField k] (n : ℕ) := Fin n → Fin n → RankinSelbergDefinitions.EE k
abbrev ue (X : MM k n) : ArchimedeanMatrixSpace₂ k n := fun a b => X a b

theorem orb_u (v : AdelicBoundedContinuous k n) (u : GL (Fin n) (RankinSelbergDefinitions.EE k)) : RankinSelbergDefinitions.orb v u.val = RankinSelbergDefinitions.RightTranslationOperator₂ (jE u) v := by
  unfold RankinSelbergDefinitions.orb
  rw [dif_pos u.isUnit, IsUnit.unit_of_val_units]

theorem rightTranslate_mul_eq_comp (y y' : G k n) (v : AdelicBoundedContinuous k n) : RankinSelbergDefinitions.RightTranslationOperator₂ (y * y') v = RankinSelbergDefinitions.RightTranslationOperator₂ y (RankinSelbergDefinitions.RightTranslationOperator₂ y' v) := by
  ext g; simp [RankinSelbergDefinitions.RightTranslationOperator₂, mul_assoc]

theorem rightTranslate_one₁₈ (v : AdelicBoundedContinuous k n) : RankinSelbergDefinitions.RightTranslationOperator₂ (1 : G k n) v = v := by
  ext g; simp [RankinSelbergDefinitions.RightTranslationOperator₂]

def ob (v : AdelicBoundedContinuous k n) (x : ArchimedeanMatrixSpace₂ k n) : AdelicBoundedContinuous k n := RankinSelbergDefinitions.orb v (Matrix.of x)
def InvertibleArchimedeanMatrices (k : Type) [Field k] [NumberField k] (n : ℕ) : Set (ArchimedeanMatrixSpace₂ k n) := {x | IsUnit (Matrix.of x)}

theorem ob_ue_eq_Rt_jE (v : AdelicBoundedContinuous k n) (u : GL (Fin n) (RankinSelbergDefinitions.EE k)) : ob v (ue u.val) = RankinSelbergDefinitions.RightTranslationOperator₂ (jE u) v := orb_u v u

def ofL : ArchimedeanMatrixSpace₂ k n →L[ℝ] MM k n :=
  AddMonoidHom.toRealLinearMap
    { toFun := fun x => Matrix.of x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (by
      show Continuous fun x : ArchimedeanMatrixSpace₂ k n => Matrix.of x
      exact continuous_id)

theorem isOpen_invertibleArchimedeanMatrices : IsOpen (InvertibleArchimedeanMatrices k n) := (Units.isOpen (R := MM k n)).preimage (ofL (k := k) (n := n)).continuous

theorem contDiffOn_ob_of_Sm {v : AdelicBoundedContinuous k n} (hv : IsSmoothVector₃ v) : ContDiffOn ℝ ∞ (ob v) (InvertibleArchimedeanMatrices k n) :=
  ContDiffOn.comp hv (ofL (k := k) (n := n)).contDiff.contDiffOn (fun _ hx => hx)

def mulLeftRightCLM (A B : MM k n) : ArchimedeanMatrixSpace₂ k n →L[ℝ] ArchimedeanMatrixSpace₂ k n := LinearMap.toContinuousLinearMap
  { toFun := fun x => ue (A * Matrix.of x * B)
    map_add' := fun x y => by
      show A * (Matrix.of x + Matrix.of y) * B = A * Matrix.of x * B + A * Matrix.of y * B
      rw [mul_add, add_mul]
    map_smul' := fun c x => by
      show A * (c • Matrix.of x) * B = c • (A * Matrix.of x * B)
      rw [Matrix.mul_smul, Matrix.smul_mul] }

theorem mulLeftRightCLM_apply (A B : MM k n) (x : ArchimedeanMatrixSpace₂ k n) : mulLeftRightCLM A B x = ue (A * Matrix.of x * B) := rfl

theorem s_cont (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : Continuous (A.s i) := by
  have h : Continuous (fun x : 𝕜 => (Pi.single i x : ι → 𝕜)) := by
    refine continuous_pi fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · simpa using continuous_id'
    · simpa [Pi.single_eq_of_ne h] using continuous_const
  exact A.conti.comp h

def T (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : V 𝕜 n →L[ℝ] ArchimedeanMatrixSpace₂ k n :=
  AddMonoidHom.toRealLinearMap
    { toFun := fun x a b => A.s i (x a b)
      map_zero' := by funext a b; simp
      map_add' := fun x y => by funext a b; simp }
    (by
      show Continuous fun (x : V 𝕜 n) a b => A.s i (x a b)
      exact continuous_pi fun a => continuous_pi fun b => (s_cont A i).comp ((continuous_apply b).comp (continuous_apply a)))

def P (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (x : V 𝕜 n) : ArchimedeanMatrixSpace₂ k n := ue 1 + T A i (x - uv 1)

theorem affinePlaceMap_apply_toMatrix (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (h : GL (Fin n) 𝕜) : P A i (vl h) = ue (A.infinitePlaceEmbedding₃ i h).val := rfl

theorem contDiff_affinePlaceMap_arch (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : ContDiff ℝ ∞ (P A i : V 𝕜 n → ArchimedeanMatrixSpace₂ k n) :=
  contDiff_const.add ((T A i).contDiff.comp (contDiff_id.sub contDiff_const))

theorem P_der (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (X : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => P A i (vl (ex X t))) (T A i (uv X)) 0 := by
  have h := (T A i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((ex_deriv X).sub_const (uv (1 : Matrix (Fin n) (Fin n) 𝕜)))
  exact h.const_add (ue 1)

theorem Ri_eq_ob (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (h : GL (Fin n) 𝕜) (v : AdelicBoundedContinuous k n) : RepresentationAtInfinitePlace A i h v = ob v (P A i (vl h)) := by
  rw [affinePlaceMap_apply_toMatrix, ob_ue_eq_Rt_jE]; rfl

def LieAlgebraBasisMatrix (𝕜 : Type) [RCLike 𝕜] {n : ℕ} (p : Fin n × Fin n × Bool) : Matrix (Fin n) (Fin n) 𝕜 := single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)

theorem derivedAction_eq_deriv_basis (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (p : Fin n × Fin n × Bool) (v : AdelicBoundedContinuous k n) : vectorDerivative (RepresentationAtInfinitePlace A i) p v = deriv (fun t : ℝ => RepresentationAtInfinitePlace A i (ex (LieAlgebraBasisMatrix 𝕜 p) t) v) 0 := rfl

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def JointOrbitMap (Uf : Q → AdelicBoundedContinuous k n) (z : ArchimedeanMatrixSpace₂ k n × Q) : AdelicBoundedContinuous k n := ob (Uf z.2) z.1

def InvertibleMatricesProd (k : Type) [Field k] [NumberField k] (n : ℕ) (O : Set Q) : Set (ArchimedeanMatrixSpace₂ k n × Q) := InvertibleArchimedeanMatrices k n ×ˢ O

def Good (Uf : Q → AdelicBoundedContinuous k n) (O : Set Q) : Prop := ContDiffOn ℝ ∞ (JointOrbitMap Uf) (InvertibleMatricesProd k n O)

theorem isOpen_jointDomain {O : Set Q} (hO : IsOpen O) : IsOpen (InvertibleMatricesProd k n O) := isOpen_invertibleArchimedeanMatrices.prod hO

theorem Good.at {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) {z : ArchimedeanMatrixSpace₂ k n × Q} (hz : z ∈ InvertibleMatricesProd k n O) : ContDiffAt ℝ ∞ (JointOrbitMap Uf) z :=
  H.contDiffAt ((isOpen_jointDomain hO).mem_nhds hz)

theorem Good.hd {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) {z : ArchimedeanMatrixSpace₂ k n × Q} (hz : z ∈ InvertibleMatricesProd k n O) :
    HasFDerivAt (JointOrbitMap Uf) (fderiv ℝ (JointOrbitMap Uf) z) z :=
  ((H.at hO hz).differentiableAt (by simp)).hasFDerivAt

theorem u_mem {O : Set Q} {x : Q} (hx : x ∈ O) (u : GL (Fin n) (RankinSelbergDefinitions.EE k)) : (ue u.val, x) ∈ InvertibleMatricesProd k n O := ⟨u.isUnit, hx⟩

theorem one_mem {O : Set Q} {x : Q} (hx : x ∈ O) : (ue (1 : MM k n), x) ∈ InvertibleMatricesProd k n O := u_mem hx 1

theorem jointOrbitMap_one (Uf : Q → AdelicBoundedContinuous k n) (x : Q) : JointOrbitMap Uf (ue 1, x) = Uf x := by
  have := ob_ue_eq_Rt_jE (Uf x) (1 : GL (Fin n) (RankinSelbergDefinitions.EE k))
  rw [map_one, rightTranslate_one₁₈] at this
  exact this

theorem inv {Uf : Q → AdelicBoundedContinuous k n} {O : Set Q} (H : Good Uf O) (hO : IsOpen O) (y : GL (Fin n) (RankinSelbergDefinitions.EE k)) {x : Q} (hx : x ∈ O) (Z : ArchimedeanMatrixSpace₂ k n) (e : Q) :
    RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) (fderiv ℝ (JointOrbitMap Uf) (ue 1, x) (Z, e)) = fderiv ℝ (JointOrbitMap Uf) (ue y.val, x) (mulLeftRightCLM y.val 1 Z, e) := by
  let Lm : ArchimedeanMatrixSpace₂ k n × Q →L[ℝ] ArchimedeanMatrixSpace₂ k n × Q := (mulLeftRightCLM y.val 1).prodMap (ContinuousLinearMap.id ℝ Q)
  have hL : Lm (ue 1, x) = (ue y.val, x) := Prod.ext (by show ue (y.val * 1 * 1) = _; simp) rfl
  have h1 : HasFDerivAt (fun z => JointOrbitMap Uf (Lm z)) ((fderiv ℝ (JointOrbitMap Uf) (ue y.val, x)).comp Lm) (ue 1, x) := by
    have h := H.hd hO (u_mem hx y)
    rw [← hL] at h
    have := h.comp (ue 1, x) Lm.hasFDerivAt
    rw [hL] at this
    exact this
  have h2 : HasFDerivAt (fun z => RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) (JointOrbitMap Uf z)) (((RankinSelbergDefinitions.RightTranslationOperator₂ (jE y)).restrictScalars ℝ).comp (fderiv ℝ (JointOrbitMap Uf) (ue 1, x))) (ue 1, x) :=
    ((RankinSelbergDefinitions.RightTranslationOperator₂ (jE y)).restrictScalars ℝ).hasFDerivAt.comp (ue 1, x) (H.hd hO (one_mem hx))
  have he : (fun z => JointOrbitMap Uf (Lm z)) =ᶠ[𝓝 (ue (1 : MM k n), x)] fun z => RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) (JointOrbitMap Uf z) := by
    filter_upwards [(isOpen_jointDomain hO).mem_nhds (one_mem (k := k) (n := n) hx)] with z hz
    obtain ⟨u, hu⟩ := hz.1
    show RankinSelbergDefinitions.orb (Uf z.2) (y.val * Matrix.of z.1 * 1) = RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) (RankinSelbergDefinitions.orb (Uf z.2) (Matrix.of z.1))
    rw [← hu, mul_one, ← Units.val_mul, orb_u, orb_u, map_mul, rightTranslate_mul_eq_comp]
  have := (h1.congr_of_eventuallyEq he.symm).unique h2
  have h3 := congrArg (fun L => L (Z, e)) this
  exact h3.symm

end GeneralLinearForms.Proofs₂.OrbitDifferentiability
