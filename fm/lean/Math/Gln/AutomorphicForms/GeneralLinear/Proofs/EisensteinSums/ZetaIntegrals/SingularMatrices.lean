import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.EulerProduct
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.GodementJacquetLevelOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SingularMatrixZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.ArchimedeanModels (tE RDe bT ArchimedeanZetaIntegral₃ ZIi)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem isChar_one : IsChar (1 : (Ad k)ˣ →* ℂ) := ⟨continuous_const, fun z => by simp, fun x => rfl⟩

theorem vec_fp {R : Type} (x : Matrix (Fin n) (Fin n) R) (a c : Fin n) : MatrixZetaIntegrals.vec x (finProdFinEquiv (a, c)) = x a c := by
  have h := finProdFinEquiv.symm_apply_apply (a, c)
  have h1 : (finProdFinEquiv (a, c)).divNat = a := congrArg Prod.fst h
  have h2 : (finProdFinEquiv (a, c)).modNat = c := congrArg Prod.snd h
  unfold MatrixZetaIntegrals.vec; rw [h1, h2]

theorem van {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (Θ : ι → Mx n 𝕜 → ℂ) (i₀ : ι)
    (h : ∀ X, (of X).det = 0 → Θ i₀ X = 0) (x : Matrix (Fin n) (Fin n) (Ad k)) (hx : x.det = 0) :
    bT A Θ (pinf ∘ MatrixZetaIntegrals.vec x) = 0 := by
  unfold bT
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) (h _ ?_)
  let ρ : Ad k →+* 𝕜 := (Pi.evalRingHom (fun _ : ι => 𝕜) i₀).comp (A.E.toRingHom.comp pinf)
  have e : (of fun a c => A.E ((pinf ∘ MatrixZetaIntegrals.vec x) (finProdFinEquiv (a, c))) i₀) = ρ.mapMatrix x := by
    ext a c
    simp [vec_fp, ρ]
  rw [e, ← RingHom.map_det, hx, map_zero]

theorem det_neg_transpose_eq_zero {𝕜 : Type} [Field 𝕜] (X : Mx n 𝕜) (h : (of X).det = 0) : (of fun a c => -X c a).det = 0 := by
  have e : (of fun a c => -X c a) = -(of X)ᵀ := by ext a c; rfl
  rw [e, Matrix.det_neg, Matrix.det_transpose, h, mul_zero]

end GeneralLinearForms.Proofs₂.SingularMatrixZetaIntegral
