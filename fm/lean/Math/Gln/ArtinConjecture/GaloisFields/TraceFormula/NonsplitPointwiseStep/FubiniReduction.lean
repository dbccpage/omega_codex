import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitPointwiseStep.FourierInversion
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.JointIntegrability
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PointwiseOrbitStep
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem fourier_isLocallyConstant_and_hasCompactSupport {x : LocalCorrespondence.LF} {r : ℕ} (D : LocalCorrespondence.Ms x) {φ : (Fin r → x.K) → ℂ} (h1 : IsLocallyConstant φ)
    (h2 : HasCompactSupport φ) : IsLocallyConstant (LocalCorrespondence.hat D φ) ∧ HasCompactSupport (LocalCorrespondence.hat D φ) := by
  obtain ⟨c, hc⟩ := SymplecticTransfer.exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  have h : LocalHarmonicAnalysis.WeilRepresentationPresentation.Cond (F := x.F) (v := x.v) D.ψ c := hc
  rw [(LocalCorrespondence.jacquet_piatetskiShapiro_first_statement x D).2 r φ]
  have e1 : AutomorphicRepresentationsGL.hat D.ψ φ = (((AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ^ r : ℝ) : ℂ) • h.W ⟨φ, h1, h2⟩).1 := rfl
  rw [e1]
  exact (((AutomorphicRepresentationsGL.selfDualVolume₂ (K := x.F) (v := x.v) D.ψ ^ r : ℝ) : ℂ) • h.W ⟨φ, h1, h2⟩).2

section
variable {G : Glob F k} (Q : QL G)

def Iin (n r j : ℕ) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (M : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  ∫ p : (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))),
    Ψ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2 * M)) *
      conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2))
    ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
      ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx))))

theorem orbitalIntegral_eq_integral_unipotent (n r j : ℕ) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) :
    Q.IteratedOrbitalIntegralOnSection n r j Ψ a = ∫ U : Tri (j + r - n + 1) → Q.y.K,
      Iin Q n r j Ψ (Q.ul n (Q.upperLeftEmbed (j + r - n + 1) r (Q.unipotentQuotientRepresentative U) * a)) * conj (Q.inertBaseUnipotentCharacter U) ∂Measure.pi fun _ => Q.Dy.dx :=
  rfl

def avR (n r j : ℕ) (η : (Fin r → Q.x.K) → ℂ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) :
    Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  fun s => ∫ x, η x * Φ (Q.act s (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx

def avC (n r j : ℕ) (η : (Fin r → Q.x.K) → ℂ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) :
    Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  fun s => ∫ z, (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
    Φ (Q.act s (Q.nCol n r j z)) ∂Measure.pi fun _ => Q.Dx.dx

theorem test_columnAverage₂ {n r j : ℕ} (hrj : r ≤ j) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) {η : (Fin r → Q.x.K) → ℂ} (h1 : IsLocallyConstant η) (h2 : HasCompactSupport η) :
    Q.Test ω (avC Q n r j η Φ) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  set η' : (Fin r → Q.x.K) → ℂ := fun z => ∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx
  have e : η' = fun z => LocalCorrespondence.hat Q.Dx η (-z) := by
    funext z; simp only [η', LocalCorrespondence.hat, dotProduct_neg]; rfl
  have hcs : HasCompactSupport η' := by
    rw [e]; exact (fourier_isLocallyConstant_and_hasCompactSupport Q.Dx h1 h2).2.comp_homeomorph (Homeomorph.neg _)
  have hN : ∀ z, Q.nCol n r j z = Q.nUp n r j z := fun z => rfl
  have hT := ArtinGaloisProofs.TestFunctionAverage.test_weightedAverage_inert Q hrj hΦ hcs.isCompact (isClosed_tsupport η').measurableSet η'
    (Measure.pi fun _ => Q.Dx.dx)
  have hf : avC Q n r j η Φ = fun s => ∫ z in tsupport η', η' z * Φ (Q.act s (Q.nUp n r j z))
      ∂Measure.pi fun _ => Q.Dx.dx := by
    funext s
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]]
    rfl
  rw [hf]; exact hT

end

end ArtinGaloisProofs.PointwiseOrbitStep
