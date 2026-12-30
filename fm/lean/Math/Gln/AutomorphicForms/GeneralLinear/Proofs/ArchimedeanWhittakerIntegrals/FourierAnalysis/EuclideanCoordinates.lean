import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.PairingInversion

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixFourierTransform₃
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

def RealEuclideanCoordinates (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] : Type := EuclideanSpace 𝕜 ι

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

instance : NormedAddCommGroup (RealEuclideanCoordinates 𝕜 ι) := inferInstanceAs (NormedAddCommGroup (EuclideanSpace 𝕜 ι))
instance : InnerProductSpace ℝ (RealEuclideanCoordinates 𝕜 ι) := InnerProductSpace.rclikeToReal 𝕜 (EuclideanSpace 𝕜 ι)
instance : MeasurableSpace (RealEuclideanCoordinates 𝕜 ι) := borel _
instance : BorelSpace (RealEuclideanCoordinates 𝕜 ι) := ⟨rfl⟩

def co (u : RealEuclideanCoordinates 𝕜 ι) (i : ι) : 𝕜 := WithLp.ofLp (show EuclideanSpace 𝕜 ι from u) i
def mk (f : ι → 𝕜) : RealEuclideanCoordinates 𝕜 ι := (WithLp.toLp 2 f : EuclideanSpace 𝕜 ι)

@[simp] lemma co_mk (f : ι → 𝕜) (i : ι) : co (mk f) i = f i := rfl
@[simp] lemma mk_co (u : RealEuclideanCoordinates 𝕜 ι) : mk (co u) = u := rfl
lemma co_add (u v : RealEuclideanCoordinates 𝕜 ι) (i : ι) : co (u + v) i = co u i + co v i := rfl
lemma co_smul (r : ℝ) (u : RealEuclideanCoordinates 𝕜 ι) (i : ι) : co (r • u) i = (r : 𝕜) * co u i := rfl
lemma ext_co {u v : RealEuclideanCoordinates 𝕜 ι} (h : ∀ i, co u i = co v i) : u = v := by
  rw [← mk_co u, ← mk_co v]; congr 1; exact funext h
lemma nsq (u : RealEuclideanCoordinates 𝕜 ι) : ‖u‖ ^ 2 = ∑ i, ‖co u i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (show EuclideanSpace 𝕜 ι from u)
lemma inn (u v : RealEuclideanCoordinates 𝕜 ι) : ⟪u, v⟫ = RCLike.re (∑ i, co v i * conj (co u i)) := by
  have h : ⟪u, v⟫ = RCLike.re (inner 𝕜 (show EuclideanSpace 𝕜 ι from u) (show EuclideanSpace 𝕜 ι from v)) := rfl
  rw [h, PiLp.inner_apply]
  rfl

end GeneralLinearForms.Proofs₂.MatrixFourierTransform₃
