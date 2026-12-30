import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.DominatedSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.Statement
set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.SliceDerivativeRegularity

theorem ArtinGaloisProofs.SliceDerivativeRegularity.xSlPDer_holds : ArtinGaloisProofs.SliceDerivativeRegularity.XSlPDer := by
  unfold ArtinGaloisProofs.SliceDerivativeRegularity.XSlPDer
  intro k _ _ _ r Z j h hR
  have hdA : ∀ d : List (LieAlgebraBasisIndex k r), d.length < j → ∀ (a : LieAlgebraBasisIndex k r) (x : RamanujanSelberg.G k r),
      HasDerivAt (fun s => der d h (x * ec a s)) (der (a :: d) h x) 0 := fun d hlt a x =>
    ((hR d hlt.le).2.1 hlt a x).hasDerivAt
  have key : ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → der d (Z.P h) = Z.P (der d h) := by
    intro d
    induction d with
    | nil => intro _; rfl
    | cons a d ih =>
      intro hl
      have hlt : d.length < j := by simp only [List.length_cons] at hl; omega
      funext g
      rw [der_cons, ih hlt.le]
      exact (P_hasDeriv Z a _ _ (hR d hlt.le).1 (hR (a :: d) hl).1 (hR d hlt.le).2.2 (hR (a :: d) hl).2.2
        (hdA d hlt a) g).deriv
  intro d hd
  refine ⟨key d hd, ?_, ?_⟩
  · rw [key d hd]; exact P_cont Z _ (hR d hd).1 (hR d hd).2.2
  · intro hlt a x
    rw [key d hd]
    have hl : (a :: d).length ≤ j := by simp only [List.length_cons]; omega
    exact (P_hasDeriv Z a _ _ (hR d hd).1 (hR (a :: d) hl).1 (hR d hd).2.2 (hR (a :: d) hl).2.2
      (hdA d hlt a) x).differentiableAt
