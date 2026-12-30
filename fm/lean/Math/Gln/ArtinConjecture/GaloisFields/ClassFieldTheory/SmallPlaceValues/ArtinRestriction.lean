import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.SmallPlaceValues.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.TrivialBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeValueAtP
open LocalCorrespondence (lf)

theorem resArt : ArtinGalois.Fam.HeckeValueAtP.RestrictionArtinValue := by
  unfold ArtinGalois.Fam.HeckeValueAtP.RestrictionArtinValue
  intro hLLC x y e hd a ε r hL V U hR q z xx yy hxx hyy hz g hg
  have hq : y.q = x.q := (ArtinGaloisProofs.a5_l5s.q_eq e hd).symm
  obtain ⟨g', hg'⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.im_surj e hd hq g
  have hN := ((hLLC.2.2.2.2.2.2 a ε r hL).2 x y e).1 g' g hg'
  obtain ⟨z0, hz0, hn0⟩ := ArtinGaloisProofs.e_s3.deg_one e hd ((a y g' : y.Kˣ) : y.K)
  have h1 : ((a y g' : y.Kˣ) : y.K) = (yy : y.K) := by
    rw [← hz0, ← hn0, ← hN, hg, hxx, hyy, map_natCast]
  have h2 : a y g' = yy := Units.ext h1
  have hU := hz g' h2
  obtain ⟨X, -, hX⟩ := hR
  have hm := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (hX g' g hg')
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hm
  have hX0 : X.val 0 0 ≠ 0 := by
    intro h0
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) X.mul_inv
    simp [Matrix.mul_apply, h0] at this
  rw [hU] at hm
  exact mul_left_cancel₀ hX0 (by linear_combination -hm)
end ArtinGaloisProofs.HeckeValueAtP
