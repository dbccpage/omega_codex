import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.EmbeddingPlaces
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.RestrictAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.DualBasisDescent
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.TorsionLemmas
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.Nonvanishing
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.PointDifferences

noncomputable section
open Classical Polynomial

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem hasCoordsIn_fixed_of_im {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L] (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    (s : ConstantPreservingAut₃ K L) (s0 : ConstantPreservingAut₃ κ F) (hs0 : ∀ z, s.σ (algebraMap F L z) = algebraMap F L (s0.σ z)) {a : κ}
    (v0 : PtL a F) (hv : HasCoordsIn₂ {z | s.σ z = z}
      (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v0 : PtL (algebraMap κ K a) L)) :
    HasCoordsIn₂ {z | s0.σ z = z} v0 := by
  intro x y hco
  obtain ⟨h, e⟩ := hco
  obtain ⟨h', e'⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hc a) h
  have hco' : HasAffineCoordinates₂ (im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v0 :
      PtL (algebraMap κ K a) L) (algebraMap F L x) (algebraMap F L y) := ⟨h', by rw [e, e']⟩
  obtain ⟨hx, hy⟩ := hv _ _ hco'
  have hx' : s.σ (algebraMap F L x) = algebraMap F L x := hx
  have hy' : s.σ (algebraMap F L y) = algebraMap F L y := hy
  rw [hs0] at hx' hy'
  exact ⟨(algebraMap F L).injective hx', (algebraMap F L).injective hy'⟩

theorem aeval_push_comm_push {κ F : Type} [Field κ] [Field F] [Algebra κ F] (s0 : ConstantPreservingAut₃ κ F) (c : Polynomial ℤ)
    (y : Pic κ F) : aeval ((Pic.push s0).toIntLinearMap : Module.End ℤ (Pic κ F)) c (Pic.push s0 y) =
      Pic.push s0 (aeval ((Pic.push s0).toIntLinearMap : Module.End ℤ (Pic κ F)) c y) := by
  rw [aeval_push_eq_sum_iterate, aeval_push_eq_sum_iterate, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

end PadicSections.G.LocalCurveModels
