import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.IntegrabilityFiniteVolume
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Positivity
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.FiniteCovolume
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonProduct
open NumberField MeasureTheory Set
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.X.A12
open Norm

open RamanujanSelberg.AdelicModelIsomorphism (e) in
theorem FinVolB_holds : ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB := fun k _ _ g N => by
  have := (g.Z N).h
  obtain rfl | _ := eq_zero_or_neZero N
  · exact Set.subsingleton_of_subsingleton.isCompact.measure_lt_top
  obtain ⟨f, hf⟩ : ∃ f : RamanujanSelberg.G k N ≃ₜ* RankinSelbergTheory.G k N, ∀ x, f x = e x := ⟨e, fun _ => rfl⟩
  obtain ⟨fd, -⟩ := fd_map f (Γ' := RankinSelbergTheory.ΓR k N N) (fun x => hf x ▸ mem_ΓR.trans (e_mem_rat x)) (g.Z N).fd
  refine ((measure_mono fun x m => ?_).trans (Measure.le_map_apply (map_continuous f).aemeasurable _)).trans_lt (FinVol.measure_slab_lt_top one_lt_two _ fd)
  exact ⟨⟨x, m.1, rfl⟩, by rw [mem_preimage, hf, ← Per.ConjugationFixedPoints.ab_eq]; exact m.2⟩

theorem peterssonNormDefinite_holds : ArtinGalois.AutomorphicHeckeAnalysis.PiB.PeterssonNormDefinite := by
  rintro vol - k _ _ k' L K _ _ hS T gc - g n O - Tw - i τ φ ⟨f, ⟨c, -⟩, m⟩ z
  by_contra ne
  have s : ArtinGalois.Aut.Sph f := by_contra fun h => ne (by simpa [ArtinGalois.Aut.SatakeSpan, h] using m)
  exact ArtinGaloisProofs.CuspFormPositiveMass.petersson_self_ne_zero₂ g (Nat.succ_pos _) ((ArtinSoluble.X.A12.Norm.cuspidal_satake_of_mem_space (Nat.succ_pos _) c s m).1 ne) (vol k g _) z

theorem PhiIntJ_holds : ArtinGalois.AutomorphicHeckeAnalysis.PiB.PhiIntJ := by
  rintro h ⟨-, -, -, -, -, -, -, -, -, -, -, a, b, c, -, -, -, d, -⟩
  exact h a b c d

end ArtinSoluble.X.A12
