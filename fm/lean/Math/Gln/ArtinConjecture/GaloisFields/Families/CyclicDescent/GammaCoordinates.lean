import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.GeneratorAction
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.CoefficientChange
import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.ExtensionToCompletion
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Functoriality
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.FiniteMain
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l5
open ArtinGalois.ReciprocityTheoremAssembly

set_option maxHeartbeats 800000 in
theorem n_GamCoord_holds : ArtinGaloisProofs.rk_l5.N_GamCoord := by
  unfold ArtinGaloisProofs.rk_l5.N_GamCoord ArtinGaloisProofs.rk_l5.GamCoord
  intro _ hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl i' i h n C τ hP k Y g hYL hYγ hYs hg
  let t0 : (hW.𝓕 i' k).TT →+* (hW.𝓕 i k).TT :=
    (((hW.l₀ i k).eT.toRingHom.comp (𝓦.bc h k).b).comp (hW.l₀ i' k).eT.symm.toRingHom)
  have hBC : ArtinGalois.Fam.IsFamilyBaseChangeMap (hW.𝓕 i' k) (hW.𝓕 i k) Y.L t0 := by rw [hYL]; exact hW.bc h k
  have h0 := hF.fixedComponentBasic B (hW.D i) (hW.D i') (hW.c k) (hW.A i) (hW.A i') (B.p ^ n) Y (hW.𝔊 i k) (hW.φ i)
    (hW.𝓕 i k) (hW.a i k) (hW.𝔊 i' k) (hW.φ i') (hW.𝓕 i' k) t0 (hW.seed i (hW.c k) (hW.big k))
    (hW.seed i' (hW.c k) (hW.big k)) ⟨_, (hW.gr i').2.2⟩ hBC
  obtain ⟨hNZ, m, e', E, he'γ, heE⟩ := (h0.2.2 hYs).1
  have := ArtinGaloisProofs.FrameExistenceUniqueness.O_complete ArtinGalois.ReciprocityTheoremAssembly.hatBasic_holds ArtinGalois.ReciprocityTheoremAssembly.hatFinite_holds B.p ↥(𝓦.cf k).O
  let ι : (hW.c k).O ≃+* ↥(𝓦.cf k).O := RingEquiv.subringCongr (hW.hk k).symm
  obtain ⟨eg, hd, hγ⟩ := ArtinGaloisProofs.rk5_c.assemble ι (hW.e i' k) (hW.e i k)
    (fun o => (hW.he i' k).1 (ι o) o rfl) (fun o => (hW.he i k).1 (ι o) o rfl) e' E (𝓦.sm h k)
    (Y.L.sm (hW.c k)) (fun a => by rw [hYL]; exact hW.sm h k a) (Y.sS (hW.c k)) he'γ heE
  refine ⟨eg, hd, fun a => ?_⟩
  rw [hγ a]
  show (hW.l₀ i' k).eT.symm (g ((hW.l₀ i' k).eT (algebraMap _ _ a))) =
    algebraMap _ _ ((hW.e i' k).symm (Y.sS (hW.c k) (hW.e i' k a)))
  rw [(hW.l₀ i' k).alg, hg.1, RingEquiv.symm_apply_eq, (hW.l₀ i' k).alg, RingEquiv.apply_symm_apply]

end ArtinGaloisProofs.rk_l5
