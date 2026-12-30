import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Dual
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Conjugate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.AlgebraicCharacters
namespace ArtinSoluble.X.D10
open ArtinSoluble.Z

theorem TwEx_holds : ArtinGalois.ZZ.TwEx := fun p _ B _ π _ => by
  have W {α : Form} {χ} (a : α.IsPadicAvatar B.ι χ) (g) := Finset.card_eq_one.1 ((PartialLFunctionIdentity.card_wt α g).trans a.rank)
  refine ⟨fun α χ e a => ?_, exists_dual π, exists_conj π, exists_cc B.ι π, fun χ c ⟨n, h, e⟩ => C.IsAlg.of_finite (B := B) PadicHeckeCharacter.open_grp c h e,
    ((C.isAlg_cyc (B := B)).res le_top (PadicHeckeCharacter.open_grp (K := π.K))).congr fun g _ => ?_, fun n => ?_, fun χ K _ a le => ?_⟩
  · choose k h using W a
    obtain ⟨π', t, -, w⟩ := PadicHeckeCharacter.exists_twist π ⟨α, e, a, h⟩
    exact ⟨π', t, fun g b m => by rw [h, Finset.mem_singleton] at m; rw [m, w]⟩
  · rw [ArtinGalois.Z.eps, Algebra.algebraMap_eq_smul_one]; rfl
  · obtain ⟨η, k, h⟩ := π.exists_isHecke n
    exact (exists_padicAvatar B.ι h.alg).imp fun _ => h.isPadicAvatar_iff.2
  · choose k h using W a
    exact (C.IsAlg.res ⟨π, rfl, a, h⟩ le PadicHeckeCharacter.open_grp).imp fun _ e => ⟨e.1, e.2.1, funext fun g => (e.2.2 g).trans (h g).symm⟩

end ArtinSoluble.X.D10
