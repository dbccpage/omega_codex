import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.Chart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.EulerPolynomialsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.FamilyStatements
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam hiding NatHyperfilter₂
open ArtinGaloisProofs.F9_germ Iwasawa Filter Polynomial
open DworkFamily.St (Ql)
open Main.LayerFamilies (pl place_surjective₃ natCast_mem_place_iff)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝔊 : Loci D c} {𝓕 : FamilyThroughAnchor 𝔊 φ0} {R : Type} [CommRing R] {g : 𝓕.TT →+* R}

theorem same {k k' : DworkFamily.St.Fld} [NumberField k] [NumberField k'] {n} {φ : RamanujanSelberg.G k n → ℂ} {ψ : RamanujanSelberg.G k' n → ℂ} (e : k' = k) (h : IsCuspidalBaseChange₃ φ ψ) :
    (∀ v a, SatAt (pl k' v) ψ a → SatAt (pl k v) φ a) ∧ ∀ᶠ v in Z.almostAll, ∃ a, RamanujanSelberg.Sat (pl k v) φ a ∧ RamanujanSelberg.Sat (pl k' v) ψ a := by
  subst e
  have s : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w ψ a := h.2.2.2.2.mono fun w h a => by simpa using h w 1 a (ovDeg_self.2 ⟨rfl, rfl⟩)
  have le : ArtinGalois.Aut.SatakeSpan ψ ≤ ArtinGalois.Aut.SatakeSpan φ := Submodule.span_mono fun _ m => ⟨h.2.2.1, m.2.1, (m.2.2.and s).mono fun _ s a t => s.1 a (s.2 a t)⟩
  exact ⟨fun _ _ => .imp fun _ s => ⟨le s.1, s.2⟩, ((Main.LayerFamilies.tendsto_place_cofinite _).eventually (s.and h.2.2.1)).mono fun _ ⟨s, a, h⟩ => ⟨a, h, s a h⟩⟩

namespace Chart
end Chart
end ArtinSoluble.L.Multivectors.Germ
