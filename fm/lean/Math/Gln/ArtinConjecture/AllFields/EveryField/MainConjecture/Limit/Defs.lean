import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
noncomputable section
namespace ArtinAllFields.EF.MC.DeterminantLimit
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : Fld E} {S T : K.Lev} {S' T' : ℕ → K.Lev} (hK : IsFixedField K.G) (st : Stages S S')

def std : K.G →* K.G := ((ofAbsGaloisRat p).comp ((toAbsoluteGalois p).toMonoidHom.comp K.G.subtype)).codRestrict _ fun g => (FixedSeq.ofAbsGaloisRat_mem hK).2 g.2

theorem coe_std (g : K.G) : (std hK g).1 = ofAbsGaloisRat p (toAbsoluteGalois p g) := rfl

include hK in
theorem ofSeq_mem {s : ℕ → GQ} : ofSeq p s ∈ K.G ↔ ∀ᶠ m in NatHyperfilter, ofAbsGaloisRat p (s m) ∈ K.G := by
  have o := FixedSeq.isOpen_comap hK
  rw [← FixedSeq.ofAbsGaloisRat_mem hK, toAbsGaloisRat_ofSeq]
  exact ⟨fun h => tendsto_ultralimit s (o.mem_nhds h), (Subgroup.isClosed_of_isOpen _ o).mem_of_tendsto (tendsto_ultralimit s)⟩

abbrev fseq : FixedSeq K.K S.set :=
  ⟨S.isLevel.stable, fun _ => K.K, fun m => (S' m).set, fun _ => hK, fun m => (S' m).isLevel.stable, st.bdd, fun _ => ofSeq_mem hK, st.set⟩

def meas {P : Type} [CommRing P] [IsLocalRing P] : (∀ m, Iwasawa P (S' m).LevelClassGroup) →+* Iwasawa (UltraRing P) S.LevelClassGroup := (fseq hK st).measure

end ArtinAllFields.EF.MC.DeterminantLimit
