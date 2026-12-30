import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CompletionMaps
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField IsDedekindDomain Filter

namespace ArtinGaloisProofs.HeckeCharacterRestriction
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def infAd : InfiniteAdeleRing F →+* InfiniteAdeleRing K :=
  RingHom.pi fun u : InfinitePlace K => (infMap (F := F) u).comp
    (Pi.evalRingHom (fun v : InfinitePlace F => v.Completion) (u.comap (algebraMap F K)))

theorem infAd_cont : Continuous (infAd (F := F) (K := K)) :=
  continuous_pi fun u => (infMap_cont u).comp (continuous_apply _)

def adMap : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K :=
  (infAd.comp (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))).prod
    (finAd.comp (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))

theorem adMap_cont : Continuous (adMap (F := F) (K := K)) :=
  (infAd_cont.comp continuous_fst).prodMk (finAd_cont.comp continuous_snd)

theorem adMap_alg (y : F) : adMap (algebraMap F (RamanujanSelberg.Ad F) y) = algebraMap K (RamanujanSelberg.Ad K) (algebraMap F K y) := by
  refine Prod.ext ?_ ?_
  · funext u; exact infMap_alg u y
  · exact Subtype.ext (funext fun u => finMap_alg u y)

end ArtinGaloisProofs.HeckeCharacterRestriction

open ArtinGaloisProofs.HeckeCharacterRestriction in
theorem ArtinGalois.InducedDeterminant.heckeCharacterRestriction₂_holds : ArtinGalois.InducedDeterminant.HeckeCharacterRestriction₂ := by
  unfold ArtinGalois.InducedDeterminant.HeckeCharacterRestriction₂
  intro F K _ _ _ _ _ χ' hχ
  refine ⟨adMap, adMap_cont, adMap_alg, ?_, ?_, ?_⟩
  · intro a u e he
    exact fin_unique u e.f e.cont he _
  · intro a u f hf h
    exact inf_unique u f hf h _
  · refine ⟨hχ.1.comp (Continuous.units_map _ adMap_cont), fun y => ?_⟩
    have e1 : Units.map adMap.toMonoidHom (Units.map (algebraMap F (RamanujanSelberg.Ad F)).toMonoidHom y) =
        Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom (Units.map (algebraMap F K).toMonoidHom y) :=
      Units.ext (adMap_alg (y : F))
    simp only [MonoidHom.comp_apply]
    rw [e1]
    exact hχ.2 _
