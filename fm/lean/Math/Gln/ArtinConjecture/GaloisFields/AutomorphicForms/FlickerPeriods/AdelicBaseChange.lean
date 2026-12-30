import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.IdelicNorm
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.AdeleClosedEmbedding
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.FiniteVolume
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Topology Matrix IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ConjugationFixedRationalPoints
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK ideleToAdele jG eR eC)

section uniq
variable {F : Type} [Field F] [NumberField F]

def infinitePlaceIdempotent : RamanujanSelberg.Ad F := (show InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F from (1, 0))

theorem ad_uniq {X : Type} [CommRing X] [TopologicalSpace X] [IsTopologicalRing X] [T2Space X]
    (f g : RamanujanSelberg.Ad F →+* X) (hf : Continuous f) (hg : Continuous g)
    (h1 : ∀ a : F, f (algebraMap F _ a) = g (algebraMap F _ a)) (h2 : f infinitePlaceIdempotent = g infinitePlaceIdempotent) : f = g := by
  let iI : InfiniteAdeleRing F → RamanujanSelberg.Ad F := fun x => (show InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F from (x, 0))
  let iF : FiniteAdeleRing (𝓞 F) F → RamanujanSelberg.Ad F := fun y => (show InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F from (0, y))
  have ciI : Continuous iI := continuous_id.prodMk continuous_const
  have ciF : Continuous iF := continuous_const.prodMk continuous_id
  have hI : f ∘ iI = g ∘ iI := by
    refine (InfiniteAdeleRing.denseRange_algebraMap F).equalizer (hf.comp ciI) (hg.comp ciI) (funext fun a => ?_)
    have : iI (algebraMap F _ a) = infinitePlaceIdempotent * algebraMap F (RamanujanSelberg.Ad F) a := Prod.ext (one_mul _).symm (zero_mul _).symm
    simp only [Function.comp_apply, this, map_mul, h1, h2]
  have h3 : f (1 - infinitePlaceIdempotent) = g (1 - infinitePlaceIdempotent) := by rw [map_sub, map_sub, map_one, map_one, h2]
  have hF : f ∘ iF = g ∘ iF := by
    refine (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := F)).equalizer (hf.comp ciF) (hg.comp ciF) (funext fun a => ?_)
    have : iF (algebraMap F _ a) = (1 - infinitePlaceIdempotent) * algebraMap F (RamanujanSelberg.Ad F) a :=
      Prod.ext (by show (0 : InfiniteAdeleRing F) = (1 - 1) * _; rw [sub_self, zero_mul])
        (by show _ = (1 - 0) * _; rw [sub_zero, one_mul]; rfl)
    simp only [Function.comp_apply, this, map_mul, h1, h3]
  refine RingHom.ext fun z => ?_
  have hz : z = iI z.1 + iF z.2 := Prod.ext (add_zero _).symm (zero_add _).symm
  rw [hz, map_add, map_add]
  exact congrArg₂ (· + ·) (congrFun hI z.1) (congrFun hF z.2)

abbrev ps : RamanujanSelberg.Ad F →+* AdeleRingProduct F := (RamanujanSelberg.AdelicModelIsomorphism.psi (K := F)).toRingHom

theorem ps_apply (x : RamanujanSelberg.Ad F) :
    ps x = ((fun w => RamanujanSelberg.AdelicModelIsomorphism.re w x, fun w => RamanujanSelberg.AdelicModelIsomorphism.co w x), RamanujanSelberg.AdelicModelIsomorphism.sn x) := rfl

theorem ps_cont : Continuous (ps (F := F)) := by
  have : (ps (F := F) : RamanujanSelberg.Ad F → AdeleRingProduct F) =
      fun x => ((fun w => RamanujanSelberg.AdelicModelIsomorphism.re w x, fun w => RamanujanSelberg.AdelicModelIsomorphism.co w x), RamanujanSelberg.AdelicModelIsomorphism.sn x) := funext ps_apply
  rw [this]
  exact ((continuous_pi fun w => RamanujanSelberg.AdelicModelIsomorphism.re_cont w).prodMk (continuous_pi fun w => RamanujanSelberg.AdelicModelIsomorphism.co_cont w)).prodMk
    RamanujanSelberg.AdelicModelIsomorphism.continuous_finiteAdelePart

theorem ps_alg (a : F) : ps (algebraMap F (RamanujanSelberg.Ad F) a) = φK F a :=
  Prod.ext (Prod.ext (funext fun w => InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe _ _)
    (funext fun w => InfinitePlace.Completion.extensionEmbedding_coe _ _)) rfl

theorem ps_eIn : ps (infinitePlaceIdempotent : RamanujanSelberg.Ad F) = ((1 : ArchimedeanCompletionProduct F), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :=
  Prod.ext (Prod.ext (funext fun w => map_one (InfinitePlace.Completion.ringEquivRealOfIsReal w.2))
    (funext fun w => map_one (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2))) rfl

end uniq

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {n : ℕ}

theorem adMap_eIn : ArtinGaloisProofs.HeckeCharacterRestriction.adMap (infinitePlaceIdempotent : RamanujanSelberg.Ad (maximalRealSubfield k)) = (infinitePlaceIdempotent : RamanujanSelberg.Ad k) :=
  Prod.ext (map_one ArtinGaloisProofs.HeckeCharacterRestriction.infAd) (map_zero ArtinGaloisProofs.HeckeCharacterRestriction.finAd)

theorem A_ps (E : CMBaseChange.Emb (maximalRealSubfield k) k) (a : RamanujanSelberg.Ad (maximalRealSubfield k)) :
    E.A (ps a) = ps (ArtinGaloisProofs.HeckeCharacterRestriction.adMap a) := by
  have h := ad_uniq (E.A.comp ps) (ps.comp ArtinGaloisProofs.HeckeCharacterRestriction.adMap) ((RankinSelbergTheory.AsC.A_cont E).comp ps_cont)
    (ps_cont.comp ArtinGaloisProofs.HeckeCharacterRestriction.adMap_cont) (fun b => ?_) ?_
  · exact RingHom.congr_fun h a
  · simp only [RingHom.comp_apply, ps_alg, ArtinGaloisProofs.HeckeCharacterRestriction.adMap_alg]; exact E.rat b
  · simp only [RingHom.comp_apply, ps_eIn, adMap_eIn, RankinSelbergTheory.AsC.A_ap, map_one, map_zero]

end ArtinGaloisProofs.ConjugationFixedRationalPoints
