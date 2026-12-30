import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisHeckeAction
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CompletionMaps
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical

namespace ArtinGaloisProofs.AdelicGaloisAction

section inf
variable {K : Type} [Field K] [NumberField K]

def infiniteAdeleMap (f : K →+* K) : InfiniteAdeleRing K →+* InfiniteAdeleRing K :=
  RingHom.pi fun u : InfinitePlace K => (@ArtinGaloisProofs.HeckeCharacterRestriction.infMap K K _ _ f.toAlgebra u).comp
    (Pi.evalRingHom (fun v : InfinitePlace K => v.Completion) (u.comap f))

theorem continuous_infiniteAdeleMap (f : K →+* K) : Continuous (infiniteAdeleMap f) :=
  letI := f.toAlgebra
  continuous_pi fun u : InfinitePlace K => (ArtinGaloisProofs.HeckeCharacterRestriction.infMap_cont (F := K) u).comp (continuous_apply (u.comap f))

theorem infiniteAdeleMap_algebraMap (f : K →+* K) (y : K) :
    infiniteAdeleMap f (algebraMap K _ y) = algebraMap K _ (f y) := by
  funext u
  let _ := f.toAlgebra
  exact ArtinGaloisProofs.HeckeCharacterRestriction.infMap_alg (F := K) u y

theorem infiniteAdeleMap_rightInverse (f g : K →+* K) (h : ∀ y, f (g y) = y) (x : InfiniteAdeleRing K) :
    infiniteAdeleMap f (infiniteAdeleMap g x) = x := by
  have : T2Space (InfiniteAdeleRing K) := Pi.t2Space
  exact congrFun ((InfiniteAdeleRing.denseRange_algebraMap K).equalizer ((continuous_infiniteAdeleMap f).comp (continuous_infiniteAdeleMap g))
    continuous_id (funext fun y => by simp [infiniteAdeleMap_algebraMap, h])) x

def infE (e : K ≃+* K) : InfiniteAdeleRing K ≃+* InfiniteAdeleRing K :=
  RingEquiv.ofRingHom (infiniteAdeleMap e.toRingHom) (infiniteAdeleMap e.symm.toRingHom)
    (RingHom.ext fun x => infiniteAdeleMap_rightInverse _ _ (fun y => by simp) x)
    (RingHom.ext fun x => infiniteAdeleMap_rightInverse _ _ (fun y => by simp) x)

def adE (e : InfiniteAdeleRing K ≃+* InfiniteAdeleRing K)
    (a : FiniteAdeleRing (𝓞 K) K ≃+* FiniteAdeleRing (𝓞 K) K) : AdeleRing (𝓞 K) K ≃+* AdeleRing (𝓞 K) K :=
  RingEquiv.prodCongr e a

end inf

open ArtinGalois.Fam (inverseTransposeHom₄)

theorem thGL_map {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (X : GL n R) :
    inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map f X) = Matrix.GeneralLinearGroup.map f (inverseTransposeHom₄ X) := by
  refine Units.ext ?_
  refine Matrix.ext fun i j => ?_
  show ((Matrix.GeneralLinearGroup.map f X)⁻¹).val j i = f ((X⁻¹).val j i)
  rw [← map_inv]
  rfl

end ArtinGaloisProofs.AdelicGaloisAction

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem gamEx_holds : ArtinGalois.HarmonicFormComparison.GamEx := by
  unfold ArtinGalois.HarmonicFormComparison.GamEx
  intro B D U V _ _ σ g α Ah J ψ h
  obtain ⟨-, ⟨gK, af, hgK, haf, halg, hAh⟩, -⟩ := h
  have hb : Function.Bijective gK.toRatAlgHom := AlgHom.bijective _
  let e : D.K ≃+* D.K := RingEquiv.ofBijective gK hb
  refine ⟨gK, ArtinGaloisProofs.AdelicGaloisAction.adE (ArtinGaloisProofs.AdelicGaloisAction.infE e) af, hgK, ?_, fun x => ?_, fun u h huh => ?_⟩
  · show Continuous (Prod.map (ArtinGaloisProofs.AdelicGaloisAction.infiniteAdeleMap e.toRingHom) af)
    exact (ArtinGaloisProofs.AdelicGaloisAction.continuous_infiniteAdeleMap e.toRingHom).prodMap haf
  · exact Prod.ext (ArtinGaloisProofs.AdelicGaloisAction.infiniteAdeleMap_algebraMap e.toRingHom x) (halg x)
  · set a := ArtinGaloisProofs.AdelicGaloisAction.adE (ArtinGaloisProofs.AdelicGaloisAction.infE e) af with ha
    let p1 : AdeleRing (𝓞 D.K) D.K →+* InfiniteAdeleRing D.K := RingHom.fst _ _
    let p2 : AdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K := RingHom.snd _ _
    have h1 : Matrix.GeneralLinearGroup.map p1 h = 1 := by
      refine Units.ext ?_
      refine Matrix.ext fun i j => ?_
      exact ((huh i j).1).trans Matrix.one_apply.symm
    have h2 : Matrix.GeneralLinearGroup.map p2 h = u := by
      refine Units.ext ?_
      refine Matrix.ext fun i j => ?_
      exact (huh i j).2
    have k1 : Matrix.GeneralLinearGroup.map p1 (Matrix.GeneralLinearGroup.map (a : _ →+* _) h) = 1 := by
      rw [← map_one (Matrix.GeneralLinearGroup.map (n := Fin D.N) (ArtinGaloisProofs.AdelicGaloisAction.infE e).toRingHom), ← h1]
      refine Units.ext ?_
      ext i j : 2
      rfl
    have k2 : Matrix.GeneralLinearGroup.map p2 (Matrix.GeneralLinearGroup.map (a : _ →+* _) h) =
        Matrix.GeneralLinearGroup.map (af : _ →+* _) u := by
      rw [← h2]
      refine Units.ext ?_
      ext i j : 2
      rfl
    have key : Matrix.GeneralLinearGroup.map p1 (AhA D g a h) = 1 ∧
        Matrix.GeneralLinearGroup.map p2 (AhA D g a h) = Ah u := by
      rw [hAh u]
      unfold AhA
      split_ifs
      · exact ⟨k1, k2⟩
      · constructor
        · show Matrix.GeneralLinearGroup.map p1 (inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (a : _ →+* _) h)) = 1
          rw [← ArtinGaloisProofs.AdelicGaloisAction.thGL_map, k1, map_one]
        · show Matrix.GeneralLinearGroup.map p2 (inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (a : _ →+* _) h)) = _
          rw [← ArtinGaloisProofs.AdelicGaloisAction.thGL_map, k2]
    intro i j
    exact ⟨(congrArg (fun M : GL (Fin D.N) (InfiniteAdeleRing D.K) => M.val i j) key.1).trans Matrix.one_apply,
      congrArg (fun M : GL (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K) => M.val i j) key.2⟩

end ArtinGalois.HarmonicFormComparison
