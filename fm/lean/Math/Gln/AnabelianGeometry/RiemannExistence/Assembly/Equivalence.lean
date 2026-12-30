import Gln.AnabelianGeometry.RiemannExistence.IntermediateStatements

noncomputable section

namespace NonPolarizableAndCovers

section B2asmAux

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {B : Type} [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B]

theorem pull_res_eq_pull_id_algebraMap (a : A) :
    pull (⟨(Pts.res : Pts B → Pts A), Pts.continuous_res⟩ : C(Pts B, Pts A)) a =
      pull (ContinuousMap.id (Pts B)) (algebraMap A B a) := by
  ext y; rfl

theorem mem_intFun_res_of_finite (hF : Module.Finite A B) (b : B) :
    pull (ContinuousMap.id (Pts B)) b ∈
      IntFun (⟨(Pts.res : Pts B → Pts A), Pts.continuous_res⟩ : C(Pts B, Pts A)) := by
  haveI := hF
  obtain ⟨P, hm, hP⟩ := Algebra.IsIntegral.isIntegral (R := A) b
  change RingHom.IsIntegralElem (pull _) (pull (ContinuousMap.id (Pts B)) b)
  refine ⟨P, hm, ?_⟩
  have hcomp : pull (⟨(Pts.res : Pts B → Pts A), Pts.continuous_res⟩ : C(Pts B, Pts A)) =
      (pull (ContinuousMap.id (Pts B))).comp (algebraMap A B) :=
    RingHom.ext fun a => pull_res_eq_pull_id_algebraMap a
  rw [hcomp, ← Polynomial.hom_eval₂, hP, map_zero]

end B2asmAux

theorem riemannExistenceEquivalence_holds : B2Of := by
  intro HS Hc HI A iA1 iA2 iA3 B iB1 iB2 iB3 iB4 hE hF
  let p : C(Pts B, Pts A) := ⟨(Pts.res : Pts B → Pts A), Pts.continuous_res⟩
  obtain ⟨hcov, exists_place_above₆⟩ := Hc A B hE hF
  obtain ⟨hEt, hFi, hhom⟩ := HS A (Pts B) p hcov exists_place_above₆
  let φ : B →+* IntFun p := (pull (ContinuousMap.id (Pts B))).codRestrict (IntFun p) (mem_intFun_res_of_finite hF)
  letI iAC : Algebra A (IntFun p) := (toIntFun p).toAlgebra
  letI iBC : Algebra B (IntFun p) := φ.toAlgebra
  haveI t1 : IsScalarTower ℂ A (IntFun p) := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext; ext y; exact ((Pts.res (A := A) (B := B) y).hom.commutes c).symm
  haveI t2 : IsScalarTower ℂ B (IntFun p) := IsScalarTower.of_algebraMap_eq fun c => by
    apply Subtype.ext; ext y; exact (y.hom.commutes c).symm
  haveI t3 : IsScalarTower A B (IntFun p) := IsScalarTower.of_algebraMap_eq fun a =>
    Subtype.ext (pull_res_eq_pull_id_algebraMap (B := B) a)
  have hli : Function.LeftInverse (Pts.res : Pts (IntFun p) → Pts B) (ev p) :=
    fun y => AlgHom.ext fun b => rfl
  have hresbij : Function.Bijective (Pts.res : Pts (IntFun p) → Pts B) :=
    ⟨Function.LeftInverse.injective (hli.rightInverse_of_surjective hhom.bijective.2), hli.surjective⟩
  have hbij : Function.Bijective (algebraMap B (IntFun p)) := HI hE hF hEt hFi hresbij
  refine ⟨fun b b' h => hbij.1 (Subtype.ext h), fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := hbij.2 ⟨f, hf⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, rfl⟩
    exact mem_intFun_res_of_finite hF b

end NonPolarizableAndCovers

end
