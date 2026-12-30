import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.StreamRanks
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.LimitMatrix

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la) [NeZero (qq X)] (j : Fin X.J)

theorem minRankIdempotent_groupCharacter_eq_one (g : G) (κ : ℕ) : JointGroupCharacterComponent (MinRankIdempotent H j κ) g = 1 := by
  have := congrFun (congrArg JointGroupCharacterComponent ((minRankIdempotent_spec H j).2.1 κ)) g
  rw [jointGroupCharacterComponent_mul, Pi.mul_apply] at this
  exact group_eq_one_of_mul_self_eq _ this

theorem minRankIdempotent_pointCharacter_eq_one (P : PP) (κ : ℕ) : JointPointCharacterComponent (MinRankIdempotent H j κ) P = 1 := by
  have := congrFun (congrArg JointPointCharacterComponent ((minRankIdempotent_spec H j).2.1 κ)) P
  rw [jointPointCharacterComponent_mul, Pi.mul_apply] at this
  exact group_eq_one_of_mul_self_eq _ this

theorem idempotentTargetRank_eq_two (hT : TgtV Mv) : IdempotentTargetRank H j = 2 := by
  letI : Field (PowerQuotientRing W0 (p : W0) 1) := H.hk0.toField
  have h1 := finrank_range_minRankIdempotent_self_eq_two H j hT
  rw [Module.finrank_eq_card_basis (IdempotentTargetBasis H j 1), Fintype.card_fin] at h1
  exact h1

def TargetBasisFinTwo (hT : TgtV Mv) (κ : ℕ) :
    Module.Basis (Fin 2) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (JointTargetComponent (MinRankIdempotent H j κ) j)) :=
  (IdempotentTargetBasis H j κ).reindex (finCongr (idempotentTargetRank_eq_two H j hT))

theorem targetBasisFinTwo_ps (hT : TgtV Mv) (κ : ℕ) (i : Fin 2) :
    Mv.ps κ ((TargetBasisFinTwo H j hT (κ + 1) i : Mv.L (κ + 1)) : Mv.A (κ + 1)) =
      ((TargetBasisFinTwo H j hT κ i : Mv.L κ) : Mv.A κ) := by
  simp only [TargetBasisFinTwo, Module.Basis.reindex_apply]
  exact idempotentTargetBasis_ps H j κ _

variable [hF : Fact (IsMinimalIdempotentFamily (JointWordImage H) (Slj X j) (MinRankIdempotent H j))]
  [hfin : ∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ)]

def CornerCoverMatrixHom : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j) →*
    Matrix (Fin (IdempotentCoverRank H j)) (Fin (IdempotentCoverRank H j)) (WittRingOfSource X om) := by
  refine CornerMatrixHom Mt H.ht H.hfw H.hcw (fun κ => JointThirdComponent (MinRankIdempotent H j κ)) (ff1_jointThirdComponent_minRankIdempotent H j)
    (et_idem H j) (IdempotentCoverRank H j) (IdempotentCoverBasis H j) (idempotentCoverBasis_ps H j) (fun a κ => JointThirdComponent (a.val κ)) ?_ ?_ ?_ ?_
  · exact fun a => wordClosure_third_component H.hd H.hu H.ht H.hv ch la H.hch H.hla Set.univ a.val a.ff
  · intro a a' κ
    rw [cornerMonoid_mul_val, jointThirdComponent_mul]
  · funext κ
    rw [cornerMonoid_one_val]
  · intro a κ
    rw [← jointThirdComponent_mul, mul_minimalIdempotent_eq_of_corner hF.out a.val a.und κ]

theorem cornerCoverMatrixHom_spec (a : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) (κ : ℕ) :
    LinearMap.toMatrix ((IdempotentCoverBasis H j) κ) ((IdempotentCoverBasis H j) κ)
      (cornerMap Mt κ (JointThirdComponent (MinRankIdempotent H j κ)) (JointThirdComponent (a.val κ)) (JointThirdComponent (MinRankIdempotent H j κ))) =
    (CornerCoverMatrixHom H j a).map (Ideal.Quotient.mk (Ideal.span {(p : (WittRingOfSource X om)) ^ κ})) := by
  have h := cornerMatrixHom_spec Mt H.ht H.hfw H.hcw (fun κ => JointThirdComponent (MinRankIdempotent H j κ)) (ff1_jointThirdComponent_minRankIdempotent H j)
    (et_idem H j) (IdempotentCoverRank H j) (IdempotentCoverBasis H j) (idempotentCoverBasis_ps H j) (fun a κ => JointThirdComponent (a.val κ)) ?_ ?_ ?_ ?_ a κ
  exact h

def CornerBaseMatrixHom : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j) →*
    Matrix (Fin (IdempotentBaseRank H j)) (Fin (IdempotentBaseRank H j)) (WittRingOfSource X om) := by
  refine CornerMatrixHom Mu H.hu H.hfw H.hcw (fun κ => JointSecondComponent (MinRankIdempotent H j κ)) (ff1_jointSecondComponent_minRankIdempotent H j)
    (jointSecondComponent_minRankIdempotent_mul_self H j) (IdempotentBaseRank H j) (IdempotentBaseBasis H j) (idempotentBaseBasis_ps H j) (fun a κ => JointSecondComponent (a.val κ)) ?_ ?_ ?_ ?_
  · exact fun a => wordClosure_second_component H.hd H.hu H.ht H.hv ch la H.hch H.hla Set.univ a.val a.ff
  · intro a a' κ
    rw [cornerMonoid_mul_val, jointSecondComponent_mul]
  · funext κ
    rw [cornerMonoid_one_val]
  · intro a κ
    rw [← jointSecondComponent_mul, mul_minimalIdempotent_eq_of_corner hF.out a.val a.und κ]

theorem cornerBaseMatrixHom_spec (a : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) (κ : ℕ) :
    LinearMap.toMatrix ((IdempotentBaseBasis H j) κ) ((IdempotentBaseBasis H j) κ)
      (cornerMap Mu κ (JointSecondComponent (MinRankIdempotent H j κ)) (JointSecondComponent (a.val κ)) (JointSecondComponent (MinRankIdempotent H j κ))) =
    (CornerBaseMatrixHom H j a).map (Ideal.Quotient.mk (Ideal.span {(p : (WittRingOfSource X om)) ^ κ})) := by
  have h := cornerMatrixHom_spec Mu H.hu H.hfw H.hcw (fun κ => JointSecondComponent (MinRankIdempotent H j κ)) (ff1_jointSecondComponent_minRankIdempotent H j)
    (jointSecondComponent_minRankIdempotent_mul_self H j) (IdempotentBaseRank H j) (IdempotentBaseBasis H j) (idempotentBaseBasis_ps H j) (fun a κ => JointSecondComponent (a.val κ)) ?_ ?_ ?_ ?_ a κ
  exact h

def CornerTargetMatrixHom (hT : TgtV Mv) : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j) →*
    Matrix (Fin (2)) (Fin (2)) W0 := by
  refine CornerMatrixHom Mv H.hv H.hf0 H.hc0 (fun κ => JointTargetComponent (MinRankIdempotent H j κ) j) (ff1_jointTargetComponent_minRankIdempotent H j j)
    (jointTargetComponent_minRankIdempotent_mul_self H j j) (2) (TargetBasisFinTwo H j hT) (targetBasisFinTwo_ps H j hT) (fun (a : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) κ => JointTargetComponent (a.val.val κ) j) ?_ ?_ ?_ ?_
  · exact fun h => wordClosure_target_component H.hd H.hu H.ht H.hv ch la H.hch H.hla Set.univ j Set.univ (fun _ _ => trivial) h.val.val h.val.ff
  · intro a a' κ
    rw [cornerGroup_mul_val, cornerMonoid_mul_val, jointTargetComponent_mul, Pi.mul_apply]
  · funext κ
    rw [cornerGroup_one_val, cornerMonoid_one_val]
  · intro a κ
    rw [← Pi.mul_apply (JointTargetComponent (a.val.val κ)), ← jointTargetComponent_mul, mul_minimalIdempotent_eq_of_corner hF.out a.val.val a.val.und κ]

theorem cornerTargetMatrixHom_spec (hT : TgtV Mv) (a : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) (κ : ℕ) :
    LinearMap.toMatrix ((TargetBasisFinTwo H j hT) κ) ((TargetBasisFinTwo H j hT) κ)
      (cornerMap Mv κ (JointTargetComponent (MinRankIdempotent H j κ) j) (JointTargetComponent (a.val.val κ) j) (JointTargetComponent (MinRankIdempotent H j κ) j)) =
    (CornerTargetMatrixHom H j hT a).map (Ideal.Quotient.mk (Ideal.span {(p : W0) ^ κ})) := by
  have h := cornerMatrixHom_spec Mv H.hv H.hf0 H.hc0 (fun κ => JointTargetComponent (MinRankIdempotent H j κ) j) (ff1_jointTargetComponent_minRankIdempotent H j j)
    (jointTargetComponent_minRankIdempotent_mul_self H j j) (2) (TargetBasisFinTwo H j hT) (targetBasisFinTwo_ps H j hT) (fun (a : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) κ => JointTargetComponent (a.val.val κ) j) ?_ ?_ ?_ ?_ a κ
  exact h

def CornerGroupCharacter (g : G) : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j) →* (WittRingOfSource X om)ˣ where
  toFun a := (JointGroupCharacterComponent (a.val 0) g : (WittRingOfSource X om)ˣ)
  map_one' := by
    show ((JointGroupCharacterComponent (MinRankIdempotent H j 0) g : _) : (WittRingOfSource X om)ˣ) = 1
    rw [minRankIdempotent_groupCharacter_eq_one]; rfl
  map_mul' _ _ := rfl

def CornerPointCharacter (P : PP) : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j) →* (WittRingOfSource X om)ˣ where
  toFun a := (JointPointCharacterComponent (a.val 0) P : (WittRingOfSource X om)ˣ)
  map_one' := by
    show ((JointPointCharacterComponent (MinRankIdempotent H j 0) P : _) : (WittRingOfSource X om)ˣ) = 1
    rw [minRankIdempotent_pointCharacter_eq_one]; rfl
  map_mul' _ _ := rfl

end

end Hzk
end G
end PadicSections
