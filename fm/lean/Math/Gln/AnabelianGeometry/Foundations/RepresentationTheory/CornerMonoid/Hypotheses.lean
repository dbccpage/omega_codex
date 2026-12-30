import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.LeastRankIdempotent
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.CornerTopology

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

structure HzkBtG_Hyp (Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
    (G PP : Type) (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) : Prop where
  hd : Md.IsNonemptyWordModel
  hu : Mu.IsNonemptyWordModel
  ht : Mt.IsNonemptyWordModel
  hv : Mv.IsNonemptyWordModel
  hch : ∀ g d, ch g d ^ (qq X - 1) = 1
  hla : ∀ P d, la P d ^ (qq X - 1) = 1
  hfw : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) ∧ IsLocalRing (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ)
  hf0 : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (PowerQuotientRing W0 (p : W0) κ)
  hcw : IsAdicComplete (Ideal.span {(p : WittRingOfSource X om)}) (WittRingOfSource X om)
  hc0 : IsAdicComplete (Ideal.span {(p : W0)}) W0
  hk0 : IsField (PowerQuotientRing W0 (p : W0) 1)
  fin : ∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ)

variable {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la)

def JointWordImage : ∀ κ, List (LetterTuple X) → JointLevelMonoid Md Mu Mt Mv G PP κ :=
  JointLevelWordImage H.hd H.hu H.ht H.hv ch la H.hch H.hla

theorem exists_idempotent_jointWordImage_rank [NeZero (qq X)] (j : Fin X.J) :
    ∃ n, ∃ e : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ, FFa (JointWordImage H) (Slj X j) e ∧
      (∀ κ, e κ * e κ = e κ) ∧ LevelOneTotalRank e = n :=
  haveI := H.fin
  exists_idempotent_wordClosure_levelOneTotalRank H.hd H.hu H.ht H.hv ch la H.hch H.hla j

def MinRankIdempotent [NeZero (qq X)] (j : Fin X.J) : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_idempotent_jointWordImage_rank H j)).choose

theorem minRankIdempotent_spec [NeZero (qq X)] (j : Fin X.J) :
    FFa (JointWordImage H) (Slj X j) (MinRankIdempotent H j) ∧ (∀ κ, MinRankIdempotent H j κ * MinRankIdempotent H j κ = MinRankIdempotent H j κ) ∧
      LevelOneTotalRank (MinRankIdempotent H j) = @Nat.find _ (Classical.decPred _) (exists_idempotent_jointWordImage_rank H j) :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_idempotent_jointWordImage_rank H j)).choose_spec

theorem isMinimalIdempotentFamily_minRankIdempotent [NeZero (qq X)] (j : Fin X.J) :
    IsMinimalIdempotentFamily (JointWordImage H) (Slj X j) (MinRankIdempotent H j) := by
  obtain ⟨he, hee, hrk⟩ := minRankIdempotent_spec H j
  refine ⟨jointLevelWordImage_append H.hd H.hu H.ht H.hv ch la H.hch H.hla, he, hee, fun f hf hff hefe => ?_⟩
  have hef : ∀ κ, MinRankIdempotent H j κ * f κ = f κ := fun κ => by
    conv_lhs => rw [← hefe κ]
    rw [← mul_assoc, ← mul_assoc, hee κ, hefe κ]
  have hfe : ∀ κ, f κ * MinRankIdempotent H j κ = f κ := fun κ => by
    conv_lhs => rw [← hefe κ]
    rw [mul_assoc, hee κ, hefe κ]
  refine idempotent_eq_of_levelOneTotalRank_le H.hd H.hu H.ht H.hv ch la H.hch H.hla H.hfw H.hf0 (Slj X j) _ f he hee hf hff hef hfe ?_
  rw [hrk]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_idempotent_jointWordImage_rank H j) _ ⟨f, hf, hff, rfl⟩

theorem minRankIdempotent_univ [NeZero (qq X)] (j : Fin X.J) : FFa (JointWordImage H) Set.univ (MinRankIdempotent H j) :=
  wordClosure_mono _ (Set.subset_univ _) _ (minRankIdempotent_spec H j).1

theorem ff1_jointThirdComponent_minRankIdempotent [NeZero (qq X)] (j : Fin X.J) : IsWordEndomorphismFamily Mt Set.univ (fun κ => JointThirdComponent (MinRankIdempotent H j κ)) :=
  wordClosure_third_component H.hd H.hu H.ht H.hv ch la H.hch H.hla _ _ (minRankIdempotent_univ H j)

theorem ff1_jointSecondComponent_minRankIdempotent [NeZero (qq X)] (j : Fin X.J) : IsWordEndomorphismFamily Mu Set.univ (fun κ => JointSecondComponent (MinRankIdempotent H j κ)) :=
  wordClosure_second_component H.hd H.hu H.ht H.hv ch la H.hch H.hla _ _ (minRankIdempotent_univ H j)

theorem ff1_jointTargetComponent_minRankIdempotent [NeZero (qq X)] (j j' : Fin X.J) :
    IsWordEndomorphismFamily Mv Set.univ (fun κ => JointTargetComponent (MinRankIdempotent H j κ) j') :=
  wordClosure_target_component H.hd H.hu H.ht H.hv ch la H.hch H.hla _ j' Set.univ (fun _ _ => trivial) _ (minRankIdempotent_univ H j)

theorem et_idem [NeZero (qq X)] (j : Fin X.J) (κ : ℕ) :
    JointThirdComponent (MinRankIdempotent H j κ) * JointThirdComponent (MinRankIdempotent H j κ) = JointThirdComponent (MinRankIdempotent H j κ) := by
  rw [← jointThirdComponent_mul, (minRankIdempotent_spec H j).2.1 κ]

theorem jointSecondComponent_minRankIdempotent_mul_self [NeZero (qq X)] (j : Fin X.J) (κ : ℕ) :
    JointSecondComponent (MinRankIdempotent H j κ) * JointSecondComponent (MinRankIdempotent H j κ) = JointSecondComponent (MinRankIdempotent H j κ) := by
  rw [← jointSecondComponent_mul, (minRankIdempotent_spec H j).2.1 κ]

theorem jointTargetComponent_minRankIdempotent_mul_self [NeZero (qq X)] (j j' : Fin X.J) (κ : ℕ) :
    JointTargetComponent (MinRankIdempotent H j κ) j' * JointTargetComponent (MinRankIdempotent H j κ) j' = JointTargetComponent (MinRankIdempotent H j κ) j' := by
  rw [← Pi.mul_apply, ← jointTargetComponent_mul, (minRankIdempotent_spec H j).2.1 κ]

theorem exists_compatible_basis_range_thirdComponent [NeZero (qq X)] (j : Fin X.J) :
    ∃ (rh : ℕ) (b : ∀ κ, Module.Basis (Fin rh) (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) (LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)))),
      ∀ κ i, Mt.ps κ ((b (κ + 1) i : Mt.L (κ + 1)) : Mt.A (κ + 1)) = ((b κ i : Mt.L κ) : Mt.A κ) :=
  CompatibleBases.s1_holds _ _ _ Mt H.ht H.hfw Set.univ _ (ff1_jointThirdComponent_minRankIdempotent H j) (et_idem H j)

theorem exists_compatible_basis_range_secondComponent [NeZero (qq X)] (j : Fin X.J) :
    ∃ (rh : ℕ) (b : ∀ κ, Module.Basis (Fin rh) (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) (LinearMap.range (JointSecondComponent (MinRankIdempotent H j κ)))),
      ∀ κ i, Mu.ps κ ((b (κ + 1) i : Mu.L (κ + 1)) : Mu.A (κ + 1)) = ((b κ i : Mu.L κ) : Mu.A κ) :=
  CompatibleBases.s1_holds _ _ _ Mu H.hu H.hfw Set.univ _ (ff1_jointSecondComponent_minRankIdempotent H j) (jointSecondComponent_minRankIdempotent_mul_self H j)

theorem exists_compatible_basis_range_targetComponent [NeZero (qq X)] (j : Fin X.J) :
    ∃ (rh : ℕ) (b : ∀ κ, Module.Basis (Fin rh) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (JointTargetComponent (MinRankIdempotent H j κ) j))),
      ∀ κ i, Mv.ps κ ((b (κ + 1) i : Mv.L (κ + 1)) : Mv.A (κ + 1)) = ((b κ i : Mv.L κ) : Mv.A κ) :=
  CompatibleBases.s1_holds _ _ _ Mv H.hv H.hf0 Set.univ _ (ff1_jointTargetComponent_minRankIdempotent H j j) (jointTargetComponent_minRankIdempotent_mul_self H j j)

def IdempotentCoverRank [NeZero (qq X)] (j : Fin X.J) : ℕ := (exists_compatible_basis_range_thirdComponent H j).choose
def IdempotentCoverBasis [NeZero (qq X)] (j : Fin X.J) :
    ∀ κ, Module.Basis (Fin (IdempotentCoverRank H j)) (Wkk X om κ) (LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ))) :=
  (exists_compatible_basis_range_thirdComponent H j).choose_spec.choose
theorem idempotentCoverBasis_ps [NeZero (qq X)] (j : Fin X.J) (κ : ℕ) (i : Fin (IdempotentCoverRank H j)) :
    Mt.ps κ ((IdempotentCoverBasis H j (κ + 1) i : Mt.L (κ + 1)) : Mt.A (κ + 1)) = ((IdempotentCoverBasis H j κ i : Mt.L κ) : Mt.A κ) :=
  (exists_compatible_basis_range_thirdComponent H j).choose_spec.choose_spec κ i

def IdempotentBaseRank [NeZero (qq X)] (j : Fin X.J) : ℕ := (exists_compatible_basis_range_secondComponent H j).choose
def IdempotentBaseBasis [NeZero (qq X)] (j : Fin X.J) :
    ∀ κ, Module.Basis (Fin (IdempotentBaseRank H j)) (Wkk X om κ) (LinearMap.range (JointSecondComponent (MinRankIdempotent H j κ))) :=
  (exists_compatible_basis_range_secondComponent H j).choose_spec.choose
theorem idempotentBaseBasis_ps [NeZero (qq X)] (j : Fin X.J) (κ : ℕ) (i : Fin (IdempotentBaseRank H j)) :
    Mu.ps κ ((IdempotentBaseBasis H j (κ + 1) i : Mu.L (κ + 1)) : Mu.A (κ + 1)) = ((IdempotentBaseBasis H j κ i : Mu.L κ) : Mu.A κ) :=
  (exists_compatible_basis_range_secondComponent H j).choose_spec.choose_spec κ i

def IdempotentTargetRank [NeZero (qq X)] (j : Fin X.J) : ℕ := (exists_compatible_basis_range_targetComponent H j).choose
def IdempotentTargetBasis [NeZero (qq X)] (j : Fin X.J) :
    ∀ κ, Module.Basis (Fin (IdempotentTargetRank H j)) (PowerQuotientRing W0 (p : W0) κ) (LinearMap.range (JointTargetComponent (MinRankIdempotent H j κ) j)) :=
  (exists_compatible_basis_range_targetComponent H j).choose_spec.choose
theorem idempotentTargetBasis_ps [NeZero (qq X)] (j : Fin X.J) (κ : ℕ) (i : Fin (IdempotentTargetRank H j)) :
    Mv.ps κ ((IdempotentTargetBasis H j (κ + 1) i : Mv.L (κ + 1)) : Mv.A (κ + 1)) = ((IdempotentTargetBasis H j κ i : Mv.L κ) : Mv.A κ) :=
  (exists_compatible_basis_range_targetComponent H j).choose_spec.choose_spec κ i

end

end Hzk
end G
end PadicSections
