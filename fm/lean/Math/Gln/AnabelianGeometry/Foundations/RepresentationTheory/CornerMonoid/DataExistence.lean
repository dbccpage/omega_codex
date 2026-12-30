import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Continuity
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.TwistedCommutation
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Statement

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

theorem minRankIdempotent_mul_corner_mul (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ) (κ : ℕ) :
    MinRankIdempotent H j κ * (MinRankIdempotent H j κ * g κ * MinRankIdempotent H j κ) * MinRankIdempotent H j κ =
      MinRankIdempotent H j κ * g κ * MinRankIdempotent H j κ := by
  rw [show MinRankIdempotent H j κ * (MinRankIdempotent H j κ * g κ * MinRankIdempotent H j κ) * MinRankIdempotent H j κ =
    (MinRankIdempotent H j κ * MinRankIdempotent H j κ) * g κ * (MinRankIdempotent H j κ * MinRankIdempotent H j κ) by simp only [mul_assoc],
    (minRankIdempotent_spec H j).2.1 κ]

theorem ffa_minRankIdempotent_mul_mul (Sl : Set (LetterTuple X)) (hS : Sl = Set.univ ∨ Sl = Slj X j) (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ)
    (hg : FFa (JointWordImage H) Sl g) :
    FFa (JointWordImage H) Sl (fun κ => MinRankIdempotent H j κ * g κ * MinRankIdempotent H j κ) := by
  have hG := isMinimalIdempotentFamily_minRankIdempotent H j
  have he : FFa (JointWordImage H) Sl (MinRankIdempotent H j) := by
    rcases hS with rfl | rfl
    · exact minRankIdempotent_univ H j
    · exact (minRankIdempotent_spec H j).1
  exact FinitePowFactorialPeriod.FFa_mul_of_FFa _ _ hG.1 _ _ (FinitePowFactorialPeriod.FFa_mul_of_FFa _ _ hG.1 _ _ he hg) he

end

theorem exists_cornerGroup_matrix_data {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) [NeZero (qq X)]
    (om : TeichmullerMapData X.k p) (j : Fin X.J)
    (W0 : Subring (PadicAlgCl p)) (Mv : Model W0 (p : W0) (SiV X)) (hMv : Mv.IsNonemptyWordModel) (hTg : TgtV Mv)
    (Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (hMd : Md.IsNonemptyWordModel) (hMu : Mu.IsNonemptyWordModel) (hMt : Mt.IsNonemptyWordModel)
    (PP : Type) [Fintype PP] (la : PP → LetterTuple X → (WittRingOfSource X om)ˣ) (hla : ∀ P d, la P d ^ (qq X - 1) = 1)
    (iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ) (hinj : ∀ κ, Function.Injective (iom κ))
    (hTio : ∀ d κ x, iom κ (Mu.T d κ x) = Mt.T d κ (iom κ x))
    (hps : ∀ κ x, iom κ (Mu.ps κ x) = Mt.ps κ (iom (κ + 1) x))
    (G : Type) [Group G] [Fintype G] (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ))
    (ch : G → LetterTuple X → (WittRingOfSource X om)ˣ) (hsym : Sym (qq X) Mt G ac ch)
    (hfw : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) ∧ IsLocalRing (PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ))
    (hf0 : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (PowerQuotientRing W0 (p : W0) κ))
    (hcw : IsAdicComplete (Ideal.span {(p : WittRingOfSource X om)}) (WittRingOfSource X om))
    (hc0 : IsAdicComplete (Ideal.span {(p : W0)}) W0) (hk0 : IsField (PowerQuotientRing W0 (p : W0) 1))
    (hnw : ∀ (κ : ℕ) (x : WittRingOfSource X om), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : WittRingOfSource X om) ^ κ ∣ x)
    (hnuw : ¬ IsUnit (p : WittRingOfSource X om))
    (hn0 : ∀ (κ : ℕ) (x : W0), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : W0) ^ κ ∣ x)
    (hnu0 : ¬ IsUnit (p : W0)) (hq : 2 ≤ qq X) :
    ∃ D : CornerMonoidData X om Md Mu Mt Mv G PP j, D.IsCornerMonoidData ch la ac iom ∧
    (∀ i j, Continuous fun h => D.Rt (D.ia h) i j) ∧
    (∀ i j, Continuous fun h => (D.pi h : Matrix (Fin 2) (Fin 2) W0) i j) ∧
    (∀ g, Continuous fun h => ((D.chM g (D.ia h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) ∧
    (∀ P, Continuous fun h => ((D.laM P (D.ia h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) ∧
    (∀ s' : Matrix.SpecialLinearGroup (Fin 2) W0, ∃ h, (D.pi h : Matrix (Fin 2) (Fin 2) W0) = s') ∧
    Function.Injective D.io.mulVec ∧ (∀ B, D.io * D.Ru B = D.Rt B * D.io) ∧
    ∀ g B x, D.ρ g ((D.Rt B).mulVec x) = ((D.chM g B : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) • (D.Rt B).mulVec (D.ρ g x) := by
  haveI : NeZero (qq X - 1) := ⟨by omega⟩
  have fin : ∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ) := fun κ => by
    haveI : Finite (Wkk X om κ) := by
      rcases Nat.eq_zero_or_pos κ with h | h
      · subst h; exact finite_quotient_level_zero
      · exact (hfw κ h).1
    haveI : Finite (PowerQuotientRing W0 (p : W0) κ) := by
      rcases Nat.eq_zero_or_pos κ with h | h
      · subst h; exact finite_quotient_level_zero
      · exact (hf0 κ h).1
    exact jointLevelMonoid_fin hMd hMu hMt hMv κ
  have H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la :=
    ⟨hMd, hMu, hMt, hMv, hsym.2.1, hla, hfw, hf0, hcw, hc0, hk0, fin⟩
  haveI hF : Fact (IsMinimalIdempotentFamily (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) := ⟨isMinimalIdempotentFamily_minRankIdempotent H j⟩
  haveI := fin
  obtain ⟨he, hee, -⟩ := minRankIdempotent_spec H j
  refine ⟨{ Mo := CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j)
            HH := CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j)
            ia := CornerGroupInclusion
            r := IdempotentCoverRank H j
            s := IdempotentBaseRank H j
            Rt := CornerCoverMatrixHom H j
            Ru := CornerBaseMatrixHom H j
            chM := CornerGroupCharacter H j
            laM := CornerPointCharacter H j
            pi := (CornerTargetMatrixHom H j hTg).toHomUnits
            io := IdempotentIntertwinerMatrix H j iom hTio hps
            ρ := IdempotentRangeRepresentation H j ac hsym.2.2 hsym.1
            real := fun a => ToJointFamily a.val
            e := ToJointFamily (MinRankIdempotent H j)
            bt := IdempotentCoverBasis H j
            bu := IdempotentBaseBasis H j
            bv := TargetBasisFinTwo H j hTg },
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact jointLevelMonoid_isInJointWordClosure H.hd H.hu H.ht H.hv ch la H.hch H.hla _ _ he
  · show ToJointFamily (fun κ => MinRankIdempotent H j κ * MinRankIdempotent H j κ) = _
    rw [funext hee]
  · intro g
    show ((JointGroupCharacterComponent (MinRankIdempotent H j 0) g : (WittRingOfSource X om)ˣ)) = 1
    rw [minRankIdempotent_groupCharacter_eq_one]; rfl
  · intro P
    show ((JointPointCharacterComponent (MinRankIdempotent H j 0) P : (WittRingOfSource X om)ˣ)) = 1
    rw [minRankIdempotent_pointCharacter_eq_one]; rfl
  · exact finrank_range_targetComponent_eq_two H j hTg
  · intro j' hj'
    exact finrank_range_minRankIdempotent_of_ne H j j' hj' hTg
  · rfl
  · intro a b; rfl
  · intro a
    refine ⟨?_, jointLevelMonoid_isInJointWordClosure H.hd H.hu H.ht H.hv ch la H.hch H.hla _ _ a.ff⟩
    show ToJointFamily (fun κ => MinRankIdempotent H j κ * a.val κ * MinRankIdempotent H j κ) = ToJointFamily a.val
    rw [funext a.und]
  · intro B hB hU
    obtain ⟨g, hg, rfl⟩ := exists_toJointFamily_eq_of_isInJointWordClosure H.hd H.hu H.ht H.hv ch la H.hch H.hla Set.univ B hB
    exact ⟨⟨fun κ => MinRankIdempotent H j κ * g κ * MinRankIdempotent H j κ, ffa_minRankIdempotent_mul_mul H j _ (Or.inl rfl) g hg,
      minRankIdempotent_mul_corner_mul H j g⟩, hU⟩
  · intro h
    exact jointLevelMonoid_isInJointWordClosure H.hd H.hu H.ht H.hv ch la H.hch H.hla _ _ h.ff
  · intro B hB hU
    obtain ⟨g, hg, rfl⟩ := exists_toJointFamily_eq_of_isInJointWordClosure H.hd H.hu H.ht H.hv ch la H.hch H.hla (Slj X j) B hB
    exact ⟨⟨⟨fun κ => MinRankIdempotent H j κ * g κ * MinRankIdempotent H j κ,
      wordClosure_mono _ (Set.subset_univ _) _ (ffa_minRankIdempotent_mul_mul H j _ (Or.inr rfl) g hg), minRankIdempotent_mul_corner_mul H j g⟩,
      ffa_minRankIdempotent_mul_mul H j _ (Or.inr rfl) g hg⟩, hU⟩
  · intro a κ
    exact cornerCoverMatrixHom_spec H j a κ
  · intro a κ
    exact cornerBaseMatrixHom_spec H j a κ
  · intro h κ
    exact cornerTargetMatrixHom_spec H j hTg h κ
  · intro g a; rfl
  · intro P a; rfl
  · intro κ i
    exact idempotentIntertwinerMatrix_ax H j iom hTio hps κ i
  · intro g κ i
    exact action_idempotentCoverBasis_eq_sum H j ac hsym.2.2 hsym.1 g κ i
  · intro i i'
    exact continuous_cornerCoverMatrixHom_entry H j hnw hnuw i i'
  · intro i i'
    exact continuous_cornerTargetMatrixHom_apply H j hTg hn0 hnu0 i i'
  · intro g
    exact continuous_cornerGroupCharacter H j g
  · intro P
    exact continuous_cornerPointCharacter H j P
  · intro s'
    exact exists_cornerTargetMatrixHom_eq_specialLinear H j hTg s'
  · exact inclusionMatrix_mulVec_injective H j iom hTio hps hinj
  · intro B
    exact inclusionMatrix_mul_cornerBaseMatrixHom H j iom hTio hps B
  · intro g B x
    exact idempotentRangeRepresentation_twisted_comm H j ac hsym.2.2 hsym.1 g B x

end Hzk
end G
end PadicSections
