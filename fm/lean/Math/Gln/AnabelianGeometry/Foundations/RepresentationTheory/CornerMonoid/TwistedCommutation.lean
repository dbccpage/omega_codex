import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.GroupActionOnRange
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.IntertwinerLemmas

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps Matrix

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} [Group G] {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la) [NeZero (qq X)] (j : Fin X.J)
  (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ))
  (hs : ∀ κ g d x, ac κ g (Mt.T d κ x) =
    (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) (ch g d : WittRingOfSource X om)) • Mt.T d κ (ac κ g x))
  (hsp : ∀ κ g x, Mt.ps κ (ac (κ + 1) g x) = ac κ g (Mt.ps κ x))
  [hF : Fact (IsMinimalIdempotentFamily (JointWordImage H) (Slj X j) (MinRankIdempotent H j))]
  [hfin : ∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ)]

theorem idempotentActionMatrix_mul_cornerCoverMatrixHom (B : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) (g : G) :
    IdempotentActionMatrix H j ac hs hsp g * CornerCoverMatrixHom H j B =
      ((CornerGroupCharacter H j g B : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) • (CornerCoverMatrixHom H j B * IdempotentActionMatrix H j ac hs hsp g) := by
  apply matrix_eq_of_forall_map_quotient_pow_eq₂ H.hcw
  intro κ
  have hsm : (((CornerGroupCharacter H j g B : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) •
      (CornerCoverMatrixHom H j B * IdempotentActionMatrix H j ac hs hsp g)).map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})) =
      (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) ((CornerGroupCharacter H j g B : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) •
      (CornerCoverMatrixHom H j B * IdempotentActionMatrix H j ac hs hsp g).map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})) := by
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [hsm, Matrix.map_mul, Matrix.map_mul, idempotentActionMatrix_spec, ← cornerCoverMatrixHom_spec,
    ← LinearMap.toMatrix_comp (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ),
    ← LinearMap.toMatrix_comp (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ), ← map_smul]
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext; apply Subtype.ext
  obtain ⟨w, -, hwt, -, hc1⟩ := exists_word_eq_idempotent_character_eq_one H j κ
  obtain ⟨v, -, hvt, hvc⟩ := family_eq_word_at_level H B.val B.ff κ
  show ac κ g ((JointThirdComponent (MinRankIdempotent H j κ) (JointThirdComponent (B.val κ) x) : Mt.L κ) : Mt.A κ) =
    (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) ((JointGroupCharacterComponent (B.val 0) g : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) •
    ((JointThirdComponent (MinRankIdempotent H j κ) (JointThirdComponent (B.val κ) (IdempotentRangeAction H j ac hs κ g x)) : Mt.L κ) : Mt.A κ)
  rw [hwt, hvt, hwt, hvt, idempotentRangeAction_coe, hvc, ← Module.End.mul_apply, ← lattice_wordOperator_append,
    action_wordOperator_eq_character_smul ac hs, chw_append_eq_mul_rev, hc1, one_mul, lattice_wordOperator_append, Module.End.mul_apply]

theorem idempotentRangeRepresentation_twisted_comm (g : G) (B : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j))
    (x : Fin (IdempotentCoverRank H j) → WittRingOfSource X om) :
    IdempotentRangeRepresentation H j ac hs hsp g ((CornerCoverMatrixHom H j B).mulVec x) =
      ((CornerGroupCharacter H j g B : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) • (CornerCoverMatrixHom H j B).mulVec (IdempotentRangeRepresentation H j ac hs hsp g x) := by
  show (IdempotentActionMatrix H j ac hs hsp g).mulVec ((CornerCoverMatrixHom H j B).mulVec x) =
    _ • (CornerCoverMatrixHom H j B).mulVec ((IdempotentActionMatrix H j ac hs hsp g).mulVec x)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, idempotentActionMatrix_mul_cornerCoverMatrixHom H j ac hs hsp B g, Matrix.smul_mulVec]

end

end Hzk
end G
end PadicSections
