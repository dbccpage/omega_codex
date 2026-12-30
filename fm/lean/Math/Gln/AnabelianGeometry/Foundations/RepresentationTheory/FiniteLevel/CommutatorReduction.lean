import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.ReductionEquivariant
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.WordCharacters

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)} {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)}
  {Mv : Model W0 (p : W0) (SiV X)} {G PP : Type} [Group G] {j : Fin X.J}
  {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  {ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ)} {iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ}

theorem levelFixedSubmodule_fix (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ)
    (w : List (LetterTuple X)) (hw : ∀ x : Mt.L κ, Mt.ModelWordOperator κ w x = (D.e.Bt κ x : Mt.A κ)) (y : Fin D.r → WittRingOfSource X om) :
    Mt.ModelWordOperator κ w (HzkBlvRedD_t D κ y) = HzkBlvRedD_t D κ y := by
  rw [← levelReduction_coe, hw, levelReductionAction_levelThetaFixedPoints D hD]

theorem levelFixedSubmodule_word (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ) (B : D.Mo) :
    ∃ u : List (LetterTuple X), ∀ y, HzkBlvRedD_t D κ ((D.Rt B).mulVec y) = Mt.ModelWordOperator κ u (HzkBlvRedD_t D κ y) := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hD'
  obtain ⟨u, -, -, -, -, hl⟩ := (h9 B).2 κ
  refine ⟨u, fun y => ?_⟩
  rw [← levelReduction_coe, ← levelReduction_Rt D hD, (hl κ le_rfl).2.2.1, levelReduction_coe]

theorem mem_span_wordOperator_perm_sub (D : CornerMonoidData X om Md Mu Mt Mv G PP j) (hD : D.IsCornerMonoidData ch la ac iom) (κ : ℕ)
    (w : List (LetterTuple X)) (hw : ∀ x : Mt.L κ, Mt.ModelWordOperator κ w x = (D.e.Bt κ x : Mt.A κ)) (x : Fin D.r → WittRingOfSource X om)
    (hx : x ∈ N0M D.Rt) :
    HzkBlvRedD_t D κ x ∈ Submodule.span (Wkk X om κ) {z | ∃ x' : Mt.A κ, Mt.ModelWordOperator κ w x' = x' ∧
        ∃ u u' : List (LetterTuple X), u.Perm u' ∧ z = Mt.ModelWordOperator κ u x' - Mt.ModelWordOperator κ u' x'} := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨B₁, B, B', B₂, y, rfl⟩ := hv
    obtain ⟨u1, hu1⟩ := levelFixedSubmodule_word D hD κ B₁
    obtain ⟨uB, huB⟩ := levelFixedSubmodule_word D hD κ B
    obtain ⟨uB', huB'⟩ := levelFixedSubmodule_word D hD κ B'
    obtain ⟨u2, hu2⟩ := levelFixedSubmodule_word D hD κ B₂
    apply Submodule.subset_span
    refine ⟨HzkBlvRedD_t D κ y, levelFixedSubmodule_fix D hD κ w hw y, u2 ++ (uB' ++ uB) ++ u1,
      u2 ++ (uB ++ uB') ++ u1, (List.perm_append_comm.append_left u2).append_right u1, ?_⟩
    have : (D.Rt B₁ * (D.Rt (B * B') - D.Rt (B' * B)) * D.Rt B₂).mulVec y =
        (D.Rt B₁).mulVec ((D.Rt B).mulVec ((D.Rt B').mulVec ((D.Rt B₂).mulVec y))) -
        (D.Rt B₁).mulVec ((D.Rt B').mulVec ((D.Rt B).mulVec ((D.Rt B₂).mulVec y))) := by
      simp only [map_mul, Matrix.mulVec_mulVec, mul_sub, sub_mul, Matrix.sub_mulVec, Matrix.mul_assoc]
    rw [this, map_sub]
    simp only [hu1, huB, huB', hu2, wordOperator_append, Module.End.mul_apply]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [levelReduction_smul]; exact Submodule.smul_mem _ _ ha

end

end Hzk
end G
end PadicSections
