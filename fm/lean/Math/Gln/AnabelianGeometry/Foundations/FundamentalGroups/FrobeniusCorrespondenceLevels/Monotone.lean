import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace LevelMonotonicity
open HE

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

theorem rootsField_mono {F : Type} [Field F] {b b' : ℕ} (h : b ≤ b') :
    rootsField F l b ≤ rootsField F l b' := by
  apply Subfield.closure_mono
  intro x hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul, hx, one_pow]

theorem adjRoots_mono {b b' : ℕ} (h : b ≤ b') : adjRoots (K := K) l b ≤ adjRoots (K := K) l b' := by
  apply IntermediateField.adjoin.mono
  intro x hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul, hx, one_pow]

theorem levelGroup_anti (hO : OmAx l D) {m' b m'' b' : ℕ} (hm : m' ≤ m'') (hb : b ≤ b') :
    GLa l D m'' b' ≤ GLa l D m' b := by
  unfold GLa
  apply IntermediateField.fixingSubgroup_antitone
  exact sup_le_sup (hO.2.2.2.2.2.2.1 hm) (adjRoots_mono l hb)

theorem Lf_le_Lf_of_le (hO : OmAx l D) {m' b m'' b' : ℕ} (hm : m' ≤ m'') (hb : b ≤ b') :
    LevelCompositumField l D m' b ≤ LevelCompositumField l D m'' b' := by
  unfold LevelCompositumField
  exact sup_le_sup (hO.2.1 hm) (rootsField_mono l hb)

theorem levelConstants_mono (hO : OmAx l D) {m' b m'' b' : ℕ} (hm : m' ≤ m'') (hb : b ≤ b') :
    LevelConstants p l D m' b ⊆ LevelConstants p l D m'' b' := fun c hc => ⟨Lf_le_Lf_of_le l D hO hm hb hc.1, hc.2⟩

theorem constantsFixingGroup_anti (e1 : D.Om → RatFuncZModClosure p) {k0 k1 : Set D.Om} (h : k0 ⊆ k1) :
    ConstantsFixingSubgroup₂ p D e1 k1 ≤ ConstantsFixingSubgroup₂ p D e1 k0 := by
  unfold ConstantsFixingSubgroup₂
  apply IntermediateField.fixingSubgroup_antitone
  exact IntermediateField.adjoin.mono _ _ _ (Set.image_mono h)

theorem partner_anti (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) {k0 k1 : Set D.Om} (h : k0 ⊆ k1)
    {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} {x : RatFuncZModGaloisGroup p}
    (hx : CPartner p D e1 t k1 g u n x) : CPartner p D e1 t k0 g u n x := by
  obtain ⟨hF, i, hti, hk, W, hW, c, hc, hv, j, hj, hjr, hje, hjc⟩ := hx
  exact ⟨hF, i, hti, fun z hz => hk z (h hz), W, hW, c, hc, hv, j, hj, hjr,
    fun z hz => hje z (h hz), hjc⟩

theorem partnerPairLimitSet_subset_of_le (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) {H H' : Subgroup (GK K)} {k0 k1 : Set D.Om}
    (hH : H' ≤ H) (hk : k0 ⊆ k1) : PartnerPairLimitSet p D e1 t H' k1 ⊆ PartnerPairLimitSet p D e1 t H k0 := by
  unfold PartnerPairLimitSet
  refine Set.iInter₂_mono fun S _ => closure_mono ?_
  rintro q ⟨h1, h2, u, hu, hS, n, hP⟩
  exact ⟨hH h1, constantsFixingGroup_anti p D e1 hk h2, u, hu, hS, n, partner_anti p D e1 t hk hP⟩

theorem partnerPairLimitSetOfLevel_anti (hO : OmAx l D) (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) {m' b m'' b' : ℕ}
    (hm : m' ≤ m'') (hb : b ≤ b') : PartnerPairLimitSetOfLevel p l D e1 t m'' b' ⊆ PartnerPairLimitSetOfLevel p l D e1 t m' b :=
  partnerPairLimitSet_subset_of_le p D e1 t (levelGroup_anti l D hO hm hb) (levelConstants_mono p l D hO hm hb)

end LevelMonotonicity
end G
end PadicSections

end
