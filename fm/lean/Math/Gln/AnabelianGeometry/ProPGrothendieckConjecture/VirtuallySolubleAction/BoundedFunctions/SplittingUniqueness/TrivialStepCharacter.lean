import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR
def TrivialStepCharacterConstant : Prop := ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ U => HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun ψ : Pt p U => ∀ S' S, IsSimpleStep₃ N ψ S' S → yk N ψ S ≤ S' → ∀ l, Continuous l → Kw N ψ S' S l
theorem not_r2_of_kw {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} (U₁ : Subgroup Q) {N : Set (U → U)} {ψ : Pt p U} {S' S} (h : ∀ l, Continuous l → Kw N ψ S' S l) : ¬ R2' U₁ N ψ S' S :=
  fun ⟨_, _, a, b, c⟩ => one_ne_zero (c 1 0 (h _ (((a.1.const_smul _).add (b.1.const_smul _)).comp continuous_subtype_val))).1
end ProPGrothendieck.VirtuallySolubleAction
