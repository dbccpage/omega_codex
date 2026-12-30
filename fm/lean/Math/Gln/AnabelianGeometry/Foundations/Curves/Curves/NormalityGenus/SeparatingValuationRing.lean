import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.NormalityGenus.FractionField

noncomputable section

namespace PadicSections
namespace V

theorem exists_valuationSubring_notMem_of_notMem_adjoin {K F : Type*} [Field K] [Field F] [Algebra K F] {m : ℕ}
    {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K} {x : F} {om : Fin (m + 1) → F}
    (hrel : SatisfiesMulTable (algebraMap K F) c x om) (hi : LinearIndependent K (TableMonomial x om))
    (hg : IntermediateField.adjoin K (insert x (Set.range om)) = ⊤)
    [IsIntegrallyClosed (MulTableRing K m c)]
    {f : F} (hf : f ∉ Algebra.adjoin K (insert x (Set.range om))) :
    ∃ V : ValuationSubring F, (∀ y ∈ Algebra.adjoin K (insert x (Set.range om)), y ∈ V) ∧ f ∉ V := by
  have := isIntegrallyClosed_adjoin_of_mulTableRing c hrel hi
  have := isFractionRing_adjoin_of_adjoin_eq_top₂ hg
  have h1 : IsIntegrallyClosedIn (Algebra.adjoin K (insert x (Set.range om))) F :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn F).1 ‹_›
  have : IsIntegrallyClosedIn (Algebra.adjoin K (insert x (Set.range om))).toSubring F :=
    inferInstanceAs (IsIntegrallyClosedIn (Algebra.adjoin K (insert x (Set.range om))) F)
  obtain ⟨V, hle, hfV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (Algebra.adjoin K (insert x (Set.range om))).toSubring) hf
  exact ⟨V, fun y hy => hle hy, hfV⟩

end V
end PadicSections
