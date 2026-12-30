import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount

namespace PadicSections
namespace K

open B V

def PicZeroTorsionStructure : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsCharZeroOrAlgOverFinite k → IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Nonempty (Pic0Tors k F N ≃+ (Fin (2 * g) → ZMod N))

theorem picZeroTorsionStructure_of_count (hC : PicTorsionCardCharZeroOrAlgOverFinite) (hS : TorsionStructureOfCard.{0}) : PicZeroTorsionStructure := by
  intro k F _ _ _ _ hsc hF g hg N hN hNk
  have e : ∀ M, NTorsionAddSubgroup (PicardZero k F) M = Pic0Tors k F M := fun M =>
    AddSubgroup.ext fun x => Iff.rfl
  obtain ⟨E⟩ := hS (PicardZero k F) N (2 * g) hN (fun M hM => by
    rw [e]
    obtain ⟨c, rfl⟩ := hM
    have hM0 : 1 ≤ M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h; simp at hN
      · exact h
    have hMk : (M : k) ≠ 0 := by
      intro h0; apply hNk; push_cast; rw [h0, zero_mul]
    exact hC k F hsc hF g hg M hM0 hMk)
  rw [e] at E
  exact ⟨E⟩

end K
end PadicSections
