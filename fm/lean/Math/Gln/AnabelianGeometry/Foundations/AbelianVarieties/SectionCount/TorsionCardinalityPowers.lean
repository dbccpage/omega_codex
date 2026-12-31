import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SectionCount.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaCardinalityPowerBound

open PadicSections.G.ThetaVarieties PadicSections.G.Statements₅

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem card_eq (T : ThetaVarietyData K Ω) (n : ℕ) : Nat.card (T.TorsionQuotient n) = T.Λ.relIndex (T.TorsionPreimageSubgroup n) := rfl

theorem lam_le (T : ThetaVarietyData K Ω) (n : ℕ) : T.Λ ≤ T.TorsionPreimageSubgroup n := fun y hy => by
  show n • y ∈ T.Λ
  exact T.Λ.nsmul_mem hy n

theorem card_one (T : ThetaVarietyData K Ω) : Nat.card (T.TorsionQuotient 1) = 1 := by
  rw [card_eq, AddSubgroup.relIndex_eq_one]
  intro y hy
  have : (1 : ℕ) • y ∈ T.Λ := hy
  simpa using this

def sm (T : ThetaVarietyData K Ω) (b : ℕ) : T.M →+ T.M where
  toFun x := b • x
  map_zero' := smul_zero b
  map_add' x y := smul_add b x y

theorem card_mul (T : ThetaVarietyData K Ω) (a b : ℕ) (hb : ∀ X : T.M, ∃ Y : T.M, b • Y - X ∈ T.Λ) :
    Nat.card (T.TorsionQuotient (a * b)) = Nat.card (T.TorsionQuotient b) * Nat.card (T.TorsionQuotient a) := by
  have e1 : T.TorsionPreimageSubgroup b = T.Λ.comap (sm T b) := by
    ext x; rfl
  have e2 : T.TorsionPreimageSubgroup (a * b) = (T.TorsionPreimageSubgroup a).comap (sm T b) := by
    ext x
    show (a * b) • x ∈ T.Λ ↔ a • (b • x) ∈ T.Λ
    rw [mul_smul]
  have hle : T.TorsionPreimageSubgroup b ≤ T.TorsionPreimageSubgroup (a * b) := by
    intro x hx
    show (a * b) • x ∈ T.Λ
    rw [mul_smul]
    exact T.Λ.nsmul_mem hx a
  have e3 : ((sm T b).range ⊓ T.TorsionPreimageSubgroup a) ⊔ T.Λ = T.TorsionPreimageSubgroup a := by
    apply le_antisymm
    · exact sup_le inf_le_right (lam_le T a)
    · intro x hx
      obtain ⟨Y, hY⟩ := hb x
      have hYa : b • Y ∈ T.TorsionPreimageSubgroup a := by
        have h1 : b • Y = (b • Y - x) + x := by abel
        rw [h1]
        exact (T.TorsionPreimageSubgroup a).add_mem (lam_le T a hY) hx
      refine AddSubgroup.mem_sup.2 ⟨b • Y, ⟨⟨Y, rfl⟩, hYa⟩, x - b • Y, ?_, by abel⟩
      have : x - b • Y = -(b • Y - x) := by abel
      rw [this]; exact T.Λ.neg_mem hY
  have hm := AddSubgroup.relIndex_mul_relIndex _ _ _ (lam_le T b) hle
  rw [card_eq, card_eq, card_eq, ← hm]
  congr 1
  rw [e1, AddSubgroup.relIndex_comap, e2, AddSubgroup.map_comap_eq, ← AddSubgroup.relIndex_sup_right, e3]

theorem pos_of (hDv : Dv) : SectionCountPositivity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT m hpm
  have := (hDv p K k Ω hp hUm h T hT m hpm).2.1
  have : Nonempty (T.TorsionQuotient m) := ⟨0⟩
  exact Nat.card_pos

theorem pow_of (hDv : Dv) : SectionCountPower := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT m hpm j
  induction j with
  | zero => simp only [pow_zero]; exact card_one T
  | succ j ih =>
    rw [pow_succ, card_mul T (m ^ j) m (hDv p K k Ω hp hUm h T hT m hpm).1, ih, pow_succ, mul_comm]

end PadicSections.G.ThetaCardinalityPowerBound
