import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Selection.CompactVectors
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Selection.CompactFamilies

open Set

namespace ExactProducts

variable {K : Type} [Field K] [NumberField K]

theorem isCompact_coord_good : IsCompact (Family.coord '' {X : Family K | X.Good}) :=
  have := Family.compactSpace (K := K)
  Family.isClosed_good.isCompact.image Family.continuous_coord

theorem convex_coord_good : Convex ℝ (Family.coord '' {X : Family K | X.Good}) := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ a b ha hb hab
  exact ⟨_, Family.Good.mix ha hb hab hX hY, funext (X.coord_mix Y ha hb hab)⟩

theorem Repair.exists_good_le (repair : Repair K) {X₀ : Family K} (tame : X₀.Tame) :
    ∃ Y : Family K, Y.Good ∧ Y.coord ≤ X₀.coord := by
  obtain ⟨_, ⟨Y, hY, rfl⟩, le⟩ := exists_le_of_forall_sum_le isCompact_coord_good convex_coord_good
    (x := X₀.coord) fun s c hc => (repair X₀ tame s c hc).elim fun Y h => ⟨_, ⟨Y, h.1, rfl⟩, h.2⟩
  exact ⟨Y, hY, le⟩

theorem exists_rigid (repair : Repair K) (X₀ : Family K) (good : X₀.Good) :
    ∃ X : Family K, X.Good ∧ nu X₀.J ≤ nu X.J ∧ X.Rigid := by
  obtain ⟨_, ⟨X, hX, rfl⟩, min, extreme⟩ :=
    exists_lower_extreme isCompact_coord_good ⟨_, X₀, good, rfl⟩ Coord.nu
  refine ⟨X, hX, neg_le_neg_iff.1 (min _ ⟨X₀, good, rfl⟩), fun t ht X' X'' h' h'' split => ?_⟩
  obtain ⟨Y', hY', le'⟩ := repair.exists_good_le h'
  obtain ⟨Y'', hY'', le''⟩ := repair.exists_good_le h''
  have ht' : 0 < 1 - t := sub_pos.2 ht.2
  have mean (τ) : t * Y'.coord τ + (1 - t) * Y''.coord τ ≤ X.coord τ :=
    (add_le_add (mul_le_mul_of_nonneg_left (le' τ) ht.1.le)
      (mul_le_mul_of_nonneg_left (le'' τ) ht'.le)).trans (split τ)
  rw [extreme _ ⟨Y', hY', rfl⟩ _ ⟨Y'', hY'', rfl⟩ t (1 - t) ht.1 ht' (by ring) mean] at le'
  rw [extreme _ ⟨Y'', hY'', rfl⟩ _ ⟨Y', hY', rfl⟩ (1 - t) t ht' ht.1 (by ring)
    fun τ => (add_comm _ _).trans_le (mean τ)] at le''
  refine ⟨le_antisymm (fun τ => le_of_mul_le_mul_left ?_ ht.1) le',
    le_antisymm (fun τ => le_of_mul_le_mul_left ?_ ht') le''⟩
  · linarith [split τ, mul_le_mul_of_nonneg_left (le'' τ) ht'.le]
  · linarith [split τ, mul_le_mul_of_nonneg_left (le' τ) ht.1.le]

end ExactProducts
