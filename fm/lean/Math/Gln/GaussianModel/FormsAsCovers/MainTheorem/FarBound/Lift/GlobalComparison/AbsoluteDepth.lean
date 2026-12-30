import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.WordEstimatesWithRates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.DeepLatticeFilter

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Words.Lat
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety
open scoped ENNReal NNReal

variable {K Φ : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Λ : Degrees K Φ} {A : Subring Φ} {P : Lat Λ} {e p : ℝ≥0}

variable (Λ A) in
def Spans (θ : ℝ≥0) (c : ℕ) : Prop := ∀ ⦃R N : Type⦄ [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (φ : Φ →+* Module.End R N) (Z),
  G (times φ A Z) ⊥ ≤ (1 + θ) * G (times φ (Λ.sec c) Z) ⊥

variable (A P e) in
def HasRoom : Prop := ∃ (θ m ν : ℝ≥0) (c : ℕ), Spans Λ A θ c ∧ length P.V (P.row 0) ⊥ ≤ m ∧ length P.V (P.row c) (P.row 0) ≤ ν ∧ θ * m + (1 + θ) * ν ≤ e

variable (A P e p) in
structure Roomy : Prop where
  wide : HasRoom A P e
  pure : length P.V (P.hi ⊓ P.span A P.lo) P.lo ≤ p

theorem length_pair (t : Λ.IsTame A) (P : Lat Λ) :
    length _ (P.pair t).hi (P.pair t).lo + length _ (P.hi ⊓ P.span A P.lo) P.lo = length _ P.hi P.lo + length _ (P.span A P.hi) (P.hi ⊔ P.span A P.lo) := by
  have a := (length P.V).sup_left P.hi (P.span A P.hi) (P.span A P.lo)
  have b := (length P.V).inf_right P.hi (P.span A P.lo) P.lo
  rw [sup_eq_right.2 le_word] at a
  rw [inf_eq_right.2 (show P.lo ≤ P.span A P.lo from le_word)] at b
  rw [b, add_right_comm, ← a]; rfl

theorem loss_move (t : Λ.IsTame A) (J) : letI Q := P.move J
    length Q.V (Q.hi ⊓ Q.span A Q.lo) Q.lo ≤ length P.V (P.hi ⊓ P.span A P.lo) P.lo + length Q.V (Q.span A Q.hi) (Q.hi ⊔ Q.span A Q.lo) := by
  have eq := length_pair t
  have same := congrFun (P.type_move (G := Empty) (J := J) (x := 0) (w := 0) t Set.countable_empty nofun nofun nofun nofun) (.image 1)
  rw [Ops.type_one, Ops.type_one] at same
  replace same : length _ (P.pair t).hi (P.pair t).lo = length _ ((P.move J).pair t).hi ((P.move J).pair t).lo :=
    (ENNReal.toReal_eq_toReal_iff' (Pair.finite _) (Pair.finite _)).1 same
  refine ENNReal.le_of_add_le_add_left (a := length _ (P.pair t).hi (P.pair t).lo) (Pair.finite _) ?_
  rw [← add_assoc, eq, same, eq (P.move J)]
  exact add_le_add_left le_self_add _

theorem HasRoom.row (h : HasRoom A P e) {Z} (z : P.Between Z) : length P.V (P.span A (P.row 0 ⊓ Z)) (P.row 0 ⊓ Z) ≤ e := by
  obtain ⟨θ, m, ν, c, tame, size, narrow, le⟩ := h
  have fin := ((length P.V).mono_left (inf_le_left (b := Z))).trans size
  refine le_trans (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.coe_ne_top fin) ?_) (ENNReal.coe_le_coe.2 le)
  rw [(length P.V).add_of_le le_word bot_le, word, Gauge.closure_left]
  grw [tame (length P.V) P.φ, (length P.V).mono_left (show times P.φ (Λ.sec c) (P.row 0 ⊓ Z) ≤ P.row c ⊓ Z from times_le.2 fun _ s _ i => ⟨by simpa using P.keeps s i.1, z.stable s _ i.2⟩),
    Wide.length_row_inf, narrow]
  push_cast
  grw [← fin]; exact le_of_eq (by ring)

theorem HasRoom.coker (h : HasRoom A P e) {Z} (z : P.Between Z) : length P.V (P.span A Z) (Z ⊔ P.span A P.lo) ≤ e := by
  have zero := P.span_sup A (P.row 0 ⊓ Z) P.lo
  rw [← P.span_eq_of_null (sup_le inf_le_right z.lo) z.null] at zero
  grw [Gauge.triangle _ _ (P.span A (P.row 0 ⊓ Z) ⊔ P.span A P.lo), zero, zero_add, Gauge.sup_sup, Gauge.self, add_zero, Gauge.anti_right _ (inf_le_right (a := P.row 0)), h.row z]

namespace Roomy
variable (h : Roomy A P e p) {Z : Submodule P.V.R P.N} (z : P.Between Z)
include h

theorem fills : Wide.Fills A P (max e p) := ⟨fun _ z => (h.1.row z).trans (by simp), h.2.trans (by simp)⟩

theorem move (t : Λ.IsTame A) (J) : Roomy A (P.move J) e (p + e) := ⟨h.1, (loss_move t J).trans (add_le_add h.2 (HasRoom.coker (P := P.move J) h.1 (between_hi _)))⟩

theorem quot : Roomy A z.quot e (p + e) := ⟨h.1, by
  change length P.V (P.hi ⊓ P.span A Z) Z ≤ p + e
  rw [add_comm]
  refine ((length P.V).triangle _ (P.hi ⊓ (Z ⊔ P.span A P.lo)) _).trans (add_le_add (le_trans ?_ (h.1.coker z)) (le_trans ?_ h.2))
  · rw [inf_comm P.hi (Z ⊔ _), (length P.V).inf_right, Gauge.eq_zero _ (inf_le_left.trans inf_le_left), add_zero]; exact Gauge.mono_left _ inf_le_right
  rw [inf_comm, sup_inf_assoc_of_le _ z.hi, inf_comm]
  exact (Gauge.sup_le_add ..).trans (by simpa using Gauge.anti_right _ z.lo)⟩

theorem sub : Roomy A z.sub e p := by
  obtain ⟨θ, m, ν, c, tame, size, narrow, le⟩ := h.1
  refine ⟨⟨θ, m, ν, c, tame, (Gauge.mono_left _ inf_le_left).trans size, le_trans ?_ narrow, le⟩,
    (Gauge.mono_left _ (inf_le_inf_right _ (iSup_mono fun _ => inf_le_left))).trans h.2⟩
  change length P.V (P.row c ⊓ Z) (P.row 0 ⊓ Z) ≤ _
  rw [(length P.V).inf_right, Gauge.eq_zero _ (inf_le_left.trans inf_le_right), add_zero]; exact Gauge.mono_left _ inf_le_left

end Roomy
end FormsAsCovers.Summit.Far.Words.Lat
