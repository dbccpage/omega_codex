import Gln.GaussianModel.AllRanks.Chain.Valuation.Main
import Gln.GaussianModel.AllRanks.Chain.Linear

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n : ℕ} (c : Chain n) {t t' : ℝ} {x : Fin n → 𝔸} (M M' : ℕ) [NeZero M] [NeZero M']

def between (t t' : ℝ) : Measure (Fin n → 𝔸) := c.fwd.green (c.radius M t) (c.radius M t')

instance : IsFiniteMeasureOnCompacts (c.between M t t') := c.fwd.finiteOnCompacts ..

theorem radius_le_radius (l : t ≤ t') (h : t' ∈ c.times M) : c.radius M t ≤ c.radius M t' :=
  (c.strictMonoOn_radius M).monotoneOn (c.isLowerSet_times M l h) h l

theorem integral_between (l : t ≤ t') (h : t' ∈ c.times M) (φ : Test (Fin n) ℝ) : ∫ x, φ x ∂c.between M t t' = c.before M t' φ - c.before M t φ := by
  rw [c.before_eq_upto M h, c.before_eq_upto M (c.isLowerSet_times M l h), c.upto_sub (c.radius_le_radius M l h), between]

theorem between_zeroAtom (l : t ≤ t') (h : t' ∈ c.times M) : (c.between M t t').real (zeroAtom n M) = t' - t := by
  rw [between, ← c.time_sub M (c.atomic_radius h) (c.radius_le_radius M l h), c.time_radius h, c.time_radius (c.isLowerSet_times M l h)]

theorem eq_of_before (h : t ∈ c.times M) (h' : t' ∈ c.times M) (e : ∀ φ, c.before M t φ = c.before M t' φ) : t = t' := by
  wlog l : t ≤ t' generalizing t t'
  · exact (this h' h (fun φ => (e φ).symm) (le_of_not_ge l)).symm
  have : c.between M t t' = 0 := Integrates.ext (c.fwd.integrates _ _) (fun _ => integrable_zero_measure) fun φ => by
    rw [c.integral_between M l h', e]; simp
  simpa [this, eq_sub_iff_add_eq] using c.between_zeroAtom M l h'

variable [HasField n]

omit [NeZero M] in
theorem shift_one (ht : t ∈ c.times M) : c.shift M 1 t = t := by rw [shift, map_one, one_smul, c.time_radius ht]

namespace IsFixed

variable {c} (h : c.IsFixed)

omit [HasField n] [NeZero M] in
theorem atomic_smul (g : GL (Fin n) 𝔸) (ht : t ∈ c.times M) : (g • c).Atomic (c.radius M t) := (c.carries_smul g).atomic.2 (c.atomic_radius ht)

include h

theorem same (a) : Same (multGL n a • c) c := ⟨h.G_multGL a⟩

theorem shift_mem (a) (ht : t ∈ c.times M) : c.shift M a t ∈ c.times M := ((h.same a).times M).le ((atomic_smul M _ ht).time_mem M)

theorem strictMonoOn_shift (a) : StrictMonoOn (c.shift M a) (c.times M) :=
  have _ := h; ((multGL n a • c).timed M).mono.comp (c.strictMonoOn_radius M) fun _ => atomic_smul M _

theorem mem_group_shift (a) (ht : t ∈ c.times M) : (multGL n a).1 *ᵥ x ∈ c.group M (c.shift M a t) ↔ x ∈ c.group M t := by
  rw [c.group_of_mem ht, ← (h.same a).group M, shift, (atomic_smul M _ ht).group_time M]; exact (c.carries_smul _).mem_stab_iff

theorem before_shift (a) (ht : t ∈ c.times M) (φ) : c.before M t ((multGL n a)⁻¹ • φ) = c.before M (c.shift M a t) φ + φ 0 * c.fieldAnomaly a := by
  have A := atomic_smul M (multGL n a) ht
  rw [c.before_eq_upto M ht, ← (h.same a).before M, shift, before_eq_upto _ M (A.time_mem M), A.radius_time M]
  exact eq_add_of_sub_eq ((c.carries_smul _).upto_eq _ φ).symm

theorem shift_mul (a b) (ht : t ∈ c.times M) : c.shift M (a * b) t = c.shift M a (c.shift M b t) := by
  have B := h.shift_mem M b ht
  refine c.eq_of_before M (h.shift_mem M _ ht) (h.shift_mem M _ B) fun φ => ?_
  have e := h.before_shift M (a * b) ht φ
  rw [map_mul, _root_.mul_inv_rev, mul_smul, h.before_shift M b ht, h.before_shift M a B, h.fieldAnomaly_mul, Test.act_apply, mulVec_zero] at e
  linarith

theorem shift_inv (a) (ht : t ∈ c.times M) : c.shift M a⁻¹ (c.shift M a t) = t := by rw [← h.shift_mul M _ _ ht, inv_mul_cancel, c.shift_one M ht]

theorem shift_timeChange (a) (ht : t ∈ c.times M) : c.shift M' a (c.modulusChangeTime M M' t) = c.modulusChangeTime M M' (c.shift M a t) := by
  have A := h.shift_mem M a ht
  have B := c.timeChange_mem_times M M' ht
  refine c.eq_of_before M' (h.shift_mem M' a B) (c.timeChange_mem_times M M' A) fun φ => add_right_cancel (b := φ 0 * c.fieldAnomaly a) ?_
  rw [c.before_timeChange M M' A, ← h.before_shift M' a B, ← h.before_shift M a ht, c.before_timeChange M M' ht]

theorem shift_le_shift (a) (l : t ≤ t') (ht : t' ∈ c.times M) : c.shift M a t ≤ c.shift M a t' :=
  (h.strictMonoOn_shift M a).monotoneOn (c.isLowerSet_times M l ht) ht l

theorem map_between (a) (l : t ≤ t') (ht : t' ∈ c.times M) :
    (c.between M t t').map ((multGL n a).1 *ᵥ ·) = c.between M (c.shift M a t) (c.shift M a t') :=
  Integrates.ext ((c.fwd.integrates _ _).map_mulVec _) (c.fwd.integrates _ _) fun φ => by
    rw [integral_map_mulVec, c.integral_between M l ht, c.integral_between M (h.shift_le_shift M a l ht) (h.shift_mem M a ht),
      h.before_shift M a ht, h.before_shift M a (c.isLowerSet_times M l ht), add_sub_add_right_eq_sub]

theorem mult_mem_core (a) (m : x ∈ c.core) : multIn n 𝔸 a *ᵥ x ∈ c.core := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  simpa only [(h.same _).core, val_multGL, Units.val_mk0] using (c.carries_smul (multGL n (.mk0 a z))).mem_core.2 m

end IsFixed

end Grand.Chain
