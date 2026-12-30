import Gln.GaussianModel.AllRanks.Chain.Field.Permutation
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections

noncomputable section

namespace Grand.Chain.Period

open MeasureTheory Filter Topology NumberField 𝔸 Set
open Matrix hiding vec

variable {n : ℕ} [HasField n] {c : Chain n} {r t t' : ℝ} {x : Fin n → 𝔸} {a : (Fld n)ˣ} (M : ℕ)

theorem mul_mulVec (a b : Fld n) (x) : multIn n 𝔸 (a * b) *ᵥ x = multIn n 𝔸 a *ᵥ multIn n 𝔸 b *ᵥ x := by rw [map_mul, mulVec_mulVec]

variable (n) in
def seed : AddSubgroup (Fin n → 𝔸) where
  carrier := {x | ∀ a : 𝓞 (Fld n), multIn n 𝔸 a *ᵥ x ∈ box 0 M}
  zero_mem' _ := by simp [mem_box_zero]
  add_mem' h k a := by
    have h := mem_box_zero.1 (h a); have k := mem_box_zero.1 (k a)
    rw [mem_box_zero, mulVec_add, map_add, map_add, h.1, k.1]; exact ⟨add_zero _, add_mem h.2 k.2⟩
  neg_mem' h a := by simpa only [mem_box_zero, mulVec_neg, map_neg, neg_eq_zero, neg_mem_iff] using h a

theorem seed_subset : (seed n M : Set (Fin n → 𝔸)) ⊆ box 0 M := fun _ h => by simpa using h 1

theorem isCompact_seed : IsCompact (seed n M : Set (Fin n → 𝔸)) := (isCompact_box 0 M).of_isClosed_subset (by
  change IsClosed {x | ∀ a : 𝓞 (Fld n), multIn n 𝔸 a *ᵥ x ∈ box 0 M}
  rw [ofPred_forall]; exact isClosed_iInter fun a => (isCompact_box 0 M).isClosed.preimage (continuous_mulVec _)) (seed_subset M)

theorem mult_mem_seed {a : Fld n} (i : IsIntegral ℤ a) (m : x ∈ seed n M) : multIn n 𝔸 a *ᵥ x ∈ seed n M := fun b => by
  obtain ⟨a, rfl⟩ : ∃ b : 𝓞 (Fld n), ↑b = a := ⟨⟨a, i⟩, rfl⟩
  simpa only [map_mul, mulVec_mulVec] using m (b * a)

theorem box_subset : box 0 (latticeDenominator n * M) ⊆ (seed n M : Set (Fin n → 𝔸)) := fun x m a => by
  rw [mem_box_zero] at m ⊢
  rw [real_mulVec, finite_mulVec, m.1, ← inv_mul_cancel_left₀ (NeZero.ne (latticeDenominator n : ℚ)) M]
  refine ⟨map_zero _, mulVec_mem_lattice (fun i j => ?_) m.2⟩
  rw [map_apply, multIn_apply]
  exact algebraMap_mem_multiples.2 ((latticeDenominator_mult (RingOfIntegers.isIntegral_coe a) i j).imp fun k e => by rw [e, inv_mul_cancel_left₀ (NeZero.ne _)])

variable (c) in
def elapsedTime (t t' : ℝ) : ℝ := (c.between M t t').real (seed n M)

variable [NeZero M]

theorem elapsedTime_add (k : r ≤ t) (l : t ≤ t') (ht : t' ∈ c.times M) : elapsedTime c M r t + elapsedTime c M t t' = elapsedTime c M r t' := by
  simp only [elapsedTime, between]
  rw [← c.fwd.add (c.radius_le_radius M k (c.isLowerSet_times M l ht)) (c.radius_le_radius M l ht),
    measureReal_add_apply (isCompact_seed M).measure_ne_top (isCompact_seed M).measure_ne_top]

theorem dwell_pos (s : c.z = 0) (l : t < t') (ht : t' ∈ c.times M) : 0 < elapsedTime c M t t' :=
  ENNReal.toReal_pos (mt (measure_mono_null (box_subset M)) ((c.beginsSharp s).box_ne_zero (c.atomic_radius ht)
    (c.strictMonoOn_radius M (c.isLowerSet_times M l.le ht) ht l) (mul_ne_zero (NeZero.ne _) (NeZero.ne _)))) (isCompact_seed M).measure_ne_top

theorem dwell_le (s : c.z = 0) (l : t ≤ t') (ht : t' ∈ c.times M) : elapsedTime c M t t' ≤ t' - t := by
  have := (c.beginsSharp s).time_sub M (c.atomic_radius ht) (c.radius_le_radius M l ht)
  rw [c.time_radius ht, c.time_radius (c.isLowerSet_times M l ht)] at this
  exact (measureReal_mono (seed_subset M) (isCompact_box ..).measure_ne_top).trans this.ge

variable (h : c.IsFixed)

def ring (ht : t ∈ c.times M) : ValuationSubring (Fld n) where
  carrier := {a | ∀ x ∈ c.group M t, multIn n 𝔸 a *ᵥ x ∈ c.group M t}
  zero_mem' _ _ := by simp
  one_mem' _ m := by simpa
  add_mem' a b x m := by rw [map_add, add_mulVec]; exact add_mem (a x m) (b x m)
  mul_mem' a b x m := by rw [mul_mulVec]; exact a _ (b x m)
  neg_mem' a x m := by rw [map_neg, neg_mulVec]; exact neg_mem (a x m)
  mem_or_inv_mem' a := by
    obtain rfl | z := eq_or_ne a 0
    · exact .inl fun _ _ => by simp
    have e (x) := h.mem_group_shift (x := x) M (.mk0 a z) ht
    simp only [val_multGL, Units.val_mk0] at e
    refine (le_total _ t).imp (fun l x m => c.group_mono M l ((e x).2 m)) fun l x m => (e _).1 (c.group_mono M l ?_)
    rwa [← mul_mulVec, mul_inv_cancel₀ z, map_one, one_mulVec]

theorem int_mem_ring (ht : t ∈ c.times M) {a : Fld n} (i : IsIntegral ℤ a) : a ∈ ring M h ht := by
  obtain ⟨b, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ring M h ht) (K := Fld n)).1 i.tower_top
  exact b.2

theorem mem_ring_iff (ht : t ∈ c.times M) : a.1 ∈ ring M h ht ↔ c.group M (c.shift M a t) ≤ c.group M t := by
  rw [SetLike.le_def, (mulEquiv (multGL n a)).surjective.forall]
  exact forall_congr' fun x => imp_congr (h.mem_group_shift M a ht).symm (by rw [← val_multGL]; rfl)

theorem inv_mem_ring_iff (ht : t ∈ c.times M) : a⁻¹.1 ∈ ring M h ht ↔ c.group M t ≤ c.group M (c.shift M a t) :=
  forall₂_congr fun x _ => by rw [← h.mem_group_shift M a ht, val_multGL, ← mul_mulVec, a.mul_inv, map_one, one_mulVec]

variable (s : c.z = 0)
include h s

theorem elapsedTime_le_shift (l : t ≤ t') (ht : t' ∈ c.times M) (k : ∀ x ∈ c.group M t', x ∈ seed n M → multIn n 𝔸 a *ᵥ x ∈ seed n M) :
    elapsedTime c M t t' ≤ elapsedTime c M (c.shift M a t) (c.shift M a t') := by
  refine ENNReal.toReal_mono (isCompact_seed M).measure_ne_top ?_
  rw [← h.map_between M a l ht, Measure.map_apply (continuous_mulVec _).measurable (isCompact_seed M).measurableSet, val_multGL]
  exact measure_mono_ae (((c.beginsSharp s).ae_mem (c.atomic_radius ht) _).mono fun x m => k x (c.group_of_mem ht ▸ m))

theorem elapsedTime_le_sub (l : t ≤ t') (ht : t' ∈ c.times M) (k : ∀ x ∈ c.group M t', x ∈ seed n M → multIn n 𝔸 a *ᵥ x ∈ seed n M) :
    elapsedTime c M t t' ≤ c.shift M a t' - c.shift M a t :=
  (elapsedTime_le_shift M h s l ht k).trans (dwell_le M s (h.shift_le_shift M a l ht) (h.shift_mem M a ht))

theorem shift_le_of_seed (ht : t ∈ c.times M) (m : a.1 ∈ ring M h ht)
    (k : ∀ i : ℕ, ∀ x ∈ c.group M t, x ∈ seed n M → multIn n 𝔸 (a ^ i).1 *ᵥ x ∈ seed n M) : c.shift M a t ≤ t := le_of_not_gt fun l => by
  have A := h.shift_mem M a ht
  have g (i : ℕ) : t + i * elapsedTime c M t (c.shift M a t) ≤ c.shift M (a ^ i) t := by
    induction i with
    | zero => simp [c.shift_one M ht]
    | succ i ih =>
      have := elapsedTime_le_sub M h s l.le A fun x o => k i x ((mem_ring_iff M h ht).1 m o)
      rw [pow_succ, h.shift_mul M _ _ ht]; push_cast; linarith
  have all (r) : r ∈ c.times M ∧ c.group M r ≤ c.group M t := by
    obtain ⟨i, o⟩ := Archimedean.arch (r - t) (dwell_pos M s l A)
    have o : r ≤ c.shift M (a ^ i) t := by rw [nsmul_eq_mul] at o; linarith [g i]
    exact ⟨c.isLowerSet_times M o (h.shift_mem M _ ht), (c.group_mono M o).trans ((mem_ring_iff M h ht).1 (pow_mem m i))⟩
  have d := (c.dense_iUnion_group M s (eq_univ_of_forall fun r => (all r).1)).mono (iUnion_subset fun r => SetLike.coe_subset_coe.2 (all r).2)
  exact (c.lineless_group ht).no_line ((hasRealLine_top c.dim_ne_zero).mono fun x _ => (c.isClosed_group M t).closure_subset (d x))

theorem shift_le (ht : t ∈ c.times M) (i : IsIntegral ℤ a.1) : c.shift M a t ≤ t :=
  shift_le_of_seed M h s ht (int_mem_ring M h ht i) fun k _ _ => mult_mem_seed M (i.pow k)

theorem shift_eq_of_inv_mem (ht : t ∈ c.times M) (i : IsIntegral ℤ a.1) (m : a⁻¹.1 ∈ ring M h ht) : c.shift M a t = t := by
  refine (shift_le M h s ht i).eq_of_not_lt fun l => ?_
  have g (k : ℕ) : c.shift M (a ^ k) t ≤ t - k * elapsedTime c M (c.shift M a t) t := by
    induction k with
    | zero => simp [c.shift_one M ht]
    | succ k ih =>
      have := elapsedTime_le_sub (a := a ^ k) M h s l.le ht fun _ _ => mult_mem_seed M (i.pow k)
      rw [pow_succ, h.shift_mul M _ _ ht]; push_cast; linarith
  have all (r) : c.group M t ≤ c.group M r := by
    obtain ⟨k, o⟩ := Archimedean.arch (t - r) (dwell_pos M s l ht)
    exact ((inv_mem_ring_iff (a := a ^ k) M h ht).1 (pow_mem m k)).trans (c.group_mono M (by rw [nsmul_eq_mul] at o; linarith [g k]))
  have z {x} (o : x ∈ c.group M t) : x = 0 := c.eq_zero_of_mem_stab fun r =>
    c.stab_mono (min_le_left r _) ((((c.atomic_radius ht).mono (min_le_right r _)).group_time M).le (all _ o))
  have := h.strictMonoOn_shift M a⁻¹ (h.shift_mem M a ht) ht l
  rw [h.shift_inv M a ht] at this
  exact this.not_ge (shift_le_of_seed M h s ht m fun k x o _ => by rw [z o, mulVec_zero]; exact zero_mem _)

theorem shift_eq_of_le (l : t ≤ t') (ht : t' ∈ c.times M) (i : IsIntegral ℤ a.1) (e : c.shift M a t = t) : c.shift M a t' = t' := by
  refine (shift_le M h s ht i).eq_of_not_lt fun g => ?_
  have k := elapsedTime_le_shift (a := a) M h s l ht fun _ _ => mult_mem_seed M i
  have := elapsedTime_add M (h.shift_le_shift M a l ht) g.le ht
  rw [e] at k this; linarith [dwell_pos M s g ht]

theorem mem_seed_of_mult (ht : t ∈ c.times M) (i : IsIntegral ℤ a.1) (e : c.shift M a t = t) (m : x ∈ c.group M t)
    (o : multIn n 𝔸 a *ᵥ x ∈ seed n M) : x ∈ seed n M := by
  obtain ⟨r, l, R⟩ := ((c.isOpen_times M).eventually_mem ht).exists_gt
  have K := isCompact_seed (n := n) M
  have u : c.between M t r ((multIn n 𝔸 a *ᵥ ·) ⁻¹' seed n M) = c.between M t r (seed n M) := by
    rw [← Measure.map_apply (continuous_mulVec _).measurable K.measurableSet, ← val_multGL, h.map_between M a l.le R, e, shift_eq_of_le M h s l.le R i e]
  have v : c.between M t r ((x + ·) ⁻¹' seed n M) = c.between M t r (seed n M) := by
    rw [← Measure.map_apply (by fun_prop) K.measurableSet, between, (c.group_of_mem ht).le m _ _ le_rfl]
  obtain ⟨y, p, q⟩ := nonempty_inter_of_measure_lt_add (c.between M t r) (s := (x + ·) ⁻¹' seed n M) (u := (multIn n 𝔸 a *ᵥ ·) ⁻¹' seed n M) K.measurableSet
    (fun y p => ((seed n M).add_mem_cancel_left o).1 (mulVec_add (multIn n 𝔸 a) x y ▸ mult_mem_seed M i p)) (fun _ => mult_mem_seed M i)
    (by rw [u, v]; exact ENNReal.lt_add_right K.measure_ne_top (ENNReal.toReal_pos_iff.1 (dwell_pos M s l R)).1.ne')
  exact ((seed n M).add_mem_cancel_right q).1 p

theorem shift_eq_self (ht : t ∈ c.times M) (i : IsIntegral ℤ a.1) (e : c.shift M a t = t) (hr : r ∈ c.times M) : c.shift M a r = r := by
  obtain l | l := le_total t r
  · exact shift_eq_of_le M h s l hr i e
  refine (shift_le M h s hr i).eq_of_not_lt fun g => ?_
  have k := elapsedTime_le_shift (a := a⁻¹) M h s (g.le.trans l) ht fun x m o => mem_seed_of_mult M h s ht i e
    ((inv_mem_ring_iff M h ht).2 (by rw [e]) x m) (by rwa [← mul_mulVec, a.mul_inv, map_one, one_mulVec])
  have f := h.shift_inv M a ht
  rw [e] at f; rw [f, h.shift_inv M a hr] at k
  linarith [dwell_pos M s g hr, elapsedTime_add M g.le l ht]

end Grand.Chain.Period
