import Gln.GaussianModel.AllRanks.Chain.TimeIntegrals

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n d : ℕ} (c : Chain n) {c' : Chain n} {g : GL (Fin n) 𝔸} {σ : ℝ ≃o ℝ} {a b s t : ℝ} {x : Fin n → 𝔸} (M : ℕ) {M' : ℕ} [NeZero M] [NeZero M']

theorem time_sub (B : c.Atomic b) (l : a ≤ b) : c.time M b - c.time M a = (c.fwd.green a b).real (zeroAtom n M) := by
  obtain h | ⟨_, k, -, ρ, h⟩ := c.sharp_or_blurred
  · rw [h.time_sub M B l, h.measure_zeroAtom M B (h.ae_mem B a)]
  obtain ⟨a, rfl⟩ := h.atomic_iff.1 (B.mono l)
  obtain ⟨b, rfl⟩ := h.atomic_iff.1 B
  rw [h.mono.le_iff_le] at l
  simp [h.time_eq, Measure.real, h.green_apply l (SmoothedBallAction.isClosed_zeroAtom M).measurableSet, l,
    fun r => SmoothedBallAction.measure_zeroAtom (k.flow r) (smul_ne_zero (Real.exp_ne_zero _) h.ne_zero) M]

namespace Carries

variable {c M} (h : c.Carries c' g σ) (z : (g.1 *ᵥ ·) ⁻¹' zeroAtom n M' = zeroAtom n M)
include h z

theorem time_eq (S : c.Atomic s) : c'.time M' (σ s) + c.G (g⁻¹ • origin n) = c.time M s := by
  have := ((((c'.timed M').tendsto.comp σ.tendsto_atBot).sub (c.timed M).tendsto).add
    (c.tendsto_upto_atBot (φ := g⁻¹ • origin n - origin n) (by simp))).add_const (c.time M s)
  rw [sub_zero, zero_add, zero_add] at this
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds this ((eventually_le_atBot s).mono fun a l => ?_)
  have e := c'.time_sub M' (h.atomic.2 S) (σ.monotone l)
  rw [← h, map_measureReal_apply (continuous_mulVec _).measurable (SmoothedBallAction.isClosed_zeroAtom M').measurableSet, z, ← c.time_sub M S l] at e
  simp only [Function.comp_apply, h.upto_eq, origin_zero, map_sub]; linarith

theorem mem_times : t ∈ c'.times M' ↔ t + c.G (g⁻¹ • origin n) ∈ c.times M :=
  σ.surjective.exists.trans <| exists_congr fun _ => (and_congr_left' h.atomic).trans <| and_congr_right fun S => by rw [← h.time_eq z S, add_left_inj]

theorem mass_eq (t φ) : c'.mass M' t φ = c.mass M (t + c.G (g⁻¹ • origin n)) (g⁻¹ • φ) := by
  by_cases m : t ∈ c'.times M'; swap
  · rw [c'.mass_of_notMem M' m, c.mass_of_notMem M (mt (h.mem_times z).2 m)]
  obtain ⟨s, S', rfl⟩ := σ.surjective.exists.1 (c'.exists_time m)
  have S := h.atomic.1 S'
  rw [h.time_eq z S]
  refine tendsto_nhds_unique_of_eventuallyEq ((S'.regular M' φ).comp (σ.continuous.continuousWithinAt.tendsto_nhdsWithin σ.strictMono.mapsTo_Ioi)) (S.regular M _)
    (eventually_nhdsWithin_of_eventually_nhds (S.eventually.mono fun r R => ?_))
  simp only [Function.comp_apply, h.upto_eq, ← h.time_eq z S, ← h.time_eq z R, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]

theorem mem_group : g.1 *ᵥ x ∈ c'.group M' t ↔ x ∈ c.group M (t + c.G (g⁻¹ • origin n)) := by
  by_cases m : t ∈ c'.times M'; swap
  · rw [c'.group_of_notMem M' m, c.group_of_notMem M (mt (h.mem_times z).2 m), h.mem_core]
  obtain ⟨s, S', rfl⟩ := σ.surjective.exists.1 (c'.exists_time m)
  have S := h.atomic.1 S'
  rw [h.time_eq z S, S.group_time M, S'.group_time M', h.mem_stab_iff]

end Carries

omit [NeZero M] in
theorem preimage_zeroAtom (z : (d : ℚ) ≠ 0) : ((scalarGL z).1 *ᵥ ·) ⁻¹' zeroAtom n (d * M) = zeroAtom n M := by
  ext x; simp only [zeroAtom, mem_preimage, mem_ofPred, scalarGL_mulVec, map_smul, smul_eq_zero_iff_right z, smul_mem_lattice_iff z, Nat.cast_mul, inv_mul_cancel_left₀ z]

theorem mem_times_mul (h : d ≠ 0) : t ∈ c.times (d * M) ↔ t + c.anomaly d ∈ c.times M := by
  have : NeZero d := ⟨h⟩
  rw [(c.carries_scale (NeZero.ne _)).mem_times (preimage_zeroAtom M _), scalarGL_smul]; rfl

theorem mass_mul (h : d ≠ 0) (t φ) : c.mass (d * M) t φ = c.mass M (t + c.anomaly d) (shrink d φ) := by
  have : NeZero d := ⟨h⟩
  rw [(c.carries_scale (NeZero.ne _)).mass_eq (preimage_zeroAtom M _), scalarGL_smul, scalarGL_smul]; rfl

theorem smul_mem_group_mul (h : d ≠ 0) : (d : ℚ) • x ∈ c.group (d * M) t ↔ x ∈ c.group M (t + c.anomaly d) := by
  have : NeZero d := ⟨h⟩
  rw [← scalarGL_mulVec (NeZero.ne _), (c.carries_scale _).mem_group (preimage_zeroAtom M _), scalarGL_smul]; rfl

theorem group_mul_le (h : d ≠ 0) (t) : c.group (d * M) t ≤ c.group M (t + c.anomaly d) := fun x m =>
  (c.smul_mem_group_mul M h).1 (Nat.cast_smul_eq_nsmul ℚ d x ▸ nsmul_mem m d)

end Grand.Chain
