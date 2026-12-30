import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.Scale

noncomputable section
namespace FiniteCoverTheory.Cost.Target
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Plane.Band

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P)

def primes (x : ℝ) : Finset Nat.Primes := (T.crossing x).S

def flagDefectAtScaleLeak (x : ℝ) (g : Nat.Primes → P.Gates) (Y : T.B.BandFlag) : ℝ := (T.crossing x).crossingFlagDefectLeak g Y

variable {T} {c c' t x η : ℝ} {Y Y' : T.B.BandFlag} {g g' : Nat.Primes → P.Gates} {h : P.Gates}

theorem flagDefectAtScaleLeak_congr (e : ∀ p ∈ T.primes x, g p • Y = g' p • Y) : T.flagDefectAtScaleLeak x g Y = T.flagDefectAtScaleLeak x g' Y := Crossing.crossingFlagDefectLeak_congr _ e
theorem defect_leak_one_mem_Icc_le : T.flagDefectAtScaleLeak x 1 Y ≤ T.flagDefectAtScaleLeak x g Y := Crossing.defect_leak_one_mem_Icc_le ..
theorem flagDefectAtScaleLeak_inv : T.flagDefectAtScaleLeak x g⁻¹ Y = T.flagDefectAtScaleLeak x g Y := Crossing.crossingFlagDefectLeak_inv ..
theorem flagDefectAtScaleLeak_mul_add_one_le : T.flagDefectAtScaleLeak x (g * g') Y + T.flagDefectAtScaleLeak x 1 Y ≤ T.flagDefectAtScaleLeak x g Y + T.flagDefectAtScaleLeak x g' Y := Crossing.crossingFlagDefectLeak_mul_add_one_le ..
theorem flagDefectAtScaleLeak_gate_eq_conj : T.flagDefectAtScaleLeak x g (h • Y) = T.flagDefectAtScaleLeak x (fun p => h⁻¹ * g p * h) Y := Crossing.crossingFlagDefectLeak_gate_eq_conj ..
theorem flagDefectAtScaleLeak_const_smul (p : 0 ≤ t) : T.flagDefectAtScaleLeak x g (t • Y) = t * T.flagDefectAtScaleLeak x g Y := Crossing.crossingFlagDefectLeak_const_smul _ _ _ p

variable (T x) in
structure Scale : Prop where
  two_le : 2 ≤ x
  defect_le_of_displacement_leak {g : Nat.Primes → P.Gates} {Y : T.B.BandFlag} {η : ℝ} : 0 ≤ η → (∀ p ∈ T.primes x, moves (g p) Y ≤ η) → T.flagDefectAtScaleLeak x g Y ≤ T.flagDefectAtScaleLeak x 1 Y + x ^ 110 * η
  defect_leak_one_mem_Icc {Y : T.B.BandFlag} : T.FunctionalBoundedBy x Y → Size x Y → T.flagDefectAtScaleLeak x 1 Y ∈ Icc (-x⁻¹) (x⁻¹ ^ 300)
  flagDefectLeakAddLe {g : Nat.Primes → P.Gates} {Y Y' : T.B.BandFlag} : T.FunctionalBoundedBy x Y → T.FunctionalBoundedBy x Y' → ‖Y‖ ≤ x → ‖Y'‖ ≤ x → T.flagDefectAtScaleLeak x g (Y + Y') ≤ T.flagDefectAtScaleLeak x g Y + T.flagDefectAtScaleLeak x g Y' + x⁻¹ ^ 300
  moves_le {h : P.Gates} {Y} : T.FunctionalBoundedBy (x ^ 3) Y → T.FunctionalBoundedBy (x ^ 3) (h • Y) → Size x Y → moves h Y ≤ 2 * T.flagDefectAtScaleLeak x (fun _ => h) Y + x⁻¹

variable (T) [Linear Z]

theorem eventually_primes : ∀ᶠ x : ℝ in atTop, ∀ p ∈ T.primes x, (p : ℝ) ≤ x ^ T.reach := T.eventually_crossed.mono fun _ h => h.le_pow

theorem eventually_scale : ∀ᶠ x in atTop, T.Scale x := by
  obtain ⟨A, a, add⟩ := T.leak_exists_defect_add_le
  obtain ⟨B, b, one⟩ := T.exists_defect_leak_one_mem_Icc
  obtain ⟨C, c, mov⟩ := T.exists_moves_le
  have small : ∀ᶠ y : ℝ in nhds 0, 4 * y ^ 796 + 4 * C * y ^ 759 + 16 * y ^ 7 + 32 * y ^ 14 + 32 * y ^ 115 < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
  filter_upwards [T.eventually_crossed, eventually_ge_atTop (4 * A + B + 4), tendsto_inv_atTop_zero.eventually small] with x h l s
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have div {t : ℝ} (k : (T.crossing x).len * t ≤ x ^ 2) : t ≤ x⁻¹ ^ 300 := le_of_mul_le_mul_left (k.trans <| by
    grw [← h.le_len, pow_le_pow_right₀ x1 (by norm_num : 2 ≤ 500)]; apply le_of_eq; field_simp) (h.le_len.trans_lt' (by positivity))
  have m {k : P.Gates} {Y} (a : T.FunctionalBoundedBy (x ^ 3) Y) (b : T.FunctionalBoundedBy (x ^ 3) (k • Y)) (n : Size x Y) : moves k Y ≤ 2 * T.flagDefectAtScaleLeak x (fun _ => k) Y + x⁻¹ := by
    grw [mov _ _ _ _ x (x ^ 40) k Y h.deg_pos.ne' (by positivity) (by positivity) h.stepanov a b n (le_self_pow₀ x1 (by norm_num)) (by positivity), h.ratio_le]
    rw [add_assoc]; refine add_le_add le_rfl (le_trans (le_of_eq ?_) (mul_le_of_le_one_right (by positivity) s.le)); field_simp; ring
  have sq : (4 * A + B + 4) * x ≤ x ^ 2 := by rw [sq]; gcongr
  have ax := mul_pos a x0
  have bx := mul_pos b x0
  clear s
  refine ⟨by linarith, fun n k => (Crossing.defect_le_of_displacement_leak _ n k).trans ?_, fun {Y} k n => ⟨?_, div ((one _ _ _ _ k n.norm_le x0).trans (by linarith))⟩,
    fun {g Y Y'} k k' n n' => ?_, m⟩
  · grw [h.ratio_le, pow_le_pow_right₀ x1 (by norm_num : 101 ≤ 110)]; rfl
  · have k := k.mono (le_self_pow₀ x1 three_ne_zero)
    have : moves 1 Y ≤ 2 * T.flagDefectAtScaleLeak x 1 Y + x⁻¹ := m k (by rwa [one_smul]) n
    linarith [moves_nonneg 1 Y, inv_pos.2 x0]
  · rw [add_assoc, ← sub_le_iff_le_add', ← sub_le_iff_le_add']
    exact div ((add _ g _ _ _ _ _ k k' ((GaussianFoundations.Flag.norm_add_le ..).trans (add_le_add n n')) (by linarith)).trans (by linarith))

end FiniteCoverTheory.Cost.Target
