import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.Profiles
import Gln.GaussianModel.FiniteCovers.Algebraicity.Chebotarev.ChebotarevConsequences
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Surf
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules MeasureTheory Set Filter Topology Real
open Integers (placesOver log_prime_pos)

variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : FullCurve D Z) {p : Nat.Primes} {a d : ℝ}

class Gentle : Prop where
  out : ∃ c : ℝ, ∀ (σ : Z.ker) (ξ), ∀ h > 0, ∀ ι ∈ Ioc (0 : ℝ) (1 / 2),
    (C.energy (bar h ξ (ξ + ι) {σ})).toReal ≤ c * (h * log (2 / ι)) * mass (bar h ξ (ξ + ι) {σ}) * exp ξ

open Classical in
def power (p : Nat.Primes) : ℝ → L.Sub Unit := if h : p ∈ C.good then (C.chain_all p h 1 one_pos).choose else ⊥

variable {C}

section
variable (good : p ∈ C.good)
include good

theorem antitone_power : Antitone (power C p) := by rw [power, dite_eq_left good]; exact (C.chain_all p good 1 one_pos).choose_spec.1

theorem neutral_power (a) : Neutral (power C p a) := by rw [power, dite_eq_left good]; exact ((C.chain_all p good 1 one_pos).choose_spec.2.1 a).1

theorem rk_power (a0 : 0 ≤ a) (a1 : a ≤ 1) : rk (power C p a) = 1 - a := by
  rw [power, dite_eq_left good, (C.chain_all p good 1 one_pos).choose_spec.2.2.1 a ⟨a0, by simpa⟩]; simp

theorem power_zero : power C p 0 = ⊤ := eq_of_le_of_rk_le le_top (by simp [rk_power good])

theorem power_one : power C p 1 = ⊥ := rk_eq_zero.1 (by rw [rk_power good] <;> simp)

theorem ae_power [Finite Z.ker] : ∀ᵐ v ∂placesOver D p, ∀ (a h ξ ξ' : ℝ) (U), 0 < h → ξ' ∈ Icc ξ (ξ + 1 / 2) → a ∈ Ioc (h * log p) 1 →
    ReductionLE v ((a - h * log p) * exp ξ * D.ord p v) (power C p a) (C.K 1 (bar h ξ ξ' U)) := by
  rw [power, dite_eq_left good]
  filter_upwards [(C.chain_all p good 1 one_pos).choose_spec.2.2.2] with v k a h ξ ξ' U h0 m n
  refine k a h ξ _ (isOpen_bar h0.le) ((mass_bar_le h0.le m.1).trans_lt ?_) h0
    ((bar_mono h0.le le_rfl le_rfl m.2 (subset_univ U)).trans (by simp [bar])) (by simpa)
  have : log 2 ≤ log p := log_le_log two_pos (mod_cast p.2.two_le)
  rw [Nat.cast_one]; nlinarith [log_two_gt_d9, m.2, n.1, n.2]

end

variable [Finite Z.ker] [Gentle C]

theorem rk_le_of_zeros {X : L.Sub Unit} (b : Bdl X) (d1 : d ≤ 1)
    (z : ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ ξ in atTop, Vanishes D univ ((d - ε) * exp ξ) X (C.K 1 (bar h ξ (ξ + h) {1}))) : rk X ≤ 1 - d := by
  obtain ⟨c, k⟩ := Gentle.out (C := C)
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε : ℝ => 1 - d + 10 * ε)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by simp)] with ε ⟨ε0, ε1⟩
  have t : Tendsto (fun h : ℝ => c * (h * log 2 - h * log h)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (continuous_const.mul (.sub (by fun_prop) continuous_mul_log)) _ _ (by simp))
  obtain ⟨h, z, small, h0, h1⟩ := ((z (3 * ε) (by positivity)).and ((t.eventually (ge_mem_nhds ε0)).and (Ioc_mem_nhdsGT ε0))).exists
  have n : (0 : ℝ) < Nat.card Z.ker := Nat.cast_pos.2 Nat.card_pos
  have m ξ : mass (bar h ξ (ξ + h) {(1 : Z.ker)}) = h * h / Nat.card Z.ker := by rw [mass_strip h0.le (by linarith), add_sub_cancel_left]
  have R0 : 0 < h * h / Nat.card Z.ker := by positivity
  generalize h * h / Nat.card Z.ker = R at m R0
  obtain ⟨ξ, z, big⟩ := (z.and ((tendsto_exp_atTop.const_mul_atTop (mul_pos ε0 R0)).eventually_ge_atTop (2 * ht X))).exists
  have probe : C.IsLocalizedTestProfile ξ ε fun _ : Unit => bar h ξ (ξ + h) {1} := by
    refine ⟨⟨fun _ => isOpen_bar h0.le, fun _ => C.energy_clopen _ _ h0 (isClopen_colour _), by simp⟩, ε1, by simpa [m], fun q => ?_, fun _ _ => ?_, ?_⟩
    · have := (mem_bar q.ne').1; exact ⟨this.1.le, by linarith [this.2]⟩
    · rw [bar_apply]; split <;> linarith
    · simp only [Fintype.sum_unique]
      refine (k 1 ξ h h0 h ⟨h0, by linarith⟩).trans ?_
      rw [m, log_div two_ne_zero h0.ne', mul_sub]; gcongr
  have := (probe.jets one_pos).count_sup (fun _ => z) (fun _ => z) (fun _ => z) le_rfl le_rfl le_rfl (by rw [Nat.cast_one, one_mul]; gcongr)
  simp only [Fintype.sum_unique, m, Nat.cast_one, div_one, one_mul, sub_self, zero_mul, sup_idem] at this
  exact le_of_mul_le_mul_left (by linarith) (mul_pos R0 (exp_pos ξ))

theorem rk_inf_power (good : p ∈ C.good) {α} (o : IsOpenProfile α) (m : mass α < 1) (b : Bdl (C.K 1 α)) (a0 : 0 ≤ a) (l : a + mass α ≤ 1) :
    rk (C.K 1 α ⊓ power C p a) = 1 - a - mass α := by
  have a1 : a ≤ 1 := by linarith [mass_nonneg o.profile]
  have r : rk (C.K 1 α) = 1 - mass α := by simpa using C.rk_K (w := 1) o (by simpa)
  obtain rfl | pos := a0.eq_or_lt
  · simpa [power_zero good]
  refine le_antisymm ?_ (by linarith [rk_sup_add_inf (C.K 1 α) (power C p a), rk_le_one (C.K 1 α ⊔ power C p a), rk_power good a0 a1])
  have b' := (neutral_power good a).1
  rw [sub_sub]
  refine rk_le_of_zeros (C := C) (Class.inf _ b b') l fun ε ε0 => ?_
  obtain ⟨δ, δ0, far⟩ := ChebotarevSplittingField.far C {p.1} o m (half_pos ε0)
  have P := log_prime_pos p
  filter_upwards [Ioc_mem_nhdsGT δ0, Ioc_mem_nhdsGT (one_half_pos (α := ℝ)), Ioo_mem_nhdsGT (div_pos (lt_min pos (half_pos ε0)) P)]
    with h ⟨h0, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
  rw [lt_div_iff₀ P, lt_min_iff] at h3
  filter_upwards [eventually_ge_atTop δ⁻¹] with ξ big
  have k := bdl_K_bar_of_mass_lt_one C (a := ξ) (b := ξ + h) (U := {1}) h0.le ((mass_bar_le h0.le (by linarith)).trans_lt (by nlinarith))
  obtain ⟨s, Δ, c, cs, n, le, red⟩ := far h ξ h 1 h0.le h1 h1 big
  rw [stripOf_eq] at red
  obtain ⟨B, bd⟩ := cs.exists_bound_of_continuous c
  have one := Vanishes.of_depths (D := D) b k s (fun q v => Δ (C.frob (q, v))) (fun _ _ _ => n _)
    (fun q _ => .of_bound (c.measurable.comp (C.measurable_frob.comp measurable_prodMk_left)).aestronglyMeasurable B (.of_forall fun _ => bd _))
    fun q m => (red q m).2.2
  have two := Vanishes.of_primes (D := D) b' k {p} (fun _ => (a - h * log p) * exp ξ) fun q m _ => by
    rw [Finset.mem_singleton.1 m]
    exact (ae_power good).mono fun v k => k a h ξ _ _ h0 ⟨by linarith, by linarith⟩ ⟨h3.1, a1⟩
  refine (one.inf two (by simpa using fun m => (red p m).2.1 (by simp))).mono (subset_univ _) ?_
  rw [Finset.sum_singleton]; nlinarith [exp_pos ξ, h3.2]

end FiniteCoverTheory.DivisibilityMarkings.Surf
