import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.ChebyshevPrimeCount
import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows
import Gln.GaussianModel.Foundations.Motives.FlagCodes.LimitGroup
import Gln.GaussianModel.Foundations.Motives.Reductions.Curve
import Gln.GaussianModel.Foundations.Motives.Trace.Energy
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Counting

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver primesIn mem_primesIn weight_pos prime_pos)
variable {Z : Flow} {H : Subgroup Z} {U : Set Z} {ι x : ℝ}

def cell (U : Set Z) (ι : ℝ) : Z → ℝ := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo 0 ι ∩ U)

open Classical in
theorem cell_apply (z) : cell U ι z = if (0 < Z.pos z ∧ Z.pos z < ι) ∧ z ∈ U then 1 else 0 := by simp [cell, constIndicatorProfile, indicator_apply]

theorem isOpen_cell (o : IsOpen U) (ι) : IsOpenProfile (cell U ι) :=
  Motives.Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one ((isOpen_Ioo.preimage Z.continuous_pos).inter o) fun _ h => Ioo_subset_Icc_self h.1

theorem finiteIndex (o : IsOpen (H : Set Z)) : H.FiniteIndex := by
  have := QuotientGroup.discreteTopology o
  have : CompactSpace (Z ⧸ H) := Function.Surjective.compactSpace (f := fun g : Z.ker => (g.1 : Z ⧸ H)) (by fun_prop) <|
    QuotientGroup.forall_mk.2 fun z => ⟨⟨z * Z.real (-Z.pos z), by simp⟩, QuotientGroup.mk_mul_of_mem _ (Cells.real_mem o _)⟩
  have : Finite (Z ⧸ H) := finite_of_compact_of_discrete
  exact H.finiteIndex_of_finite_quotient

theorem one_le_index (o : IsOpen (H : Set Z)) : (1 : ℝ) ≤ H.index := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (finiteIndex o).1)

theorem mass_cell (o : IsOpen (H : Set Z)) (n : 0 ≤ ι) : mass (cell (H : Set Z) ι) = ι / H.index := by
  have := finiteIndex o
  rw [← SlidingFunctions.Packets.volume_subgroup o (Cells.real_mem o) n, measureReal_restrict_apply o.measurableSet, inter_comm]
  have : Z.pos ⁻¹' Ioo 0 ι =ᵐ[volume] Z.pos ⁻¹' Ico 0 (0 + ι) := by
    rw [zero_add]; exact Z.measurePreserving_pos.quasiMeasurePreserving.preimage_ae_eq Ioo_ae_eq_Ico
  exact (integral_indicator_one ((isOpen_Ioo.preimage Z.continuous_pos).inter o).measurableSet).trans
    (measureReal_congr (ae_eq_set_inter this .rfl))

theorem mass_cell_le (o : IsOpen U) (n : 0 ≤ ι) : mass (cell U ι) ≤ ι :=
  (mass_mono (isOpen_cell o ι).profile (isOpen_cell isOpen_univ ι).profile fun z => by simp only [cell_apply]; grind).trans_eq
    (by simpa using mass_cell (Z := Z) (H := ⊤) isOpen_univ n)

theorem comass_cell_le (o : IsOpen U) : comass (cell U ι) ≤ Real.exp ι * mass (cell U ι) := by
  rw [mass, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (Z.exp_pos z).le ((isOpen_cell o ι).1 z))
    ((isOpen_cell o ι).profile.integrable.const_mul _) (.of_forall fun z => ?_)
  simp only [cell_apply]
  split_ifs with h
  · simpa [Flow.exp] using h.1.2.le
  · simp

theorem exp_le_prime {p} (m : p ∈ primesIn ι x) : Real.exp x ≤ p := (Real.le_log_iff_exp_le (prime_pos p)).1 (mem_primesIn.1 m).1

theorem weight_le_share : ∀ᶠ x in atTop, 0 < (window x).card ∧ ∀ ι ≤ 1 / 2, ∀ (Q : ℕ → Prop) [DecidablePred Q],
    (∑ p ∈ primesIn ι x with Q p.1, Real.log p / p) * (window x).card ≤ 2 ^ 8 * {p ∈ window x | Q p}.card := by
  filter_upwards [Index.card_window, eventually_ge_atTop 1] with x ⟨lo, hi⟩ one
  have e := Real.exp_pos x
  refine ⟨Nat.pos_of_ne_zero fun h => by simp [h, e.not_ge] at lo, fun ι l Q _ => ?_⟩
  have card : {p ∈ primesIn ι x | Q p.1}.card ≤ {p ∈ window x | Q p}.card := by
    refine Finset.card_le_card_of_injOn (·.1) (fun p m => ?_) Nat.Primes.coe_nat_injective.injOn
    obtain ⟨m, q⟩ := Finset.mem_filter.1 m
    have : (p : ℝ) ≤ Real.exp (1 / 2) * Real.exp x := by
      rw [← Real.exp_add, ← Real.log_le_iff_le_exp (prime_pos p)]; linarith [(mem_primesIn.1 m).2]
    refine Finset.mem_filter.2 ⟨?_, q⟩
    simp only [window, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.ceil_le.2 (exp_le_prime m), Nat.le_floor this⟩, p.2⟩
  calc _ ≤ (∑ p ∈ primesIn ι x with Q p.1, 2 * x / Real.exp x) * (window x).card := by
        gcongr with p m
        exacts [by linarith [(mem_primesIn.1 (Finset.mem_filter.1 m).1).2], exp_le_prime (Finset.mem_filter.1 m).1]
    _ = 2 * ((window x).card * x) / Real.exp x * {p ∈ primesIn ι x | Q p.1}.card := by simp; ring
    _ ≤ _ := by gcongr; rw [div_le_iff₀ e]; linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : PrimePlace L → Z} (e : Equidistributed D θ)
  (pos : ∀ ω, Z.pos (θ ω) = Real.log ω.1)
include e pos

theorem tendsto_sum {f : Z → ℝ} (c : Continuous f) {a : ℝ} (s : ∀ z, f z ≠ 0 → Z.pos z ∈ Ico a (a + ι)) :
    Tendsto (fun t => ∑ p ∈ primesIn ι (t + a), Real.log p / p * ∫ v, f (Z.real (-t) * θ (p, v)) ∂placesOver D p) atTop (𝓝 (∫ z, f z)) := by
  refine (e f c (.intro (Z.isCompact_setOf_pos_mem_Icc a (a + ι)) fun z => not_imp_comm.1 fun n => Ico_subset_Icc_self (s z n))).congr
    fun t => tsum_eq_sum fun p m => ?_
  have : ∀ v, f (Z.real (-t) * θ (p, v)) = 0 := fun v => not_imp_comm.1 (s _) (by simp only [mem_primesIn, Z.pos_mul, Z.pos_real, pos] at m ⊢; grind)
  simp [this]

theorem le_weight (m : Measurable θ) (o : IsOpen (H : Set Z)) (n : 0 ≤ ι) {c : ℝ} (l : c < ι / H.index) :
    ∀ᶠ t in atTop, c ≤ ∑ p ∈ primesIn ι t, Real.log p / p * (placesOver D p).real {v | θ (p, v) ∈ H} := by
  obtain ⟨f, w, big, -⟩ := (isOpen_cell o ι).exists_within (sub_pos.2 l)
  rw [mass_cell o n, sub_sub_cancel] at big
  have le z := And.intro (show 0 ≤ f z from w.isOpen.1 z) ((w.le (isOpen_cell o ι) z).trans_eq (cell_apply z))
  filter_upwards [(tendsto_sum e pos (ι := ι) (a := 0) w.2 fun z => by have := le z; grind).eventually_const_le big] with t h
  rw [add_zero] at h
  refine h.trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (weight_pos p).le)
  have k : MeasurableSet {v | θ (p, v) ∈ H} := m.comp measurable_prodMk_left o.measurableSet
  rw [← integral_indicator_one k]
  refine integral_mono_of_nonneg (.of_forall fun _ => (le _).1) ((integrable_const 1).indicator k) (.of_forall fun v => (le _).2.trans ?_)
  classical
  simp only [SetLike.mem_coe, H.mul_mem_cancel_left (Cells.real_mem o _), indicator_apply, Pi.one_apply]
  grind

end FiniteCoverTheory.DivisibilityMarkings.ChebotarevSplittingField
