import Mathlib
open MeasureTheory Set
open scoped ENNReal
namespace ArtinSoluble.X.A12.Int
variable {G H Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]

structure L1 (f : G → ℝ) : Prop where
  cont : Continuous f
  int : ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure], Integrable f μ

namespace L1
variable {f : G → ℝ} {g : H → ℝ}

theorem of [m : MeasurableSpace G] [b : BorelSpace G] {μ : Measure G} (c : Continuous f) (h : Integrable f μ) [μ.IsHaarMeasure] : L1 f :=
  ⟨c, @fun m' b' ν _ => by
    obtain rfl : m = m' := b.1.trans b'.1.symm
    rw [Measure.isMulLeftInvariant_eq_smul ν μ]; exact h.smul_measure_nnreal⟩

theorem of_compact (c : Continuous f) (h : HasCompactSupport f) : L1 f := ⟨c, fun _ _ => c.integrable_of_hasCompactSupport h⟩

theorem prod (h : L1 f) (k : L1 g) : L1 fun x : G × H => f x.1 * g x.2 := by
  borelize G H
  exact .of (h.1.fst'.mul k.1.snd') ((h.2 .haar).mul_prod (k.2 .haar))

variable (Q) in
theorem pi [Fintype Q] (h : L1 f) : L1 fun x : Q → G => ∏ q, f (x q) := by
  borelize G
  exact .of (continuous_finsetProd _ fun q _ => h.1.comp (continuous_apply q)) (Integrable.fintype_prod fun _ => h.2 .haar)

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem comp (h : L1 g) (e : G ≃ₜ* H) : L1 fun x => g (e x) := ⟨h.1.comp e.continuous, fun μ _ => by
  borelize H
  exact (h.2 (μ.map e)).comp_measurable (map_continuous e).measurable⟩
end L1

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup G} {Γ' : Subgroup H} [Countable Γ] [Countable Γ']
  {μ : Measure G} {ν : Measure H} [μ.IsHaarMeasure] [ν.IsHaarMeasure] {D A : Set G} {D' : Set H}

open Pointwise in
theorem measure_central (fd : IsFundamentalDomain Γ D μ) (mA : MeasurableSet A) (inv : ∀ (γ : Γ) x, γ.1 * x ∈ A ↔ x ∈ A) {a : G} (c : ∀ x, a * x = x * a) :
    μ ((a * ·) ⁻¹' A ∩ D) = μ (A ∩ D) := by
  have : SMulCommClass (Subgroup.center G) Γ G := ⟨fun z γ x => (Commute.left_comm (Subgroup.mem_center_iff.1 z.2 γ) x).symm⟩
  rw [fd.measure_set_eq (fd.smul_of_comm (⟨a, Subgroup.mem_center_iff.2 fun x => (c x).symm⟩ : Subgroup.center G)) mA fun γ => Set.ext (inv γ),
    ← measure_preimage_mul μ a (A ∩ _)]
  exact congrArg μ (Set.ext fun x => and_congr_right' (smul_mem_smul_set_iff (a := a)).symm)

theorem unfold_le (fd : IsFundamentalDomain Γ D μ) (fd' : IsFundamentalDomain Γ' D' ν) {ι : H →* G} (ct : Continuous ι) (inj : Function.Injective ι)
    (le : ∀ η : Γ', ι η ∈ Γ) (mA : MeasurableSet A) (inv : ∀ (γ : Γ) x, γ.1 * x ∈ A ↔ x ∈ A) {V} (vol : ∀ y, ν ((ι · * y) ⁻¹' A ∩ D') ≤ V)
    (cl : Γ → Q) (hcl : ∀ η γ, cl (⟨_, le η⟩ * γ) = cl γ) {f : G → ℝ≥0∞} (mf : Measurable f) (F : Q → G → ℝ≥0∞)
    (h : ∀ x q, F q x ≠ 0 → ∃ γ, cl γ = q ∧ F q x ≤ ∫⁻ h, f ((ι h)⁻¹ * (γ * x)) ∂ν) : ∫⁻ x in D ∩ A, ∑' q, F q x ∂μ ≤ (∫⁻ y, f y ∂μ) * V := by
  have mι := ct.measurable
  let P (x) := ∫⁻ h in D', f ((ι h)⁻¹ * x) ∂ν
  have mP : Measurable P := Measurable.lintegral_prod_right (by fun_prop)
  have pt (x) : ∑' q, F q x ≤ ∑' γ : Γ, P (γ * x) := by
    choose γ a b using fun q : Function.support (F · x) => h x q q.2
    have i : Function.Injective fun z : _ × Γ' => ⟨_, le z.2⟩ * γ z.1 := fun ⟨q, η⟩ ⟨r, θ⟩ e => by
      obtain rfl : q = r := Subtype.ext (by simpa only [hcl, a] using congrArg cl e)
      simpa [inj.eq_iff] using e
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective i _)
    rw [← tsum_subtype_support, ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun q => (b q).trans ?_
    rw [fd'.lintegral_eq_tsum']; simp [P, Subgroup.smul_def, mul_assoc]
  calc _ ≤ _ := lintegral_mono pt
    _ = ∫⁻ x in A, P x ∂μ := by
      rw [lintegral_tsum fun _ => by fun_prop, ← lintegral_indicator mA, fd.lintegral_eq_tsum'', inter_comm]
      exact tsum_congr fun γ => (setLIntegral_indicator mA _).symm.trans (lintegral_congr fun x => indicator_eq_indicator (inv γ x).symm rfl)
    _ = ∫⁻ h in D', ∫⁻ y, f y * A.indicator 1 (ι h * y) ∂μ ∂ν := by
      refine (lintegral_lintegral_swap (by fun_prop)).trans (lintegral_congr fun h => ?_)
      rw [← lintegral_indicator mA, ← lintegral_mul_left_eq_self _ (ι h)]
      exact lintegral_congr fun y => by by_cases m : ι h * y ∈ A <;> simp [m]
    _ ≤ _ := by
      have m : Measurable (A.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator mA
      rw [lintegral_lintegral_swap ((mf.comp measurable_snd).mul (m.comp ((mι.comp measurable_fst).mul measurable_snd))).aemeasurable, ← lintegral_mul_const _ mf]
      refine lintegral_mono fun y => (lintegral_const_mul _ (m.comp (mι.mul_const y))).trans_le (mul_le_mul' le_rfl (le_trans ?_ (vol y)))
      exact ((lintegral_indicator_one (mι.mul_const y mA)).trans (Measure.restrict_apply (mι.mul_const y mA))).le

theorem exists_lower (ν : Measure H) [ν.IsHaarMeasure] {ι : H →* G} (ct : Continuous ι) {U : Set G} (hU : U ∈ nhds 1) : ∃ c < (⊤ : ℝ≥0∞),
    ∀ (f : G → ℝ≥0∞) a x y, x * y⁻¹ ∈ ι.range → (∀ u ∈ U, a ≤ f (u * y)) → a ≤ ∫⁻ h, c * f ((ι h)⁻¹ * x) ∂ν := by
  obtain ⟨K, ⟨n, k, cl⟩, le⟩ := (isCompact_isClosed_basis_nhds (1 : H)).mem_iff.1 (ct.inv.tendsto' 1 1 (by simp) hU)
  have pos := ν.measure_pos_of_mem_nhds n
  refine ⟨(ν K)⁻¹, ENNReal.inv_lt_top.2 pos, fun f a x y ⟨g, e⟩ h => ?_⟩
  rw [← lintegral_mul_left_eq_self _ g]
  refine le_trans (le_trans ?_ (setLIntegral_mono' (f := fun _ => (ν K)⁻¹ * a) cl.measurableSet fun u m => ?_)) (setLIntegral_le_lintegral K _)
  · rw [setLIntegral_const, mul_right_comm, ENNReal.inv_mul_cancel pos.ne' k.measure_ne_top, one_mul]
  · exact mul_le_mul' le_rfl (by simpa [e, mul_assoc] using h _ (le m))

end ArtinSoluble.X.A12.Int
