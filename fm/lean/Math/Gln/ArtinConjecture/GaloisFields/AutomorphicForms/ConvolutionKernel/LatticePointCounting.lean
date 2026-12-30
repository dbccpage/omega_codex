import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ArtinGaloisProofs.AutomorphicKernelBound
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def ConjugatedQuotientSet (g : G) (K : Set G) : Set G := (fun p : G × G => g * (p.1 * p.2⁻¹) * g⁻¹) '' (K ×ˢ K)

theorem isCompact_Qs (g : G) {K : Set G} (hK : IsCompact K) : IsCompact (ConjugatedQuotientSet g K) :=
  (hK.prod hK).image (by fun_prop)

def cnt (Γ : Subgroup G) (C : Set G) : ℕ := {a : Γ | (a : G) ∈ C}.ncard

variable {Γ : Subgroup G}

theorem fib_fin (hfin : ∀ C : Set G, IsCompact C → {a : Γ | (a : G) ∈ C}.Finite) (g x : G) {K : Set G}
    (hK : IsCompact K) : {a : Γ | g⁻¹ * ((a : G) * x) ∈ K}.Finite :=
  (hfin _ (hK.image (show Continuous fun c : G => g * c * x⁻¹ by fun_prop))).subset fun a ha =>
    ⟨g⁻¹ * ((a : G) * x), ha, by group⟩

theorem fib_card (hfin : ∀ C : Set G, IsCompact C → {a : Γ | (a : G) ∈ C}.Finite) (g x : G) {K : Set G}
    (hK : IsCompact K) : {a : Γ | g⁻¹ * ((a : G) * x) ∈ K}.ncard ≤ cnt Γ (ConjugatedQuotientSet g K) := by
  rcases Set.eq_empty_or_nonempty {a : Γ | g⁻¹ * ((a : G) * x) ∈ K} with h | ⟨a₀, h₀⟩
  · simp [h]
  · refine Set.ncard_le_ncard_of_injOn (fun a => a * a₀⁻¹) (fun a ha => ?_)
      (fun a _ b _ e => mul_right_cancel e) (hfin _ (isCompact_Qs g hK))
    refine ⟨(g⁻¹ * ((a : G) * x), g⁻¹ * ((a₀ : G) * x)), ⟨ha, h₀⟩, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group

theorem pt_bound {F : G → ℂ} {x : G} {s : Set Γ} (hs : s.Finite) (hsupp : ∀ a : Γ, F ((a : G) * x) ≠ 0 → a ∈ s)
    {m : ℝ≥0∞} (hm : ∀ h, ‖F h‖ₑ ≤ m) :
    ‖∑' a : Γ, F ((a : G) * x)‖ₑ ≤ ∑' a : Γ, ‖F ((a : G) * x)‖ₑ ∧
      ∑' a : Γ, ‖F ((a : G) * x)‖ₑ ≤ s.ncard * m := by
  have z : ∀ a ∉ hs.toFinset, F ((a : G) * x) = 0 := fun a ha => by
    by_contra h; exact ha (hs.mem_toFinset.2 (hsupp a h))
  have T : ∑' a : Γ, ‖F ((a : G) * x)‖ₑ = ∑ a ∈ hs.toFinset, ‖F ((a : G) * x)‖ₑ :=
    tsum_eq_sum fun a ha => by simp [z a ha]
  have T2 : ∑' a : Γ, F ((a : G) * x) = ∑ a ∈ hs.toFinset, F ((a : G) * x) := tsum_eq_sum z
  refine ⟨by rw [T, T2]; exact enorm_sum_le _ _, ?_⟩
  rw [T, Set.ncard_eq_toFinset_card _ hs]
  calc ∑ a ∈ hs.toFinset, ‖F ((a : G) * x)‖ₑ ≤ ∑ a ∈ hs.toFinset, m := Finset.sum_le_sum fun a _ => hm _
    _ = _ := by simp

theorem pt_sq {F : G → ℂ} {x : G} {s : Set Γ} (hs : s.Finite) (hsupp : ∀ a : Γ, F ((a : G) * x) ≠ 0 → a ∈ s)
    {m : ℝ≥0∞} (hm : ∀ h, ‖F h‖ₑ ≤ m) {n : ℕ} (hn : s.ncard ≤ n) :
    ‖∑' a : Γ, F ((a : G) * x)‖ₑ ^ 2 ≤ (n * m) * ∑' a : Γ, ‖F ((a : G) * x)‖ₑ ∧
      (∑' a : Γ, ‖F ((a : G) * x)‖ₑ) ^ 2 ≤ (n * m) * ∑' a : Γ, ‖F ((a : G) * x)‖ₑ := by
  obtain ⟨h1, h2⟩ := pt_bound hs hsupp hm
  have h3 : ∑' a : Γ, ‖F ((a : G) * x)‖ₑ ≤ n * m :=
    h2.trans (by gcongr)
  refine ⟨?_, ?_⟩
  · rw [pow_two]; exact (mul_le_mul' h1 h1).trans (by gcongr)
  · rw [pow_two]; gcongr

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant] [Countable Γ] {D : Set G}

theorem smul_inst : MeasurableConstSMul Γ G ∧ SMulInvariantMeasure Γ G μ :=
  ⟨⟨fun a => (continuous_const_mul (a : G)).measurable⟩, ⟨fun a s _ => measure_preimage_mul μ (a : G) s⟩⟩

theorem lintegral_fundamentalDomain_tsum_unfold (hD : IsFundamentalDomain Γ D μ) (f : G → ℝ≥0∞)
    (hf : ∀ a : Γ, AEMeasurable (fun x => f ((a : G) * x)) (μ.restrict D)) :
    ∫⁻ x in D, ∑' a : Γ, f ((a : G) * x) ∂μ = ∫⁻ x, f x ∂μ := by
  obtain ⟨i1, i2⟩ := smul_inst (Γ := Γ) (μ := μ)
  rw [hD.lintegral_eq_tsum'' f, lintegral_tsum hf]
  rfl


section unif
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

theorem eventually_norm_left_translate_sub_lt {β : G → ℂ} (hc : Continuous β) (hs : HasCompactSupport β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ in 𝓝 (1 : G), ∀ h, ‖β (γ * h) - β h‖ < ε := by
  obtain ⟨U, hU, hU1⟩ := exists_compact_mem_nhds (1 : G)
  have hL : IsCompact ((fun p : G × G => p.1⁻¹ * p.2) '' (U ×ˢ tsupport β)) :=
    (hU.prod hs).image (by fun_prop)
  have e1 : ∀ᶠ γ in 𝓝 (1 : G), ∀ h ∈ (fun p : G × G => p.1⁻¹ * p.2) '' (U ×ˢ tsupport β),
      ‖β (γ * h) - β h‖ < ε :=
    hL.eventually_forall_of_forall_eventually fun h _ => by
      have : Continuous fun p : G × G => ‖β (p.1 * p.2) - β p.2‖ := by fun_prop
      exact this.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [e1, hU1] with γ h1 hγ h
  by_cases hh : h ∈ (fun p : G × G => p.1⁻¹ * p.2) '' (U ×ˢ tsupport β)
  · exact h1 h hh
  · have a1 : β (γ * h) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      hh ⟨(γ, γ * h), ⟨hγ, hm⟩, by simp⟩
    have a2 : β h = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
      hh ⟨(1, h), ⟨mem_of_mem_nhds hU1, hm⟩, by simp⟩
    simp [a1, a2, hε]

variable {Γ : Subgroup G}

def LatticeKernelSum (Γ : Subgroup G) (β : G → ℂ) (g x : G) : ℂ := ∑' a : Γ, β (g⁻¹ * ((a : G) * x))

theorem continuous_Sf (hfin : ∀ C : Set G, IsCompact C → {a : Γ | (a : G) ∈ C}.Finite) {β : G → ℂ} (hc : Continuous β)
    (hs : HasCompactSupport β) (g : G) : Continuous (LatticeKernelSum Γ β g) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds x₀
  have hC : IsCompact ((fun p : G × G => g * p.1 * p.2⁻¹) '' (tsupport β ×ˢ V)) :=
    (hs.prod hV).image (by fun_prop)
  have key : ∀ x ∈ V, ∀ a : Γ, a ∉ (hfin _ hC).toFinset → β (g⁻¹ * ((a : G) * x)) = 0 := fun x hx a ha =>
    image_eq_zero_of_notMem_tsupport fun hm =>
      ha ((hfin _ hC).mem_toFinset.2 ⟨(g⁻¹ * ((a : G) * x), x), ⟨hm, hx⟩, by simp only; group⟩)
  have : (fun x => ∑ a ∈ (hfin _ hC).toFinset, β (g⁻¹ * ((a : G) * x))) =ᶠ[𝓝 x₀] LatticeKernelSum Γ β g := by
    filter_upwards [hV1] with x hx
    exact (tsum_eq_sum fun a ha => key x hx a ha).symm
  exact (continuous_finsetSum _ fun a _ => hc.comp (by fun_prop)).continuousAt.congr this

theorem Sf_left_invariant (β : G → ℂ) (g : G) (a : Γ) (x : G) : LatticeKernelSum Γ β g ((a : G) * x) = LatticeKernelSum Γ β g x := by
  unfold LatticeKernelSum
  exact (Equiv.mulRight a).tsum_eq (fun b : Γ => β (g⁻¹ * ((b : G) * x))) |>.symm.trans (by
    congr 1; ext b; simp [mul_assoc]) |>.symm
end unif


theorem mul_le_sq_add_sq_ennreal (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

end ArtinGaloisProofs.AutomorphicKernelBound
