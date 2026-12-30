import Mathlib

namespace AbsoluteGrothendieck.W82.Ff
open Filter Topology
noncomputable section
set_option autoImplicit false
variable {CC : Type} [NormedField CC] (𝒰 : Ultrafilter ℕ)

def ffB : Subring (ℕ → CC) where
  carrier := {f | ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖f N‖ ≤ C}
  mul_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨|C| * |D|, (hC.and hD).mono fun N h => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (h.1.trans (le_abs_self C)) (h.2.trans (le_abs_self D)) (norm_nonneg _) (abs_nonneg _)
  one_mem' := ⟨1, Eventually.of_forall fun N => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, (hC.and hD).mono fun N h => (norm_add_le _ _).trans (add_le_add h.1 h.2)⟩
  zero_mem' := ⟨0, Eventually.of_forall fun N => by simp⟩
  neg_mem' := by
    rintro f ⟨C, hC⟩
    exact ⟨C, hC.mono fun N h => by rw [Pi.neg_apply, norm_neg]; exact h⟩

def nullSequenceIdeal : Ideal (ffB (CC := CC) 𝒰) where
  carrier := {f | Tendsto (fun N => ‖(f : ℕ → CC) N‖) 𝒰 (𝓝 0)}
  add_mem' := by
    intro f g hf hg
    have h1 := hf.add hg
    rw [add_zero] at h1
    exact squeeze_zero (fun _ => norm_nonneg _) (fun N => norm_add_le (f.1 N) (g.1 N)) h1
  zero_mem' := by
    change Tendsto (fun N => ‖(0 : CC)‖) _ _
    simp
  smul_mem' := by
    rintro c f hf
    obtain ⟨C, hC⟩ := c.2
    have h1 : Tendsto (fun N => |C| * ‖f.1 N‖) 𝒰 (𝓝 0) := by simpa using hf.const_mul |C|
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hC.mono fun N hN => ?_) h1
    change ‖c.1 N * f.1 N‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hN.trans (le_abs_self C)) (norm_nonneg _)

theorem nullSequenceIdeal_isMaximal : (nullSequenceIdeal (CC := CC) 𝒰).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hIJ hx hxJ => ?_⟩
  · have h2 : Tendsto (fun _ : ℕ => (1 : ℝ)) 𝒰 (𝓝 0) := by
      have h3 : Tendsto (fun _ : ℕ => ‖(1 : CC)‖) (𝒰 : Filter ℕ) (𝓝 0) := h1
      simpa using h3
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
  · have hx' : ∃ ε > 0, ∀ᶠ N in (𝒰 : Filter ℕ), ε ≤ ‖x.1 N‖ := by
      by_contra hc
      push Not at hc
      apply hx
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      exact (hc ε hε).mono fun N hN => by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact hN
    obtain ⟨ε, hε, hxe⟩ := hx'
    let y : ffB (CC := CC) 𝒰 := ⟨fun N => (x.1 N)⁻¹, ε⁻¹, hxe.mono fun N hN => by
      rw [norm_inv]
      exact inv_anti₀ hε hN⟩
    have hxy : x * y - 1 ∈ nullSequenceIdeal 𝒰 := by
      change Tendsto (fun N => ‖x.1 N * (x.1 N)⁻¹ - 1‖) _ _
      refine tendsto_const_nhds.congr' (hxe.mono fun N hN => ?_)
      have h3 : x.1 N ≠ 0 := norm_pos_iff.mp (hε.trans_le hN)
      show (0 : ℝ) = ‖x.1 N * (x.1 N)⁻¹ - 1‖
      rw [mul_inv_cancel₀ h3, sub_self, norm_zero]
    have h4 := J.sub_mem (J.mul_mem_right y hxJ) (hIJ hxy)
    simpa using h4

abbrev boundedUltraproductField : Type := ffB (CC := CC) 𝒰 ⧸ nullSequenceIdeal (CC := CC) 𝒰

instance ffF_field : Field (boundedUltraproductField (CC := CC) 𝒰) := by
  haveI := nullSequenceIdeal_isMaximal (CC := CC) 𝒰
  exact Ideal.Quotient.field _

def ultraproductRingHomClass {K : Type} [Ring K] (φ : ℕ → (K →+* CC))
    (hb : ∀ a, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖φ N a‖ ≤ C) : K →+* boundedUltraproductField (CC := CC) 𝒰 :=
  (Ideal.Quotient.mk _).comp ((RingHom.pi φ).codRestrict (ffB 𝒰) fun a => hb a)

def constantSequenceHom : CC →+* boundedUltraproductField (CC := CC) 𝒰 :=
  (Ideal.Quotient.mk _).comp ((Pi.constRingHom ℕ CC).codRestrict (ffB 𝒰) fun c =>
    ⟨‖c‖, Eventually.of_forall fun _ => le_rfl⟩)

theorem ultraproductRingHomClass_eq {K : Type} [Ring K] (φ : ℕ → (K →+* CC))
    (hb : ∀ a, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖φ N a‖ ≤ C) (a : K) (c : CC) :
    ultraproductRingHomClass 𝒰 φ hb a = constantSequenceHom 𝒰 c ↔ Tendsto (fun N => φ N a) 𝒰 (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact Ideal.Quotient.eq

theorem constantSequenceHom_injective : Function.Injective (constantSequenceHom (CC := CC) 𝒰) := RingHom.injective (constantSequenceHom (CC := CC) 𝒰)

theorem ultraproductRingHomClass_eq' {K : Type} [Ring K] (φ : ℕ → (K →+* CC))
    (hb : ∀ a, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖φ N a‖ ≤ C) (a : K) (c : CC)
    (h : ∀ᶠ N in (𝒰 : Filter ℕ), φ N a = c) : ultraproductRingHomClass 𝒰 φ hb a = constantSequenceHom 𝒰 c :=
  (ultraproductRingHomClass_eq 𝒰 φ hb a c).mpr (tendsto_const_nhds.congr' (h.mono fun _ hN => hN.symm))

end
end AbsoluteGrothendieck.W82.Ff
