import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltrafilterLimits.Uniqueness
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.UltrafilterLimitPlace
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.UltrafilterValuesUnderAction PadicSections.G.UltrafilterValuesFiniteExtension PadicSections.G.UltrafilterLimitExistence PadicSections.G.UltrafilterLimitUniqueness
open PadicSections.G.ArtinSchreierPicard (Val Ac)

section R
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (Q : ℕ → HPlace Ω F) (𝒰 : Ultrafilter ℕ)

def R (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (d : ℕ)
    (hAc : Ac b.j k τ) (hd : ∀ n, {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.encard ≤ d) : ValuationSubring F where
  carrier := {x | ∃ y, Lim b Q 𝒰 x y}
  mul_mem' {x x'} hx hx' := by
    obtain ⟨y, h⟩ := hx
    obtain ⟨y', h'⟩ := hx'
    exact ⟨_, lim_mul b Q 𝒰 h h'⟩
  one_mem' := ⟨_, by simpa using lim_const b Q 𝒰 (1 : Ω)⟩
  add_mem' {x x'} hx hx' := by
    obtain ⟨y, h⟩ := hx
    obtain ⟨y', h'⟩ := hx'
    exact ⟨_, lim_add b Q 𝒰 h h'⟩
  zero_mem' := ⟨_, by simpa using lim_const b Q 𝒰 (0 : Ω)⟩
  neg_mem' {x} hx := by
    obtain ⟨y, h⟩ := hx
    exact ⟨_, lim_neg b Q 𝒰 h⟩
  mem_or_inv_mem' x := lim_or b Q 𝒰 k τ d hAc hd x

theorem lim_mem (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (d : ℕ)
    (hAc : Ac b.j k τ) (hd : ∀ n, {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.encard ≤ d) {x : F} {y : ℂ_[l]} (h : Lim b Q 𝒰 x y) : y ∈ b.j.range := by
  obtain ⟨k', hk'⟩ := vals_in b k τ d Q hAc hd x
  obtain ⟨g, hg, ht⟩ := h
  have hy : y ∈ k'.1 := (PadicSections.G.LocalFieldUniformizerData.U0_of l k').1.mem_of_tendsto ht (hg.mono fun n hn => hk' n _ hn)
  have := k'.2
  have halg : IsAlgebraic ℚ_[l] (⟨y, hy⟩ : k'.1) := Algebra.IsAlgebraic.isAlgebraic _
  exact (b.ok.2.2.2 y).2 ((IntermediateField.isAlgebraic_iff).1 halg)

theorem ne_top (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (d : ℕ)
    (hAc : Ac b.j k τ) (hd : ∀ n, {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.encard ≤ d) : R b Q 𝒰 k τ d hAc hd ≠ ⊤ := by
  intro htop
  obtain ⟨t, ht, -⟩ := hAc.ff.2.1.2.1
  have hmem : ∀ z : F, ∃ y, Lim b Q 𝒰 z y := fun z => by
    have : z ∈ R b Q 𝒰 k τ d hAc hd := by rw [htop]; exact ValuationSubring.mem_top z
    exact this
  obtain ⟨y, hy⟩ := hmem t
  obtain ⟨c0, hc0⟩ := lim_mem b Q 𝒰 k τ d hAc hd hy
  have hu0 : t - algebraMap Ω F c0 ≠ 0 := by
    intro h
    apply ht
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap c0
  have hul : Lim b Q 𝒰 (t - algebraMap Ω F c0) 0 := by
    have := lim_add b Q 𝒰 hy (lim_const b Q 𝒰 (-c0))
    rw [map_neg, map_neg, hc0, add_neg_cancel, ← sub_eq_add_neg] at this
    exact this
  obtain ⟨y', hy'⟩ := hmem (t - algebraMap Ω F c0)⁻¹
  have h1 := lim_mul b Q 𝒰 hul hy'
  rw [mul_inv_cancel₀ hu0, zero_mul] at h1
  have h2 := lim_const b Q 𝒰 (1 : Ω)
  rw [map_one, map_one] at h2
  exact zero_ne_one (lim_unique b Q 𝒰 h1 h2)

def P (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (d : ℕ)
    (hAc : Ac b.j k τ) (hd : ∀ n, {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.encard ≤ d) : HPlace Ω F := ⟨R b Q 𝒰 k τ d hAc hd, fun c => ⟨_, lim_const b Q 𝒰 c⟩, ne_top b Q 𝒰 k τ d hAc hd⟩

end R
end PadicSections.G.UltrafilterLimitPlace

namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.UltrafilterValuesUnderAction PadicSections.G.UltrafilterLimitExistence PadicSections.G.UltrafilterLimitUniqueness PadicSections.G.UltrafilterLimitPlace
open PadicSections.G.ArtinSchreierPicard (Val Ac)

theorem ul_holds₂ : BoundedDegreePointsHaveLimits := by
  intro l _ Ω κ F _ _ _ _ b k τ d Q 𝒰 hAc hd
  refine ⟨P b Q 𝒰 k τ d hAc hd, fun x c hxc => ?_⟩
  by_cases hu0 : x - algebraMap Ω F c = 0
  · refine Filter.Eventually.of_forall fun n => ⟨c, ?_, by simp⟩
    show (Q n).1.valuation (x - algebraMap Ω F c) < 1
    rw [hu0, map_zero]; exact zero_lt_one
  · have hR : (R b Q 𝒰 k τ d hAc hd).valuation (x - algebraMap Ω F c) < 1 := hxc
    have hinv : (x - algebraMap Ω F c)⁻¹ ∉ R b Q 𝒰 k τ d hAc hd := ((valuation_lt_one_iff_eq_zero_or_inv_notMem₂₇ _ _).1 hR).resolve_left hu0
    have hmem : x - algebraMap Ω F c ∈ R b Q 𝒰 k τ d hAc hd :=
      (ValuationSubring.valuation_le_one_iff _ _).1 hR.le
    obtain ⟨y, hy⟩ := hmem
    have hy0 : y = 0 := by
      by_contra h
      exact hinv ⟨_, lim_inv b Q 𝒰 hy h⟩
    subst hy0
    obtain ⟨g, hg, ht⟩ := hy
    have hsmall : ∀ᶠ n in (𝒰 : Filter ℕ), ‖b.j (g n)‖ < 1 := by
      have := ht.norm
      rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hg, hsmall] with n h1 h2
    refine ⟨g n + c, ?_, ?_⟩
    · have := val_add (Q n) h1 (val_const (Q n) c)
      rwa [sub_add_cancel] at this
    · simpa using h2

end PadicSections.G.LocalCurveModels.X
