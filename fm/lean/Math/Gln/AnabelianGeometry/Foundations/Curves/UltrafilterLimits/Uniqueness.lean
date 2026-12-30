import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltrafilterLimits.Existence
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.UltrafilterLimitUniqueness
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.UltrafilterValuesUnderAction PadicSections.G.UltrafilterValuesFiniteExtension PadicSections.G.UltrafilterLimitExistence
open PadicSections.G.ArtinSchreierPicard (Val Ac)

variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (Q : ℕ → HPlace Ω F) (𝒰 : Ultrafilter ℕ)

theorem lim_const (c : Ω) : Lim b Q 𝒰 (algebraMap Ω F c) (b.j c) :=
  ⟨fun _ => c, Filter.Eventually.of_forall fun n => val_const (Q n) c, tendsto_const_nhds⟩

theorem lim_add {x x' : F} {y y' : ℂ_[l]} (h : Lim b Q 𝒰 x y) (h' : Lim b Q 𝒰 x' y') :
    Lim b Q 𝒰 (x + x') (y + y') := by
  obtain ⟨g, hg, ht⟩ := h
  obtain ⟨g', hg', ht'⟩ := h'
  refine ⟨fun n => g n + g' n, ?_, ?_⟩
  · filter_upwards [hg, hg'] with n h1 h2 using val_add (Q n) h1 h2
  · simpa only [map_add] using ht.add ht'

theorem lim_mul {x x' : F} {y y' : ℂ_[l]} (h : Lim b Q 𝒰 x y) (h' : Lim b Q 𝒰 x' y') :
    Lim b Q 𝒰 (x * x') (y * y') := by
  obtain ⟨g, hg, ht⟩ := h
  obtain ⟨g', hg', ht'⟩ := h'
  refine ⟨fun n => g n * g' n, ?_, ?_⟩
  · filter_upwards [hg, hg'] with n h1 h2 using val_mul (Q n) h1 h2
  · simpa only [map_mul] using ht.mul ht'

theorem lim_neg {x : F} {y : ℂ_[l]} (h : Lim b Q 𝒰 x y) : Lim b Q 𝒰 (-x) (-y) := by
  have := lim_mul b Q 𝒰 (lim_const b Q 𝒰 (-1)) h
  simpa using this

theorem lim_inv {x : F} {y : ℂ_[l]} (h : Lim b Q 𝒰 x y) (hy : y ≠ 0) : Lim b Q 𝒰 x⁻¹ y⁻¹ := by
  obtain ⟨g, hg, ht⟩ := h
  have hne : ∀ᶠ n in (𝒰 : Filter ℕ), b.j (g n) ≠ 0 := ht.eventually_ne hy
  refine ⟨fun n => (g n)⁻¹, ?_, ?_⟩
  · filter_upwards [hg, hne] with n h1 h2
    exact val_inv (Q n) h1 (fun h => h2 (by rw [h, map_zero]))
  · simpa only [map_inv₀] using ht.inv₀ hy

theorem lim_unique {x : F} {y y' : ℂ_[l]} (h : Lim b Q 𝒰 x y) (h' : Lim b Q 𝒰 x y') : y = y' := by
  obtain ⟨g, hg, ht⟩ := h
  obtain ⟨g', hg', ht'⟩ := h'
  have heq : ∀ᶠ n in (𝒰 : Filter ℕ), b.j (g' n) = b.j (g n) := by
    filter_upwards [hg, hg'] with n h1 h2
    rw [PadicSections.G.LocalCurveModels.Q.DeL.place_value_unique₃ _ h1 h2]
  exact tendsto_nhds_unique ht (ht'.congr' heq)

end PadicSections.G.UltrafilterLimitUniqueness
