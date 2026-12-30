import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltrafilterLimits.ValuesInFiniteExtension
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.UltrafilterLimitExistence
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.UltrafilterValuesUnderAction PadicSections.G.UltrafilterValuesFiniteExtension
open PadicSections.G.ArtinSchreierPicard (Val Ac)

variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ) (Q : ℕ → HPlace Ω F) (𝒰 : Ultrafilter ℕ)

def Lim (x : F) (y : ℂ_[l]) : Prop := ∃ g : ℕ → Ω, (∀ᶠ n in (𝒰 : Filter ℕ), Val (Q n) x (g n)) ∧
  Tendsto (fun n => b.j (g n)) (𝒰 : Filter ℕ) (𝓝 y)

theorem lim_of (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (d : ℕ) (hAc : Ac b.j k τ)
    (hd : ∀ n, {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.encard ≤ d) (x : F)
    (hS : {n | ∃ c, Val (Q n) x c ∧ ‖b.j c‖ ≤ 1} ∈ (𝒰 : Filter ℕ)) : ∃ y, Lim b Q 𝒰 x y := by
  obtain ⟨k', hk'⟩ := vals_in b k τ d Q hAc hd x
  let g : ℕ → Ω := fun n => if h : ∃ c, Val (Q n) x c ∧ ‖b.j c‖ ≤ 1 then Classical.choose h else 0
  have hg : ∀ n, b.j (g n) ∈ {c | c ∈ k'.1 ∧ ‖c‖ ≤ 1} := by
    intro n
    by_cases h : ∃ c, Val (Q n) x c ∧ ‖b.j c‖ ≤ 1
    · simp only [g, dif_pos h]
      exact ⟨hk' n _ (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
    · simp only [g, dif_neg h, map_zero]
      exact ⟨k'.1.zero_mem, by rw [norm_zero]; exact zero_le_one⟩
  have hcpt := (PadicSections.G.LocalFieldUniformizerData.U0_of l k').2.1
  obtain ⟨y, -, hy⟩ := hcpt.ultrafilter_le_nhds (𝒰.map fun n => b.j (g n)) (by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' hg))
  refine ⟨y, g, ?_, ?_⟩
  · filter_upwards [hS] with n hn
    simp only [g, dif_pos hn]
    exact (Classical.choose_spec hn).1
  · rw [Ultrafilter.coe_map] at hy; exact hy

theorem lim_or (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (d : ℕ) (hAc : Ac b.j k τ)
    (hd : ∀ n, {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.encard ≤ d) (x : F) :
    (∃ y, Lim b Q 𝒰 x y) ∨ ∃ y, Lim b Q 𝒰 x⁻¹ y := by
  by_cases hS : {n | ∃ c, Val (Q n) x c ∧ ‖b.j c‖ ≤ 1} ∈ (𝒰 : Filter ℕ)
  · exact Or.inl (lim_of b Q 𝒰 k τ d hAc hd x hS)
  · right
    apply lim_of b Q 𝒰 k τ d hAc hd
    have hc : {n | ∃ c, Val (Q n) x c ∧ ‖b.j c‖ ≤ 1}ᶜ ∈ 𝒰 := Ultrafilter.compl_mem_iff_notMem.2 hS
    refine Filter.mem_of_superset (Ultrafilter.mem_coe.2 hc) ?_
    intro n hn
    have := hAc.ff.1
    by_cases hx : x ∈ (Q n).1
    · obtain ⟨c, hc⟩ := PadicSections.G.LocalCurveModels.Q.DeL.exists_value_of_deg_one (Q n) (PadicSections.G.HR.place_deg_eq_one hAc.ff.2.1 (Q n)) hx
      have hn' : ¬ ‖b.j c‖ ≤ 1 := fun h => hn ⟨c, hc, h⟩
      have hc0 : c ≠ 0 := by rintro rfl; simp at hn'
      refine ⟨c⁻¹, val_inv (Q n) hc hc0, ?_⟩
      rw [map_inv₀, norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hn'))
    · exact ⟨0, val_inv_of_not_mem (Q n) hx, by simp⟩

end PadicSections.G.UltrafilterLimitExistence
