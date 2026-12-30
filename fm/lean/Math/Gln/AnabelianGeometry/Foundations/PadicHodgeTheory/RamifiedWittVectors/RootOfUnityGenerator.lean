import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.PowerMinusOneUnit
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.Main
noncomputable section
open Classical
namespace PadicSections.G.RootOfUnityGenerator
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions

variable {l : ℕ} [hl : Fact l.Prime]

set_option maxHeartbeats 1000000 in
theorem gen (k : FinitePadicSubfield l) (q : ℕ) (hq2 : 2 ≤ q) : ∃ ζ ∈ k.1, ζ ^ q = ζ ∧ ‖ζ‖ = 1 ∧
    ∀ z ∈ k.1, z ^ q = z → z ≠ 0 → ∃ i : ℕ, z = ζ ^ i := by
  have : NeZero (q - 1) := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := PadicSections.G.LocalFieldUniformizerData.rk k (q - 1))
  set ζ : ℂ_[l] := (((g : rootsOfUnity (q - 1) ℂ_[l]) : ℂ_[l]ˣ) : ℂ_[l]) with hζ
  have hζk : ζ ∈ k.1 := g.2
  have hζ1 : ζ ^ (q - 1) = 1 := by
    have h := (mem_rootsOfUnity (q - 1) ((g : rootsOfUnity (q - 1) ℂ_[l]) : ℂ_[l]ˣ)).1 (g : rootsOfUnity (q - 1) ℂ_[l]).2
    have := congrArg Units.val h
    simpa [hζ] using this
  have hqs : ∀ x : ℂ_[l], x ^ q = x ^ (q - 1) * x := by
    intro x; rw [← pow_succ]; congr 1; omega
  have hn1 : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ1
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h
  refine ⟨ζ, hζk, by rw [hqs, hζ1, one_mul], hn1, fun z hzk hzq hz0 => ?_⟩
  have hz1 : z ^ (q - 1) = 1 := by
    have : z ^ (q - 1) * z = 1 * z := by rw [← hqs, hzq, one_mul]
    exact mul_right_cancel₀ hz0 this
  let u : ℂ_[l]ˣ := Units.mk0 z hz0
  have hu : u ∈ rootsOfUnity (q - 1) ℂ_[l] := by
    rw [mem_rootsOfUnity]; ext; simp [u, hz1]
  let y : PadicSections.G.LocalFieldUniformizerData.rk k (q - 1) := ⟨⟨u, hu⟩, by show z ∈ k.1; exact hzk⟩
  obtain ⟨i, hi⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hg y)
  refine ⟨i, ?_⟩
  have := congrArg (fun w : PadicSections.G.LocalFieldUniformizerData.rk k (q - 1) => (((w : rootsOfUnity (q - 1) ℂ_[l]) : ℂ_[l]ˣ) : ℂ_[l])) hi
  simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] at this
  rw [← hζ] at this
  rw [this]; rfl
end PadicSections.G.RootOfUnityGenerator
