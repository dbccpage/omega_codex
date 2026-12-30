import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.Orthogonality
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.ValueGroup
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem T3a_bas (hG1 : G1) (N : ℕ) (y : ℂ_[l]) (hy : IsPrimitiveRoot y (l ^ (N + 1)))
    {ι : Type} [Fintype ι] (hcard : Fintype.card ι = l ^ N * (l - 1)) (v : ι → ℂ_[l]) (ex : ι → ℤ)
    (hv : ∀ i, v i ∈ PadicCyclotomicLayer l (N + 1)) (hn : ∀ i, ‖v i‖ = ‖y - 1‖ ^ ex i)
    (hex : ∀ i j : ι, ∀ t : ℤ, ex i = ex j + ((l ^ N * (l - 1) : ℕ) : ℤ) * t → i = j)
    (x : ℂ_[l]) (hx : x ∈ PadicCyclotomicLayer l (N + 1)) :
    ∃ c : ι → ℚ_[l], x = ∑ i, algebraMap ℚ_[l] ℂ_[l] (c i) * v i ∧
      ∀ i, ‖algebraMap ℚ_[l] ℂ_[l] (c i) * v i‖ ≤ ‖x‖ := by
  obtain ⟨hP0, hP1⟩ := T3a_Pbd hG1 N y hy
  have hort : ∀ c : ι → ℚ_[l], ∀ k, ‖algebraMap ℚ_[l] ℂ_[l] (c k) * v k‖ ≤
      ‖∑ i, algebraMap ℚ_[l] ℂ_[l] (c i) * v i‖ := by
    intro c k
    refine norm_mul_le_norm_sum_of_incongruent Finset.univ (fun i => algebraMap ℚ_[l] ℂ_[l] (c i)) v ex ‖y - 1‖
      ((l ^ N * (l - 1) : ℕ) : ℤ) hP0 hP1 (fun k _ => hn k) (fun i _ j _ t h => hex i j t h) ?_ k
      (Finset.mem_univ _)
    intro k _ hk
    have hck : c k ≠ 0 := fun h => hk (by simp [h])
    exact exists_norm_algebraMap_eq_zpow hG1 N y hy (c k) hck
  let w : ι → PadicCyclotomicLayer l (N + 1) := fun i => ⟨v i, hv i⟩
  have hvne : ∀ i, v i ≠ 0 := fun i h => by
    have := hn i; rw [h, norm_zero] at this; exact (zpow_pos hP0 _).ne' this.symm
  have hli : LinearIndependent ℚ_[l] w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ j, algebraMap ℚ_[l] ℂ_[l] (g j) * v j = 0 := by
      have := congrArg (fun u : PadicCyclotomicLayer l (N + 1) => (u : ℂ_[l])) hg
      simpa [w, Algebra.smul_def] using this
    have := hort g i
    rw [hg', norm_zero] at this
    have h2 : algebraMap ℚ_[l] ℂ_[l] (g i) * v i = 0 := norm_le_zero_iff.1 this
    rcases mul_eq_zero.1 h2 with h | h
    · exact (algebraMap ℚ_[l] ℂ_[l]).injective (by simpa using h)
    · exact absurd h (hvne i)
  have hfr := ((hG1 l).1 N y hy).2.2
  have hpos : 0 < Module.finrank ℚ_[l] (PadicCyclotomicLayer l (N + 1)) := by
    rw [hfr]
    have := (Fact.out : l.Prime).one_lt
    exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have : FiniteDimensional ℚ_[l] (PadicCyclotomicLayer l (N + 1)) := Module.finite_of_finrank_pos hpos
  have hspan : Submodule.span ℚ_[l] (Set.range w) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, hfr, hcard]
  have hmem : (⟨x, hx⟩ : PadicCyclotomicLayer l (N + 1)) ∈ Submodule.span ℚ_[l] (Set.range w) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[l]).1 hmem
  have hx' : x = ∑ i, algebraMap ℚ_[l] ℂ_[l] (c i) * v i := by
    have := congrArg (fun u : PadicCyclotomicLayer l (N + 1) => (u : ℂ_[l])) hc
    simpa [w, Algebra.smul_def] using this.symm
  refine ⟨c, hx', fun i => ?_⟩
  rw [hx']
  exact hort c i

end PadicSections.G.SectionDatumSenTheory
