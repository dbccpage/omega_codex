import Mathlib
noncomputable section
open Classical Module
namespace PadicSections.G.LocalCurveModels

theorem linearIndependent_powerSeries_map_algebraMap {κ B ι : Type} [Field κ] [Field B] [Algebra κ B] {p : ι → PowerSeries κ} (hp : LinearIndependent κ p) :
    LinearIndependent B (fun i => PowerSeries.map (algebraMap κ B) (p i)) := by
  rw [linearIndependent_iff'] at hp ⊢
  intro s g hg i hi
  let W : Submodule κ B := Submodule.span κ (g '' (s : Set ι))
  have : FiniteDimensional κ W := FiniteDimensional.span_of_finite κ (s.finite_toSet.image g)
  let bW := Basis.ofVectorSpace κ W
  haveI : Finite (Basis.ofVectorSpaceIndex κ W) := Module.Finite.finite_basis bW
  haveI : Fintype (Basis.ofVectorSpaceIndex κ W) := Fintype.ofFinite _
  have hmem : ∀ i ∈ s, g i ∈ W := fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  let a : ι → Basis.ofVectorSpaceIndex κ W → κ := fun i k => if h : g i ∈ W then bW.repr ⟨g i, h⟩ k else 0
  have hga : ∀ i ∈ s, g i = ∑ k, a i k • (bW k : B) := by
    intro i hi
    have h2 := congrArg Subtype.val (bW.sum_repr ⟨g i, hmem i hi⟩)
    simp only [a, dif_pos (hmem i hi)]
    rw [Submodule.coe_sum] at h2
    simpa [Submodule.coe_smul] using h2.symm
  have hliW : LinearIndependent κ (fun k => (bW k : B)) := bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  rw [linearIndependent_iff'] at hliW
  have hcoef : ∀ k n, ∑ i ∈ s, a i k * PowerSeries.coeff n (p i) = 0 := by
    intro k n
    have h0 := congrArg (PowerSeries.coeff n) hg
    simp only [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, map_zero] at h0
    have h1 : ∑ i ∈ s, g i * algebraMap κ B (PowerSeries.coeff n (p i)) =
        ∑ k', (∑ i ∈ s, a i k' * PowerSeries.coeff n (p i)) • (bW k' : B) := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [hga i hi])]
      simp only [Finset.sum_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]; ring
    rw [h1] at h0
    exact hliW Finset.univ _ h0 k (Finset.mem_univ _)
  have hz : ∀ k, ∀ i ∈ s, a i k = 0 := by
    intro k
    apply hp s (fun i => a i k)
    ext n
    simp only [map_sum, PowerSeries.coeff_smul, smul_eq_mul, map_zero]
    exact hcoef k n
  rw [hga i hi]
  simp [hz _ i hi]
end PadicSections.G.LocalCurveModels
