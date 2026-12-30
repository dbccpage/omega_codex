import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem cyclicCover_linearIndependent_pow {k F E : Type u} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] {l : ℕ} (hl : 0 < l)
    (c : CycCov (k := k) (F := F) l E) (h : ℕ → F)
    (hs : ∑ i ∈ Finset.range l, c.y ^ i * algebraMap F E (h i) = 0) : ∀ i, i < l → h i = 0 := by
  have hfin : Module.Finite F E := Module.finite_of_finrank_pos (c.deg ▸ hl)
  have hy : IsIntegral F c.y := IsIntegral.of_finite F c.y
  have htop : IntermediateField.adjoin F {c.y} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ (IntermediateField.adjoin F {c.y}).toSubalgebra :=
      IntermediateField.algebra_adjoin_le_adjoin F {c.y} (c.gen ▸ Algebra.mem_top)
    exact hx
  have hdeg : (minpoly F c.y).natDegree = l := by
    rw [← IntermediateField.adjoin.finrank hy, htop, IntermediateField.finrank_top', c.deg]
  have hLI := Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := F) c.y)
  have hs' : ∑ i ∈ Finset.range (minpoly F c.y).natDegree, c.y ^ i * algebraMap F E (h i) = 0 := by
    rw [hdeg]; exact hs
  rw [Finset.sum_range] at hs'
  intro i hi
  have := hLI (fun j => h j) (by
    rw [← hs']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]) ⟨i, by omega⟩
  exact this

theorem cyclicCoverFormsIndepCoprimeImplication_holds (q : ℕ) : CyclicCoverFormsIndepCoprimeImplication.{u} q := by
  intro hPl hSep hSp hDt k F E _ _ _ _ _ _ _ _ _ hq hF hE l hl hcop c θ hθ
  obtain ⟨V, t, ht⟩ := hPl k F hq hF
  choose h hh using fun i => hSp k F hq hF V t ht (θ i)
  have hinj := hSep k F E hq hF hE l hl hcop c.deg
  have hP : pull E (dd (k := k) t) ≠ 0 := by
    intro h0
    apply hDt k F hq hF V t ht
    apply hinj
    rw [h0, map_zero]
  have hps : ∀ i, c.y ^ i • pull E (θ i) = (c.y ^ i * algebraMap F E (h i)) • pull E (dd (k := k) t) := by
    intro i
    rw [hh i, LinearMap.map_smul, ← algebraMap_smul E (h i), smul_smul]
  simp only [hps, ← Finset.sum_smul, smul_eq_zero, hP, or_false] at hθ
  intro i hi
  rw [hh i, cyclicCover_linearIndependent_pow hl c h hθ i hi, zero_smul]

end Z
end PadicSections
