import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.NonvanishingPoint

noncomputable section

namespace PadicSections
namespace G

open TensorProduct

theorem tensor_eq_zero_or_eq_zero_of_isAlgClosed (k K L : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Field L] [Algebra k L] (f g : K ⊗[k] L) (hfg : f * g = 0) : f = 0 ∨ g = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨hf, hg⟩ := hne
  let b := Module.Free.chooseBasis k K
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b f
  obtain ⟨d, rfl⟩ := TensorProduct.eq_repr_basis_left b g
  obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
    by_contra h; push Not at h; apply hf; simp [Finsupp.sum, h]
  obtain ⟨j0, hj0⟩ : ∃ j, d j ≠ 0 := by
    by_contra h; push Not at h; apply hg; simp [Finsupp.sum, h]
  let T : Finset L := c.support.image c ∪ d.support.image d
  let R : Subalgebra k L := Algebra.adjoin k (T : Set L)
  haveI : Algebra.FiniteType k R := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  have hc : ∀ i ∈ c.support, c i ∈ R := fun i hi =>
    Algebra.subset_adjoin (by simp [T]; exact Or.inl ⟨i, Finsupp.mem_support_iff.1 hi, rfl⟩)
  have hd : ∀ j ∈ d.support, d j ∈ R := fun j hj =>
    Algebra.subset_adjoin (by simp [T]; exact Or.inr ⟨j, Finsupp.mem_support_iff.1 hj, rfl⟩)
  let cR : _ → R := fun i => if h : c i ∈ R then ⟨c i, h⟩ else 0
  let dR : _ → R := fun i => if h : d i ∈ R then ⟨d i, h⟩ else 0
  let f' : K ⊗[k] R := c.support.sum fun i => b i ⊗ₜ cR i
  let g' : K ⊗[k] R := d.support.sum fun i => b i ⊗ₜ dR i
  let j : K ⊗[k] R →ₐ[k] K ⊗[k] L := Algebra.TensorProduct.map (AlgHom.id k K) R.val
  have hjinj : Function.Injective j := by
    have : (j : K ⊗[k] R → K ⊗[k] L) = LinearMap.lTensor K R.val.toLinearMap := by
      funext x; induction x with
      | zero => simp
      | tmul x y => simp [j]
      | add x y hx hy => simp [hx, hy]
    rw [this]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hjf : j f' = c.sum fun i n => b i ⊗ₜ n := by
    simp only [f', map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [j, cR, hc i hi]
  have hjg : j g' = d.sum fun i n => b i ⊗ₜ n := by
    simp only [g', map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [j, dR, hd i hi]
  have h0 : f' * g' = 0 := hjinj (by rw [map_mul, hjf, hjg, hfg, map_zero])
  have hne0 : cR i0 * dR j0 ≠ 0 := by
    have h1 : cR i0 ≠ 0 := by
      simp only [cR, dif_pos (hc i0 (Finsupp.mem_support_iff.2 hi0))]
      exact fun h => hi0 (congrArg Subtype.val h)
    have h2 : dR j0 ≠ 0 := by
      simp only [dR, dif_pos (hd j0 (Finsupp.mem_support_iff.2 hj0))]
      exact fun h => hj0 (congrArg Subtype.val h)
    exact mul_ne_zero h1 h2
  obtain ⟨φ, hφ⟩ := exists_algHom_apply_ne_zero_of_finiteType₂ k R _ hne0
  let Θ : K ⊗[k] R →ₐ[k] K :=
    (Algebra.TensorProduct.rid k k K).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k K) φ)
  have hΘ : ∀ (s : Finset _) (e : _ → R), Θ (s.sum fun i => b i ⊗ₜ e i) =
      s.sum fun i => φ (e i) • b i := by
    intro s e; simp [Θ, map_sum]
  have hm : Θ f' * Θ g' = 0 := by rw [← map_mul, h0, map_zero]
  rw [map_mul φ] at hφ
  rcases mul_eq_zero.1 hm with h | h
  · rw [hΘ] at h
    have := (linearIndependent_iff'.1 b.linearIndependent) c.support (fun i => φ (cR i)) h i0
      (Finsupp.mem_support_iff.2 hi0)
    exact hφ (by simp [this])
  · rw [hΘ] at h
    have := (linearIndependent_iff'.1 b.linearIndependent) d.support (fun i => φ (dR i)) h j0
      (Finsupp.mem_support_iff.2 hj0)
    exact hφ (by simp [this])

theorem isDomain_tensorProduct_of_isAlgClosed₂ (k K L : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Field L] [Algebra k L] : IsDomain (K ⊗[k] L) := by
  have : NoZeroDivisors (K ⊗[k] L) := ⟨fun h => tensor_eq_zero_or_eq_zero_of_isAlgClosed k K L _ _ h⟩
  have : Nontrivial (K ⊗[k] L) := by
    have hinj : Function.Injective
        (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] L) := by
      have := Module.Flat.lTensor_preserves_injective_linearMap (M := K)
        (Algebra.linearMap k L) (algebraMap k L).injective
      intro x y hxy
      apply (TensorProduct.rid k K).symm.injective
      apply this
      simpa using hxy
    exact hinj.nontrivial
  exact NoZeroDivisors.to_isDomain _

end G
end PadicSections
