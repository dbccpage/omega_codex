import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.PositiveDefinite.PureDivisibility

namespace PadicSections.G.SaturationDenominatorBound

open PadicSections.G.PureSubgroupDivisibility

variable {H : Type} [AddCommGroup H]

theorem sat_bound {q : QuadraticMap ℤ H ℤ} (hq : q.PosDef) {m : ℕ} (v : Fin m → H)
    (hv : LinearIndependent ℤ v) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x : H, ∀ n : ℤ, n ≠ 0 → n • x ∈ Submodule.span ℤ (Set.range v) →
      d • x ∈ Submodule.span ℤ (Set.range v) := by
  set B := QuadraticMap.polarBilin q with hB
  let G : Matrix (Fin m) (Fin m) ℤ := fun i j => B (v i) (v j)
  have hGa : ∀ a : Fin m → ℤ, ∀ i, (G.mulVec a) i = B (v i) (∑ j, a j • v j) := by
    intro a i
    simp only [Matrix.mulVec, dotProduct, map_sum, map_zsmul, smul_eq_mul, G]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply ha0
    set y := ∑ j, a j • v j
    have h1 : ∀ i, B (v i) y = 0 := fun i => by rw [← hGa, ha]; rfl
    have h2 : B y y = 0 := by
      have : B y y = ∑ i, a i * B (v i) y := by
        calc B y y = ∑ i, B (a i • v i) y := LinearMap.map_sum₂ _ _ _ _
          _ = ∑ i, a i * B (v i) y := by simp
      rw [this]; simp [h1]
    have h3 : q y = 0 := by
      have : B y y = 2 * q y := by
        rw [hB, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul]
        ring
      omega
    have hy : y = 0 := q_eq_zero hq h3
    funext j
    exact Fintype.linearIndependent_iff.mp hv a hy j
  refine ⟨G.det, hdet, fun x n hn hx => ?_⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  let bv : Fin m → ℤ := fun i => B (v i) x
  have hGab : G.mulVec a = n • bv := by
    funext i
    rw [hGa, ha, map_zsmul]
    rfl
  set c := G.adjugate.mulVec bv
  have hdc : G.det • a = n • c := by
    have := congrArg G.adjugate.mulVec hGab
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at this
    exact this
  have hxc : n • (G.det • x) = n • ∑ j, c j • v j := by
    rw [smul_comm, ← ha, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← mul_smul, ← mul_smul]
    congr 1
    have := congrFun hdc j
    simpa using this
  have hz : n • (G.det • x - ∑ j, c j • v j) = 0 := by rw [smul_sub, hxc, sub_self]
  have := tf hq hn hz
  rw [sub_eq_zero.mp this]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

end PadicSections.G.SaturationDenominatorBound
