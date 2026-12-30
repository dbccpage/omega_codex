import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

namespace LatticeOperatorAmGm

open Module

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

private lemma exists_int_det_restrictScalars {Λ : AddSubgroup W} [DiscreteTopology Λ]
    (hs : Submodule.span ℝ (Λ : Set W) = ⊤) (f : W →ₗ[ℂ] W) (hl : ∀ l ∈ Λ, f l ∈ Λ) :
    ∃ m : ℤ, LinearMap.det (f.restrictScalars ℝ) = m := by
  let L : Submodule ℤ W := Λ.toIntSubmodule
  have : DiscreteTopology L := ‹DiscreteTopology Λ›
  have : IsZLattice ℝ L := ⟨by simpa [L] using hs⟩
  let bZ := Module.Free.chooseBasis ℤ L
  let b := bZ.ofZLatticeBasis ℝ L
  have hm : ∀ j, f (bZ j) ∈ L := fun j => hl _ (bZ j).2
  let M : Matrix (Module.Free.ChooseBasisIndex ℤ L) (Module.Free.ChooseBasisIndex ℤ L) ℤ :=
    fun i j => bZ.repr ⟨f (bZ j), hm j⟩ i
  refine ⟨M.det, ?_⟩
  have hM : LinearMap.toMatrix b b (f.restrictScalars ℝ) = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have h := Basis.ofZLatticeBasis_repr_apply ℝ L bZ ⟨f (bZ j), hm j⟩ i
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    simpa [b, M, Basis.ofZLatticeBasis_apply] using h
  rw [← LinearMap.det_toMatrix b, hM, ← RingHom.map_det]
  rfl

end LatticeOperatorAmGm

open LatticeOperatorAmGm in
theorem traceAmGmLemmas_holds : TraceAmGmLemmasOf := by
  intro _
  refine ⟨?_⟩
  intro W _ _ _ Λ _ hs α hp hi hl ht
  have hT : (α : W →ₗ[ℂ] W).IsSymmetric := hp.isSymmetric
  set n := Module.finrank ℂ W with hn
  let ev := hT.eigenvalues hn.symm
  let e := hT.eigenvectorBasis hn.symm
  have happ : ∀ i, α (e i) = (ev i : ℂ) • e i := fun i => hT.apply_eigenvectorBasis hn.symm i
  have hnn : ∀ i, 0 ≤ ev i := fun i => (hp.toLinearMap).nonneg_eigenvalues hn.symm i
  have hpos : ∀ i, 0 < ev i := by
    intro i
    refine lt_of_le_of_ne (hnn i) (fun h0 => ?_)
    have h1 : α (e i) = α 0 := by rw [happ, ← h0]; simp
    have h2 := e.orthonormal.ne_zero i
    exact h2 (hi h1)
  have htr : ∑ i, ev i ≤ n := by
    rw [← hT.re_trace_eq_sum_eigenvalues hn.symm]
    exact ht
  obtain ⟨m, hm⟩ := exists_int_det_restrictScalars hs (α : W →ₗ[ℂ] W) hl
  have hdet : LinearMap.det ((α : W →ₗ[ℂ] W).restrictScalars ℝ) = (∏ i, ev i) ^ 2 := by
    rw [LinearMap.det_restrictScalars, hT.det_eq_prod_eigenvalues hn.symm,
      Algebra.norm_complex_apply, map_prod]
    simp [Complex.normSq_ofReal, Finset.prod_mul_distrib, sq, ev]
  have hP : 0 < ∏ i, ev i := Finset.prod_pos fun i _ => hpos i
  have hge : 1 ≤ ∏ i, ev i := by
    have h1 : (0 : ℝ) < m := by rw [← hm, hdet]; positivity
    have h2 : (1 : ℝ) ≤ m := by
      have : (0 : ℤ) < m := by exact_mod_cast h1
      exact_mod_cast this
    have h3 : 1 ≤ (∏ i, ev i) ^ 2 := by rw [← hdet, hm]; exact h2
    nlinarith
  have hlog : 0 ≤ ∑ i, Real.log (ev i) := by
    rw [← Real.log_prod (fun i _ => (hpos i).ne')]
    exact Real.log_nonneg hge
  have hall : ∀ i, ev i = 1 := by
    by_contra h
    obtain ⟨j, hj⟩ := not_forall.mp h
    have hlt : ∑ i, Real.log (ev i) < ∑ i, (ev i - 1) :=
      Finset.sum_lt_sum (fun i _ => Real.log_le_sub_one_of_pos (hpos i))
        ⟨j, Finset.mem_univ _, Real.log_lt_sub_one_of_pos (hpos j) hj⟩
    have hsum : ∑ i, (ev i - 1) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    linarith
  apply ContinuousLinearMap.coe_injective
  apply e.toBasis.ext
  intro i
  simp [e, ev, hall]

end AbcNumberFields.Torelli
