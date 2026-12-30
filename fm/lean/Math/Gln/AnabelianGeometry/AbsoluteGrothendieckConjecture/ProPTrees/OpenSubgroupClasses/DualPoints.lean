import Mathlib

namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
noncomputable section

theorem exists_dual_points_basis {K X : Type} [Field K] (V : Submodule K (X → K)) [FiniteDimensional K V] :
    ∃ (r : ℕ) (x : Fin r → X) (χ : Fin r → V),
      (∀ i j, (χ i : X → K) (x j) = if j = i then 1 else 0) ∧
        ∀ v : V, v = ∑ j, (v : X → K) (x j) • χ j := by
  classical
  let ev : X → Module.Dual K V := fun x => (LinearMap.proj x).comp V.subtype
  have hev : ∀ x (v : V), ev x v = (v : X → K) x := fun _ _ => rfl
  have hspan : Submodule.span K (Set.range ev) = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    obtain ⟨v, rfl⟩ := (Module.evalEquiv K V).surjective φ
    apply hφ0
    have hv : v = 0 := by
      ext x
      have h1 := hle (Submodule.subset_span ⟨x, rfl⟩)
      rw [LinearMap.mem_ker] at h1
      simpa [Module.evalEquiv_apply, Module.Dual.eval_apply, hev] using h1
    rw [hv, map_zero]
  obtain ⟨b, hb, hbspan, hbli⟩ := exists_linearIndependent K (Set.range ev)
  have hbfin : b.Finite := hbli.setFinite
  have : Fintype b := hbfin.fintype
  let B := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hspan])
  let e := Fintype.equivFin b
  let B' := B.reindex e
  have hB' : ∀ j, (B' j : Module.Dual K V) ∈ Set.range ev := by
    intro j
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact hb (e.symm j).2
  choose x hx using hB'
  let D := B'.dualBasis
  let χ : Fin (Fintype.card b) → V := fun i => (Module.evalEquiv K V).symm (D i)
  have hχ : ∀ i (f : Module.Dual K V), f (χ i) = D i f := by
    intro i f
    have h1 : Module.evalEquiv K V (χ i) = D i := (Module.evalEquiv K V).apply_symm_apply _
    rw [← h1]; rfl
  refine ⟨Fintype.card b, x, χ, fun i j => ?_, fun v => ?_⟩
  · rw [← hev, hx, hχ, Module.Basis.dualBasis_apply_self]
  · apply (Module.evalEquiv K V).injective
    rw [map_sum]
    conv_lhs => rw [← D.sum_repr (Module.evalEquiv K V v)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.Basis.dualBasis_repr, map_smul]
    have h2 : Module.evalEquiv K V (χ j) = D j := (Module.evalEquiv K V).apply_symm_apply _
    rw [h2, ← hx]
    rfl
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
