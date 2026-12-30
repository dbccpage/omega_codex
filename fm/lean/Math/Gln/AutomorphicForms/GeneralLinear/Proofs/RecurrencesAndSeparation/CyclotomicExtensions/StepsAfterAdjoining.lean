import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

namespace GeneralLinearForms.Proofs₂.StepsAfterAdjoiningRoots

open Polynomial

section pure
variable {k L k' L' : Type} [Field k] [Field L] [Field k'] [Field L'] [Algebra k L] [Algebra L L'] [Algebra k L']
  [Algebra k k'] [Algebra k' L'] [IsScalarTower k L L'] [IsScalarTower k k' L']

theorem rk [FiniteDimensional k L] (hs : Submodule.span k' (Set.range (algebraMap L L')) = ⊤) :
    Module.finrank k' L' ≤ Module.finrank k L := by
  classical
  let b := Module.finBasis k L
  have h1 : Submodule.span k' (Set.range fun i => algebraMap L L' (b i)) = ⊤ := by
    rw [eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : algebraMap L L' (b.repr x i • b i) = algebraMap k k' (b.repr x i) • algebraMap L L' (b i) := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 := finrank_range_le_card (R := k') fun i => algebraMap L L' (b i)
  rw [Set.finrank, h1, finrank_top, Fintype.card_fin] at h2
  exact h2

theorem normal_of_span_range_algebraMap_eq_top [FiniteDimensional k L] [Normal k L] (hs : Submodule.span k' (Set.range (algebraMap L L')) = ⊤) :
    Normal k' L' := by
  obtain ⟨p, hp⟩ := Normal.exists_isSplittingField k L
  have hsp : IsSplittingField k' L' (p.map (algebraMap k k')) := by
    refine ⟨?_, ?_⟩
    · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq k L L', ← Polynomial.map_map]
      exact (hp.splits').map _
    · set A := Algebra.adjoin k' ((p.map (algebraMap k k')).rootSet L') with hA
      have h1 : (⊤ : Subalgebra k L) ≤ (A.restrictScalars k).comap (IsScalarTower.toAlgHom k L L') := by
        rw [← hp.adjoin_rootSet', Algebra.adjoin_le_iff]
        intro x hx
        have hx' := (mem_rootSet'.1 hx)
        have hp0 : p ≠ 0 := fun h => hx'.1 (by rw [h, Polynomial.map_zero])
        show algebraMap L L' x ∈ A
        refine Algebra.subset_adjoin ?_
        rw [mem_rootSet]
        refine ⟨(Polynomial.map_ne_zero_iff (algebraMap k k').injective).2 hp0, ?_⟩
        rw [aeval_map_algebraMap, aeval_algebraMap_apply, hx'.2, map_zero]
      rw [eq_top_iff]
      intro y _
      have hy : y ∈ Submodule.span k' (Set.range (algebraMap L L')) := by rw [hs]; trivial
      have h2 : Submodule.span k' (Set.range (algebraMap L L')) ≤ Subalgebra.toSubmodule A := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        exact h1 (Algebra.mem_top (x := x))
      exact h2 hy
  exact Normal.of_isSplittingField (p.map (algebraMap k k'))

theorem inj [Normal k L] (hs : Submodule.span k' (Set.range (algebraMap L L')) = ⊤) :
    Function.Injective ((AlgEquiv.restrictNormalHom (F := k) (K₁ := L') L).comp (AlgEquiv.restrictScalarsHom k (S := k') (A := L'))) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have h1 : ∀ x : L, σ (algebraMap L L' x) = algebraMap L L' x := by
    intro x
    have := AlgEquiv.restrictNormal_commutes (σ.restrictScalars k) L x
    have h2 : (σ.restrictScalars k).restrictNormal L = 1 := hσ
    rw [h2] at this
    exact this.symm
  have h3 : (σ.toLinearMap : L' →ₗ[k'] L') = LinearMap.id := by
    refine LinearMap.ext_on hs ?_
    rintro _ ⟨x, rfl⟩
    exact h1 x
  ext y
  exact LinearMap.congr_fun h3 y

end pure

theorem main : RecurrencesAndSeparation.St_sq1 → RecurrencesAndSeparation.St_sq := by
  intro h d T k L L' _ _ _ _ _ _ _ _ _ _ hc hst
  obtain ⟨k', i1, i2, i3, i4, hq, hs⟩ := h T k L L' hc
  refine ⟨k', i1, i2, i3, i4, hq, ?_⟩
  haveI := hq.1
  rcases hst with ⟨hg, hsol⟩ | hd
  · left
    haveI := hg
    haveI : Normal k' L' := normal_of_span_range_algebraMap_eq_top (k := k) (L := L) hs
    refine ⟨isGalois_iff.2 ⟨inferInstance, inferInstance⟩, ?_⟩
    haveI := hsol
    exact solvable_of_solvable_injective (inj (k := k) (L := L) hs)
  · right
    exact (rk (k := k) (L := L) hs).trans hd

end GeneralLinearForms.Proofs₂.StepsAfterAdjoiningRoots
