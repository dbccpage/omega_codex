import Mathlib
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.GaloisOrbitsAndCompactnessLemmas
open MulAction Filter Topology
variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]

theorem finite_galois_orbit (x : E) : (orbit Gal(E/K) x).Finite := (Polynomial.rootSet_finite (minpoly K x) E).subset (by
  rintro _ ⟨g, rfl⟩
  exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
    (Polynomial.aeval_algHom_apply g _ _).trans (by rw [minpoly.aeval, map_zero])⟩)

theorem compactSpace_galoisGroup : CompactSpace Gal(E/K) := ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ => by
  have h : ∀ x : E, ∃ y, ∀ᶠ σ : Gal(E/K) in U, σ x = y := fun x => by
    obtain ⟨y, -, e⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U) (P := fun y σ => σ x = y) (finite_galois_orbit (K := K) x)).1
      (Eventually.of_forall fun σ => ⟨σ x, ⟨σ, rfl⟩, rfl⟩)
    exact ⟨y, e⟩
  choose t ht using h
  have three : ∀ x y z, ∃ σ : Gal(E/K), σ x = t x ∧ σ y = t y ∧ σ z = t z := fun x y z => ((ht x).and ((ht y).and (ht z))).exists
  have cm : ∀ c, t (algebraMap K E c) = algebraMap K E c := fun c => by
    obtain ⟨σ, a⟩ := (ht (algebraMap K E c)).exists
    rw [← a, σ.commutes]
  let f : E →ₐ[K] E :=
    { toFun := t
      map_one' := by simpa using cm 1
      map_zero' := by simpa using cm 0
      map_mul' := fun x y => by
        obtain ⟨σ, a, b, c⟩ := three x y (x * y)
        rw [← a, ← b, ← c, map_mul]
      map_add' := fun x y => by
        obtain ⟨σ, a, b, c⟩ := three x y (x + y)
        rw [← a, ← b, ← c, map_add]
      commutes' := cm }
  let τ : Gal(E/K) := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  refine ⟨τ, trivial, fun s hs => ?_⟩
  rw [← map_mul_left_nhds_one, mem_map, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨F, fd, hF⟩ := hs
  let b := Module.finBasis K F
  filter_upwards [eventually_all.2 fun i => ht (b i)] with σ hσ
  have e : ∀ x : F, σ x = τ x := fun x => LinearMap.congr_fun
    (b.ext (f₁ := σ.toLinearMap ∘ₗ F.val.toLinearMap) (f₂ := τ.toLinearMap ∘ₗ F.val.toLinearMap) hσ) x
  have m : τ⁻¹ * σ ∈ F.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
    rw [AlgEquiv.mul_apply, e ⟨x, hx⟩]
    exact τ.symm_apply_apply x
  simpa using hF m⟩

end HilbertianFields.HilbertianProofs.GaloisOrbitsAndCompactnessLemmas
