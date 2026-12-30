import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyOperatorDeterminant
open GeneralLinearForms GeneralLinearForms.CayleyRelation

theorem dt {A : Type} [CommRing A] [Algebra ℂ A] (n : ℕ) (M : Matrix (Fin n) (Fin n) A) :
    ∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤ) : ℂ) • ((List.finRange n).map fun c => M (τ c) c).prod = M.det := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← List.ofFn_eq_map, List.prod_ofFn, Algebra.smul_def, map_intCast]

theorem gen {A : Type} [CommRing A] [Algebra ℂ A] (n : ℕ) (D : Fin n → Fin n → A) (y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤ) : ℂ) • ((List.finRange n).map fun c => ∑ r, y r (τ c) • D r c).prod
      = y.det • ∑ τ : Equiv.Perm (Fin n), ((τ.sign : ℤ) : ℂ) • ((List.finRange n).map fun c => D (τ c) c).prod := by
  have h1 := dt n (Matrix.of D)
  simp only [Matrix.of_apply] at h1
  rw [h1]
  have h := dt n ((y.map (algebraMap ℂ A))ᵀ * Matrix.of D)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, ← Algebra.smul_def] at h
  rw [h, Matrix.det_mul, Matrix.det_transpose, Algebra.smul_def, RingHom.map_det]
  rfl

theorem main : DetCommutingOperatorsMul := by
  intro V _ _ n d y hd
  set s : Set (Module.End ℂ V) := Set.range fun p : Fin n × Fin n => d p.1 p.2 with hs
  let _ : CommRing (Algebra.adjoin ℂ s) := Algebra.adjoinCommRingOfComm ℂ (by
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ -
    exact hd _ _ _ _)
  have h := congrArg (Algebra.adjoin ℂ s).val (gen n (fun a c => (⟨d a c, Algebra.subset_adjoin ⟨(a, c), rfl⟩⟩ : Algebra.adjoin ℂ s)) y)
  simp only [map_sum, map_smul, map_list_prod, List.map_map, Function.comp_def] at h
  simpa only [Subalgebra.coe_val] using h

end GeneralLinearForms.Proofs₂.CayleyOperatorDeterminant
