import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CellResolutions.AcyclicComplex
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.FiniteKernels
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix
namespace ArtinGaloisProofs.IntegralCellResolution

section bridge
variable {Γ : Type} [Group Γ] {a : ℕ}

def Ψ (x : Fin a → MonoidAlgebra ℤ Γ) : Fin a × Γ →₀ ℤ := ∑ i, (x i).coeff.mapDomain (fun g => (i, g))

theorem Ψ_apply (x : Fin a → MonoidAlgebra ℤ Γ) (i : Fin a) (g : Γ) : Ψ x (i, g) = (x i).coeff g := by
  rw [Ψ, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => (Prod.mk.inj h).2) _ g
  · intro j _ hj
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨g', h⟩
    exact hj (Prod.mk.inj h).1
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem Ψ_inj (x : Fin a → MonoidAlgebra ℤ Γ) (h : Ψ x = 0) : x = 0 := by
  funext i
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  have e := congrArg (fun f => f (i, g)) h
  simp only [Ψ_apply, Finsupp.coe_zero, Pi.zero_apply] at e
  simpa using e

def Φ (y : Fin a × Γ →₀ ℤ) : Fin a → MonoidAlgebra ℤ Γ := fun i =>
  MonoidAlgebra.ofCoeff (y.comapDomain (fun g => (i, g)) (fun _ _ _ _ h => (Prod.mk.inj h).2))

theorem Ψ_Φ (y : Fin a × Γ →₀ ℤ) : Ψ (Φ y) = y := by
  ext ⟨i, g⟩
  rw [Ψ_apply]
  rfl

theorem Ψ_add (x y : Fin a → MonoidAlgebra ℤ Γ) : Ψ (x + y) = Ψ x + Ψ y := by
  ext ⟨i, g⟩
  rw [Finsupp.add_apply, Ψ_apply, Ψ_apply, Ψ_apply, Pi.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem Ψ_smul (c : ℤ) (x : Fin a → MonoidAlgebra ℤ Γ) : Ψ (c • x) = c • Ψ x := by
  ext ⟨i, g⟩
  rw [Finsupp.smul_apply, Ψ_apply, Ψ_apply, Pi.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]

def ΨL (a : ℕ) : (Fin a → MonoidAlgebra ℤ Γ) →ₗ[ℤ] (Fin a × Γ →₀ ℤ) where
  toFun := Ψ
  map_add' := Ψ_add
  map_smul' := Ψ_smul

theorem Ψ_single (i : Fin a) (g : Γ) (c : ℤ) :
    Ψ (Pi.single i (MonoidAlgebra.single g c)) = Finsupp.single (i, g) c := by
  ext ⟨j, h⟩
  rw [Ψ_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hh : g = h
    · subst hh; simp
    · rw [if_neg hh, if_neg (fun e => hh (Prod.mk.inj e).2)]
  · rw [Pi.single_eq_of_ne hj, MonoidAlgebra.coeff_zero, Finsupp.single_apply, if_neg (fun e => hj (Prod.mk.inj e).1.symm)]
    rfl

theorem sm_injective (γ : Γ) : Function.Injective (sm (I := Fin a) γ) := fun _ _ h =>
  Prod.ext (Prod.mk.inj h).1 (mul_left_cancel (Prod.mk.inj h).2)

theorem Ψ_left (γ : Γ) (x : Fin a → MonoidAlgebra ℤ Γ) :
    Ψ (fun j => MonoidAlgebra.single γ 1 * x j) = (Ψ x).mapDomain (sm γ) := by
  ext ⟨j, h⟩
  have e : ((j, h) : Fin a × Γ) = sm γ (j, γ⁻¹ * h) := by simp [sm]
  rw [Ψ_apply, e, Finsupp.mapDomain_apply_of_injective (sm_injective γ), Ψ_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]

end bridge
end ArtinGaloisProofs.IntegralCellResolution
