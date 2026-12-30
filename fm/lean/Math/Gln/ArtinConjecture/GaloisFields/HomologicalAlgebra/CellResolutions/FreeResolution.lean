import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CellResolutions.GroupRingChains
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix
namespace ArtinGaloisProofs.IntegralCellResolution

theorem Ψ_zero {Γ : Type} [Group Γ] {a : ℕ} : Ψ (0 : Fin a → MonoidAlgebra ℤ Γ) = 0 := by
  ext ⟨i, g⟩
  rw [Ψ_apply]
  rfl

variable {Γ : Type} [Group Γ] (F : IntegralDuality.FiniteFreeGroupRingResolution Γ PUnit)

def freeResolutionBoundary (k : ℕ) (p : Fin (F.m (k + 1)) × Γ) : Fin (F.m k) × Γ →₀ ℤ :=
  Ψ (fun j => MonoidAlgebra.single p.2 1 * F.d k p.1 j)

theorem freeResolutionBoundary_sm (k : ℕ) (γ : Γ) (p : Fin (F.m (k + 1)) × Γ) :
    freeResolutionBoundary F k (sm γ p) = (freeResolutionBoundary F k p).mapDomain (sm γ) := by
  rw [freeResolutionBoundary, freeResolutionBoundary, ← Ψ_left]
  congr 1
  funext j
  show MonoidAlgebra.single (γ * p.2) 1 * F.d k p.1 j = MonoidAlgebra.single γ 1 * (MonoidAlgebra.single p.2 1 * F.d k p.1 j)
  rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]

def DifferentialVecMul (k : ℕ) : (Fin (F.m (k + 1)) → MonoidAlgebra ℤ Γ) →ₗ[ℤ] (Fin (F.m k) → MonoidAlgebra ℤ Γ) where
  toFun x := x ᵥ* F.d k
  map_add' x y := by simp [Matrix.add_vecMul]
  map_smul' c x := by
    funext j
    simp [Matrix.vecMul, dotProduct, Finset.smul_sum, mul_assoc]

theorem comm (k : ℕ) (x : Fin (F.m (k + 1)) → MonoidAlgebra ℤ Γ) :
    Finsupp.linearCombination ℤ (freeResolutionBoundary F k) (Ψ x) = Ψ (x ᵥ* F.d k) := by
  have h : (Finsupp.linearCombination ℤ (freeResolutionBoundary F k)) ∘ₗ ΨL (F.m (k + 1)) = ΨL (F.m k) ∘ₗ DifferentialVecMul F k := by
    refine LinearMap.pi_ext fun i r => ?_
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      show Finsupp.linearCombination ℤ (freeResolutionBoundary F k) (Ψ (Pi.single i (MonoidAlgebra.single g 1))) =
        Ψ (Pi.single i (MonoidAlgebra.single g 1) ᵥ* F.d k)
      rw [Ψ_single, Finsupp.linearCombination_single, one_smul, Matrix.single_vecMul]
      rfl
    | add x y hx hy => rw [Pi.single_add, map_add, map_add, hx, hy]
    | smul c x hx => rw [Pi.single_smul, map_smul, map_smul, hx]
  exact congrArg (fun f => f x) h

theorem aug_bridge (x : Fin (F.m 0) → MonoidAlgebra ℤ Γ) :
    Finsupp.linearCombination ℤ (fun p : Fin (F.m 0) × Γ => Finsupp.single () (F.e p.1 PUnit.unit)) (Ψ x) =
      ∑ i, IntegralDuality.permutationGroupRingAction (x i) (F.e i) := by
  rw [Ψ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, IntegralDuality.permutationGroupRingAction]
  refine Finsupp.sum_congr fun g _ => ?_
  have e1 : Finsupp.mapDomain (g • · : PUnit → PUnit) (F.e i) = F.e i := by
    rw [show (g • · : PUnit → PUnit) = id from funext fun _ => rfl, Finsupp.mapDomain_id]
  rw [e1]
  congr 1
  exact (Finsupp.unique_single (F.e i)).symm

theorem cellRes_of_freeResolution (F : IntegralDuality.FiniteFreeGroupRingResolution Γ PUnit) (q : ℕ) : ArtinGalois.ArithmeticCellResolution.CellRes Γ q := by
  have hj : ∃ j0, F.e j0 PUnit.unit ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨x, hx⟩ := F.surj (Finsupp.single PUnit.unit 1)
    have h0 : ∀ i, F.e i = 0 := fun i => by
      rw [Finsupp.unique_single (F.e i)]
      exact Finsupp.single_eq_zero.2 (h i)
    have h1 : ∑ i, IntegralDuality.permutationGroupRingAction (x i) (F.e i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h0 i, IntegralDuality.permutationGroupRingAction]
      simp
    rw [h1] at hx
    exact one_ne_zero (Finsupp.single_eq_zero.1 hx.symm)
  obtain ⟨j0, hj0⟩ := hj
  refine cellRes_of F.m (freeResolutionBoundary F) (fun i => F.e i PUnit.unit) j0 (freeResolutionBoundary_sm F) ?_ ?_ hj0 q
  · intro y
    constructor
    · intro hy
      rw [← Ψ_Φ y] at hy ⊢
      rw [aug_bridge] at hy
      obtain ⟨z, hz⟩ := (F.ex0 _).1 hy
      exact ⟨Ψ z, by rw [comm, hz]⟩
    · rintro ⟨w, rfl⟩
      rw [← Ψ_Φ w, comm, aug_bridge]
      exact (F.ex0 _).2 ⟨Φ w, rfl⟩
  · intro k y
    constructor
    · intro hy
      rw [← Ψ_Φ y] at hy ⊢
      rw [comm] at hy
      obtain ⟨z, hz⟩ := (F.ex k _).1 (Ψ_inj _ hy)
      exact ⟨Ψ z, by rw [comm, hz]⟩
    · rintro ⟨w, rfl⟩
      rw [← Ψ_Φ w, comm, comm, (F.ex k _).2 ⟨Φ w, rfl⟩, Ψ_zero]

end ArtinGaloisProofs.IntegralCellResolution
