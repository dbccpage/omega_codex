import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SpanningMatrixLift

def matrixEntriesVector (S : Type) [CommRing S] (N : ℕ) : Matrix (Fin N) (Fin N) S →ₗ[S] (Fin N × Fin N → S) where
  toFun M p := M p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem span_lift {R : Type} [CommRing R] {K : Type} [Field K] (ρ : R →+* K) {N : ℕ} {ι : Type}
    (G : ι → Matrix (Fin N) (Fin N) R)
    (hK : ∀ M : Matrix (Fin N) (Fin N) K, M ∈ Submodule.span K (Set.range fun i => (G i).map ρ)) :
    ∃ u : R, ρ u ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsUnit (φ u) →
      ∀ M : Matrix (Fin N) (Fin N) R', M ∈ Submodule.span R' (Set.range fun i => (G i).map φ) := by
  classical
  let v : ι → (Fin N × Fin N → K) := fun i => matrixEntriesVector K N ((G i).map ρ)
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    have hM := hK (Matrix.of fun a b => w (a, b))
    have e1 : Set.range v = (matrixEntriesVector K N) '' Set.range fun i => (G i).map ρ := by
      rw [← Set.range_comp]; rfl
    rw [e1, Submodule.span_image]
    exact ⟨_, hM, rfl⟩
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent'.{0, 0, 0} K v
  have htop : ⊤ ≤ Submodule.span K (Set.range (v ∘ a)) := by rw [hsp, hspan]
  let b := Module.Basis.mk hli htop
  have : Finite κ := Module.Finite.finite_basis b
  haveI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card (Fin N × Fin N) = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  let ε : (Fin N × Fin N) ≃ κ := Fintype.equivOfCardEq hcard
  let Q : Matrix (Fin N × Fin N) (Fin N × Fin N) R := fun q p => G (a (ε p)) q.1 q.2
  have hQ : IsUnit (Q.map ρ) := by
    rw [← linearIndependent_cols_iff_isUnit]
    have : (Q.map ρ).col = (v ∘ a) ∘ ε := by
      funext p q
      rfl
    rw [this]
    exact hli.comp ε ε.injective
  refine ⟨Q.det, ?_, ?_⟩
  · rw [RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hQ).ne_zero
  · intro R' _ φ hu M
    have hQφ : IsUnit (Q.map φ).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hu
    let w : Fin N × Fin N → R' := matrixEntriesVector R' N M
    let cf := (Q.map φ)⁻¹ *ᵥ w
    have hw : (Q.map φ) *ᵥ cf = w := by
      simp only [cf, mulVec_mulVec, Matrix.mul_nonsing_inv _ hQφ, one_mulVec]
    have hMarkedBlockSum : M = ∑ p, cf p • (G (a (ε p))).map φ := by
      ext i j
      have h2 : ∑ p, φ (G (a (ε p)) i j) * cf p = M i j := congrFun hw (i, j)
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [← h2]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hMarkedBlockSum]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end ArtinGaloisProofs.SpanningMatrixLift
