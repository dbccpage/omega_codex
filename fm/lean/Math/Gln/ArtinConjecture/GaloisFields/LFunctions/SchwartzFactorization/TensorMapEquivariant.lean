import Gln.ArtinConjecture.GaloisFields.LFunctions.SchwartzFactorization.LaurentUniqueness
set_option autoImplicit false
open MeasureTheory Complex Polynomial LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.z6fact2

theorem isI_unique {L : LL} {x : LF} {n : ℕ} {μ : Measure (x.G n)} {Φ : x.W} {σ τ : Irr x n}
    {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} {φ : Fn x n} {a : σ.V} {b : τ.V} {e e' : ℤ →₀ ℂ}
    (h : IsZetaMatrixCoefficient L μ Φ B φ a b e) (h' : IsZetaMatrixCoefficient L μ Φ B φ a b e') : e = e' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  rw [← sub_eq_zero]
  apply laurent_eq (x.q : ℝ) (by exact_mod_cast q_gt x) _ (max c c')
  intro s hs
  rw [Finsupp.sum_sub_index (fun _ _ _ => by ring)]
  have e1 := hc s (lt_of_le_of_lt (le_max_left _ _) hs)
  have e2 := hc' s (lt_of_le_of_lt (le_max_right _ _) hs)
  push_cast
  rw [← e1, ← e2, sub_self]

section glue
variable {x : LF} {n : ℕ} (σ : Irr x n) {R : Type} [CommRing R] [Algebra ℂ R] {X : Type}
  [AddCommGroup X] [Module R X] [Module ℂ X] [IsScalarTower ℂ R X]

def PowerTensorSumMap (T : Rˣ) (m : X) : (ℤ →₀ σ.V) →ₗ[ℂ] σ.V ⊗[ℂ] X :=
  Finsupp.lsum ℂ fun k => (TensorProduct.mk ℂ σ.V X).flip (((T ^ k : Rˣ) : R) • m)

def sm (r : R) : σ.V ⊗[ℂ] X →ₗ[ℂ] σ.V ⊗[ℂ] X :=
  TensorProduct.map LinearMap.id ((LinearMap.lsmul R X r).restrictScalars ℂ)

variable {σ}
theorem contraction_scalar_smul {τ : Irr x n} (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (b : τ.V) (r : R) (w : σ.V ⊗[ℂ] X) :
    TensorProduct.lift ((LinearMap.lsmul ℂ X).comp (B.flip b)) (sm σ r w) =
      r • TensorProduct.lift ((LinearMap.lsmul ℂ X).comp (B.flip b)) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v y => simp [sm, smul_comm r (B v b) y]
  | add w1 w2 h1 h2 => rw [map_add, map_add, h1, h2, map_add, smul_add]

theorem contr_J {τ : Irr x n} (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (b : τ.V) (T : Rˣ) (m : X) (v : ℤ →₀ σ.V) :
    TensorProduct.lift ((LinearMap.lsmul ℂ X).comp (B.flip b)) (PowerTensorSumMap σ T m v) =
      (Finsupp.mapRange.linearMap (B.flip b) v).sum fun k r => r • ((T ^ k : Rˣ) : R) • m := by
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.sum_mapRange_index (fun _ => by simp)]
  simp [PowerTensorSumMap, Finsupp.sum]

theorem act_scalar_comm (ψ : x.Kˣ →* Rˣ) (g : x.G n) (r : R) (w : σ.V ⊗[ℂ] X) :
    act σ ψ g (sm σ r w) = sm σ r (act σ ψ g w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v y => simp [sm, act, smul_comm r]
  | add w1 w2 h1 h2 => rw [map_add, map_add, h1, h2, map_add, map_add]

theorem J_equiv (ψ : x.Kˣ →* Rˣ) (ϖ : x.Kˣ) (T : Rˣ) (m : X) (c : ℂ) (hc : c ≠ 0)
    (hT : (T : R) = c • (ψ ϖ : R)) (g : x.G n) (d : ℤ) (hdet : ψ (Matrix.GeneralLinearGroup.det g) = ψ ϖ ^ d)
    (v : ℤ →₀ σ.V) :
    PowerTensorSumMap σ T m (c ^ (-d) • Finsupp.mapDomain (· + d) (Finsupp.mapRange.linearMap (σ.π g) v)) =
      act σ ψ g (PowerTensorSumMap σ T m v) := by
  have key : ∀ k : ℤ, c ^ (-d) • (((T ^ (k + d) : Rˣ) : R) • m) =
      ((ψ (Matrix.GeneralLinearGroup.det g) : Rˣ) : R) • ((T ^ k : Rˣ) : R) • m := by
    intro k
    let U : Rˣ := Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 c hc)
    have hTU : T = U * ψ ϖ := by
      ext; rw [hT, Units.val_mul, Algebra.smul_def]; rfl
    have hU : ∀ j : ℤ, ((U ^ j : Rˣ) : R) = algebraMap ℂ R (c ^ j) := by
      intro j
      rw [← map_zpow, Units.coe_map]
      show algebraMap ℂ R ((Units.mk0 c hc ^ j : ℂˣ) : ℂ) = _
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
    rw [hdet, ← algebraMap_smul R (c ^ (-d)), smul_smul, smul_smul]
    congr 1
    rw [hTU, zpow_add, mul_zpow, mul_zpow, Units.val_mul, Units.val_mul, Units.val_mul, hU, hU]
    have h1 : algebraMap ℂ R (c ^ (-d)) * algebraMap ℂ R (c ^ d) = 1 := by
      rw [← map_mul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hc), map_one]
    linear_combination (algebraMap ℂ R (c ^ k) * ((ψ ϖ ^ k : Rˣ) : R) * ((ψ ϖ ^ d : Rˣ) : R)) * h1
  have hlin : (PowerTensorSumMap σ T m ∘ₗ ((c ^ (-d)) • (Finsupp.lmapDomain σ.V ℂ (· + d) ∘ₗ
      Finsupp.mapRange.linearMap (σ.π g)))) = act σ ψ g ∘ₗ PowerTensorSumMap σ T m := by
    apply Finsupp.lhom_ext
    intro k w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_smul]
    simp only [PowerTensorSumMap, Finsupp.lsum_single, LinearMap.flip_apply, TensorProduct.mk_apply, act,
      TensorProduct.map_tmul, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
    rw [← TensorProduct.tmul_smul, key]
  have := congrArg (fun f => f v) hlin
  simpa [Finsupp.lmapDomain_apply] using this
end glue
end ArtinGaloisProofs.z6fact2
