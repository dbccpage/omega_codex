import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.IdentityStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.CongruenceSubgroups

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]

theorem rho_zmod (ν : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow ν x = 0 ↔ ‖x‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem rho_dvd (k : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ k ∣ x ↔ ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

def blockMatrixFirstCoord {R : Type} [Zero R] {r : ℕ} (M : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin (r * r)) (Fin (r * r)) R := fun i j =>
  if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then
    M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 else 0

theorem blockMatrixFirstCoord_mul {R : Type} [CommRing R] {r : ℕ} (M N : Matrix (Fin r) (Fin r) R) :
    blockMatrixFirstCoord (M * N) = blockMatrixFirstCoord M * blockMatrixFirstCoord N := by
  ext i k
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [blockMatrixFirstCoord, Equiv.symm_apply_apply, Matrix.mul_apply]
  by_cases htk : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm k).2
  · rw [if_pos htk]
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    rw [Finset.sum_eq_single (finProdFinEquiv.symm i).2]
    · rw [if_pos rfl, if_pos htk]
    · intro t' _ ht'
      rw [if_neg (Ne.symm ht'), zero_mul]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [if_neg htk]
    symm
    refine Finset.sum_eq_zero (fun s' _ => Finset.sum_eq_zero (fun t' _ => ?_))
    by_cases h1 : (finProdFinEquiv.symm i).2 = t'
    · subst h1; rw [if_neg htk, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem blockMatrixFirstCoord_one {R : Type} [CommRing R] {r : ℕ} :
    blockMatrixFirstCoord (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext i j
  simp only [blockMatrixFirstCoord, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h =>
      hij (finProdFinEquiv.symm.injective h)
    rw [if_neg hij]
    by_cases ht : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2
    · rw [if_pos ht, if_neg]
      intro hs
      exact hne (Prod.ext hs ht)
    · rw [if_neg ht]

section Rho

variable {H : Subgroup (padicInertiaSubgroup p)} {r : ℕ} (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p])))

def repMatrixRows (σ : H) : Matrix (Fin r) (Fin r) ℤ_[p] := fun s s' => ρ σ (Pi.single s 1) s'

theorem repMatrixRows_mul (σ τ : H) : repMatrixRows ρ (σ * τ) = repMatrixRows ρ τ * repMatrixRows ρ σ := by
  ext s s''
  simp only [repMatrixRows, Matrix.mul_apply, map_mul, LinearEquiv.mul_apply]
  exact linearMap_apply_eq_sum_mul_single (ρ σ).toLinearMap ((ρ τ) (Pi.single s 1)) s''

theorem repMatrixRows_one : repMatrixRows ρ 1 = 1 := by
  ext s s'
  simp only [repMatrixRows, map_one, LinearEquiv.coe_one, id_eq, Matrix.one_apply, Pi.single_apply]
  by_cases h : s = s'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

def repBlockMatrix (σ : padicInertiaSubgroup p) : Matrix (Fin (r * r)) (Fin (r * r)) ℤ_[p] :=
  if hσ : σ ∈ H then blockMatrixFirstCoord (repMatrixRows ρ ⟨σ, hσ⟩) else 1

theorem repBlockMatrix_of {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) :
    repBlockMatrix ρ σ = blockMatrixFirstCoord (repMatrixRows ρ ⟨σ, hσ⟩) := dif_pos hσ

theorem repBlockMatrix_mul : ∀ σ ∈ H, ∀ τ ∈ H, repBlockMatrix ρ (σ * τ) = repBlockMatrix ρ τ * repBlockMatrix ρ σ := by
  intro σ hσ τ hτ
  rw [repBlockMatrix_of ρ (H.mul_mem hσ hτ), repBlockMatrix_of ρ hσ, repBlockMatrix_of ρ hτ,
    ← blockMatrixFirstCoord_mul]
  congr 1
  have : (⟨σ * τ, H.mul_mem hσ hτ⟩ : H) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ := rfl
  rw [this, repMatrixRows_mul]

theorem repBlockMatrix_one : repBlockMatrix ρ 1 = 1 := by
  rw [repBlockMatrix_of ρ H.one_mem]
  have : (⟨1, H.one_mem⟩ : H) = 1 := rfl
  rw [this, repMatrixRows_one, blockMatrixFirstCoord_one]

end Rho

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
