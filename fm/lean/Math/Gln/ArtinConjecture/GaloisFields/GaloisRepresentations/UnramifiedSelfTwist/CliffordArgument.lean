import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
set_option autoImplicit false
open Matrix Module
noncomputable section
namespace ArtinGaloisProofs.a5_e2d

variable {Γ : Type} [Group Γ] {n : ℕ}

theorem eig_move (ρ : Γ →* Matrix (Fin n) (Fin n) ℂ) (A : GL (Fin n) ℂ) (c : Γ →* ℂˣ)
    (hA : ∀ g, ρ g * A.val = (c g : ℂ) • (A.val * ρ g)) (g : Γ) (μ : ℂ) (u : Fin n → ℂ)
    (hu : u ∈ Module.End.eigenspace (A.val.mulVecLin) μ) :
    ρ g *ᵥ u ∈ Module.End.eigenspace (A.val.mulVecLin) (((c g)⁻¹ : ℂˣ) * μ) := by
  rw [Module.End.mem_eigenspace_iff] at hu ⊢
  simp only [Matrix.mulVecLin_apply] at hu ⊢
  have h1 : A.val * ρ g = (((c g)⁻¹ : ℂˣ) : ℂ) • (ρ g * A.val) := by
    rw [hA, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, smul_smul]

theorem rho_inv (ρ : Γ →* Matrix (Fin n) (Fin n) ℂ) (g : Γ) (u : Fin n → ℂ) : ρ g⁻¹ *ᵥ (ρ g *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

theorem clifford_exists_common_eigenvector (hn : 0 < n) (ρ : Γ →* Matrix (Fin n) (Fin n) ℂ) (A : GL (Fin n) ℂ) (c : Γ →* ℂˣ)
    (hA : ∀ g, ρ g * A.val = (c g : ℂ) • (A.val * ρ g)) (Φ : Γ) (hΦ : IsPrimitiveRoot (c Φ : ℂ) n) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ g, c g = 1 → ∃ μ : ℂ, ρ g *ᵥ v = μ • v := by
  have : Nontrivial (Fin n → ℂ) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  set f : Module.End ℂ (Fin n → ℂ) := A.val.mulVecLin with hf
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  set E := f.eigenspace lam with hE
  set z : ℂˣ := (c Φ)⁻¹ with hz
  have hzp : IsPrimitiveRoot (z : ℂ) n := by
    rw [hz, Units.val_inv_eq_inv_val]; exact hΦ.inv
  let μ : Fin n → ℂ := fun k => (z : ℂ) ^ (k : ℕ) * lam
  have lam0 : lam ≠ 0 := by
    intro h0
    have h1 := hv.apply_eq_smul
    rw [h0, zero_smul] at h1
    apply hv.2
    have : (A⁻¹).val *ᵥ (A.val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [← this]
    have h2 : A.val *ᵥ v = 0 := h1
    rw [h2, Matrix.mulVec_zero]
  have μinj : Function.Injective μ := by
    intro i j h
    have h' : (z : ℂ) ^ (i : ℕ) = (z : ℂ) ^ (j : ℕ) := mul_right_cancel₀ lam0 h
    exact Fin.ext (hzp.pow_inj i.2 j.2 h')
  have mv : ∀ (k : Fin n) (u : Fin n → ℂ), u ∈ E → ρ (Φ ^ (k : ℕ)) *ᵥ u ∈ Module.End.eigenspace f (μ k) := by
    intro k u hu
    have := eig_move ρ A c hA (Φ ^ (k : ℕ)) lam u hu
    convert this using 2
    simp [μ, hz, map_pow]
  have ind := (Module.End.eigenspaces_iSupIndep f).comp μinj
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at ind
  let T : (Fin n → E) →ₗ[ℂ] (Fin n → ℂ) :=
    ∑ k : Fin n, (ρ (Φ ^ (k : ℕ))).mulVecLin ∘ₗ E.subtype ∘ₗ LinearMap.proj k
  have Tinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hs : (∑ k : Fin n, ρ (Φ ^ (k : ℕ)) *ᵥ (u k : Fin n → ℂ)) = 0 := by
      rw [← hu]; simp [T]
    have h0 := ind Finset.univ (fun (k : Fin n) => ρ (Φ ^ (k : ℕ)) *ᵥ (u k : Fin n → ℂ)) (fun k _ => mv k _ (u k).2) hs
    funext k
    have h3 := h0 k (Finset.mem_univ _)
    have e := rho_inv ρ (Φ ^ (k : ℕ)) (u k : Fin n → ℂ)
    rw [h3, Matrix.mulVec_zero] at e
    exact Subtype.ext e.symm
  have hd : finrank ℂ E ≤ 1 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective Tinj
    rw [Module.finrank_pi_fintype, Module.finrank_pi, Fintype.card_fin] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    by_contra hc
    rw [not_le] at hc
    have : n * 2 ≤ n * finrank ℂ E := Nat.mul_le_mul_left _ hc
    omega
  have vE : v ∈ E := Module.End.mem_eigenspace_iff.2 hv.apply_eq_smul
  have v0 : (⟨v, vE⟩ : E) ≠ 0 := fun h => hv.2 (congrArg Subtype.val h)
  have d1 : finrank ℂ E = 1 := le_antisymm hd (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, v0⟩)
  refine ⟨v, hv.2, fun g hg => ?_⟩
  have hgE : ρ g *ᵥ v ∈ E := by
    have := eig_move ρ A c hA g lam v vE
    rwa [hg, inv_one, Units.val_one, one_mul] at this
  obtain ⟨m, hm⟩ := (finrank_eq_one_iff_of_nonzero' _ v0).1 d1 ⟨ρ g *ᵥ v, hgE⟩
  exact ⟨m, (congrArg Subtype.val hm).symm⟩

end ArtinGaloisProofs.a5_e2d
