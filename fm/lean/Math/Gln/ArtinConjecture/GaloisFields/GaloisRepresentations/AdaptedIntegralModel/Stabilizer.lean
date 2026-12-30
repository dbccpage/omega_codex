import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.ExactSignMatrix
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.Involutions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.SelfDualitySymmetric
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.OrthonormalBasis
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open scoped Matrix Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section stage4
variable {p : ℕ} [Fact p.Prime] {δ s : Qb} {F : Fld}

theorem conj_mem (ok : Ok δ s F) {t g : G} (ht : t ∈ Gal F) (hg : g ∈ Gal (kF δ F)) :
    t * g * t⁻¹ ∈ Gal (kF δ F) := by
  obtain ⟨l, hd, hδ0⟩ := d_sq ok
  have hg' := ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.1 hg
  refine ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff.2 ⟨mul_mem (mul_mem ht hg'.1) (inv_mem ht), ?_⟩
  rcases sq_or hd t with e | e
  · have e' : t⁻¹ δ = δ := by rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, e]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e', hg'.2, e]
  · have e' : t⁻¹ δ = -δ := by rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, map_neg, e, neg_neg]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e', map_neg, hg'.2, map_neg, e, neg_neg]

def GaloisStabilizer (s : Qb) (F : Fld) : Subgroup G := Gal F ⊓ Gal (IntermediateField.adjoin ℚ {s})

theorem mem_galoisStabilizer {g : G} : g ∈ GaloisStabilizer s F ↔ g ∈ Gal F ∧ g s = s := by rw [GaloisStabilizer, Subgroup.mem_inf, mem_fix]

theorem mul_mem_galoisStabilizer_of_not_mem (ok : Ok δ s F) : ∀ a ∈ Gal F, ∀ b ∈ Gal F, a ∉ GaloisStabilizer s F → b ∉ GaloisStabilizer s F → a * b ∈ GaloisStabilizer s F := by
  obtain ⟨l, hs, -⟩ := s_sq ok
  intro a ha b hb h1 h2
  have e1 : a s = -s := (sq_or hs a).resolve_left fun e => h1 (mem_galoisStabilizer.2 ⟨ha, e⟩)
  have e2 : b s = -s := (sq_or hs b).resolve_left fun e => h2 (mem_galoisStabilizer.2 ⟨hb, e⟩)
  refine mem_galoisStabilizer.2 ⟨mul_mem ha hb, ?_⟩
  rw [AlgEquiv.mul_apply, e2, map_neg, e1, neg_neg]

theorem Bd.fromBlocks_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) (Ql p)} {c : ℝ} (hc : 0 ≤ c) (hA : Bd A c)
    (hB : Bd B c) : Bd (Matrix.fromBlocks A 0 0 B) c := by
  rintro (i | i) (j | j) <;> simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, hc, hA i j, hB i j]

theorem IsNearIdentity.fromBlocks_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) (Ql p)} (hA : IsNearIdentity A) (hB : IsNearIdentity B) :
    IsNearIdentity (Matrix.fromBlocks A 0 0 B) := by
  have e : Matrix.fromBlocks A 0 0 B - 1 = Matrix.fromBlocks (A - 1) 0 0 (B - 1) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  intro i j
  rw [e]
  rcases i with i | i <;> rcases j with j | j
  · simpa using hA i j
  · simp
  · simp
  · simpa using hB i j

theorem Bd.transpose' {n : ℕ} {M : Matrix (Fin n) (Fin n) (Ql p)} {c : ℝ} (h : Bd M c) : Bd Mᵀ c :=
  fun i j => h j i

theorem sg_neg_one_mul_self : sg p (Ql p) (-1) * sg p (Ql p) (-1) = 1 := by
  refine diag_sq (ι := Fin p) (K := Ql p) fun i => ?_
  by_cases h : (i : ℕ) ≤ p / 2 <;> simp [h]

theorem sg_neg_one_eq_diagonal : sg p (Ql p) (-1) = Matrix.diagonal fun i : Fin p => if (i : ℕ) ≤ p / 2 then (1 : Ql p) else -1 := by
  simp only [sg]; congr 1; ext i; split_ifs <;> simp
end stage4
end ArtinGaloisProofs.SchurConjugationElimination
