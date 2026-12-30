import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovNorm
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedInertPeriod

def rat {x : LocalCorrespondence.LF} {m : ℕ} (t : x.G (m + 1)) (a : Fin (m + 1)) : x.K :=
  if h : a.val + 1 < m + 1 then t.val a a * (t.val ⟨a.val + 1, h⟩ ⟨a.val + 1, h⟩)⁻¹ else 1

theorem inv_val_diag {x : LocalCorrespondence.LF} {m : ℕ} (t : x.G (m + 1)) (ht : t.val.IsDiag) :
    t.val = diagonal (fun i => t.val i i) ∧ (t⁻¹ : x.G (m + 1)).val = diagonal (fun i => (t.val i i)⁻¹) ∧
      ∀ i, t.val i i ≠ 0 := by
  have hd : t.val = diagonal (fun i => t.val i i) := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h; simp
    · rw [diagonal_apply_ne _ h]; exact ht h
  have hne : ∀ i, t.val i i ≠ 0 := by
    intro i h0
    have hdet : t.val.det ≠ 0 := by
      have := t.isUnit.map (detMonoidHom)
      exact this.ne_zero
    rw [hd, det_diagonal] at hdet
    exact hdet (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  refine ⟨hd, ?_, hne⟩
  set d : Fin (m + 1) → x.K := fun i => t.val i i with hdd
  have h2 : diagonal (fun i => (d i)⁻¹) * t.val = 1 := by
    rw [hd, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hne i)
  have h3 : t.val * (t⁻¹ : x.G (m + 1)).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc (t⁻¹ : x.G (m + 1)).val = diagonal (fun i => (d i)⁻¹) * t.val * (t⁻¹ : x.G (m + 1)).val := by
        rw [h2, one_mul]
    _ = diagonal (fun i => (d i)⁻¹) := by rw [Matrix.mul_assoc, h3, mul_one]

theorem cs_vals (hCS : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.ShintaniFormulaHeckeEigenfunction) {x : LocalCorrespondence.LF} {m : ℕ} (σ : LocalCorrespondence.Irr x (m + 1)) (ψ : AddChar x.K Circle)
    (t : x.G (m + 1)) (ht : t.val.IsDiag) (W : x.G (m + 1) → ℂ) (hW : W ∈ σ.Wh ψ)
    (hK : ∀ (a u : x.G (m + 1)), (∀ i j, ‖u.val i j‖ ≤ 1) → (∀ i j, ‖(u⁻¹ : x.G (m + 1)).val i j‖ ≤ 1) →
      W (a * u) = W a) (ht1 : W t = 1)
    (hc : ∀ a : Fin (m + 1), a.val < m →
      (∀ y : x.K, ‖y‖ ≤ 1 → ψ (rat t a * y) = 1) ∧ ∃ y : x.K, ‖y‖ ≤ RamanujanSelberg.q x.v ∧ ψ (rat t a * y) ≠ 1)
    (α : Fin (m + 1) → ℂ) (hH : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.HeckeEig x α W) (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (l : Fin (m + 1) → ℤ) :
    W (t * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.uniformizerPowerDiagonal x ϖ l) =
      if Antitone l then (Real.sqrt x.q : ℂ) ^ (-(∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * l i)) *
        ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight l α else 0 := by
  obtain ⟨hd, hdi, hne0⟩ := inv_val_diag t ht
  have key := hCS x m ψ (rat t) α ϖ (fun g => W (t * g)) hϖ hc ?_ ?_ ?_ l
  · simp only [mul_one, ht1] at key
    rw [key]
  · intro u g hu hu1
    obtain ⟨Λ, a, hΛ, rfl⟩ := hW
    have hconj : (t * u * t⁻¹ : x.G (m + 1)).val = of fun i j =>
        t.val i i * u.val i j * (t.val j j)⁻¹ := by
      rw [Units.val_mul, Units.val_mul, hdi]
      conv_lhs => rw [hd]
      ext i j
      simp [mul_diagonal, diagonal_mul]
    have hbt : (t * u * t⁻¹ : x.G (m + 1)).val.BlockTriangular id := by
      intro i j hij
      rw [hconj, of_apply, hu hij, mul_zero, zero_mul]
    have hone : ∀ i, (t * u * t⁻¹ : x.G (m + 1)).val i i = 1 := by
      intro i; rw [hconj]; simp only [of_apply, hu1 i, mul_one]
      exact mul_inv_cancel₀ (hne0 i)
    have e1 : t * (u * g) = (t * u * t⁻¹) * (t * g) := by group
    show Λ (σ.π (t * (u * g)) a) = _ * Λ (σ.π (t * g) a)
    rw [e1, map_mul, Module.End.mul_apply, hΛ _ hbt hone]
    have hs : (∑ i, ∑ j, if i.val + 1 = j.val then (t * u * t⁻¹ : x.G (m + 1)).val i j else 0) =
        ∑ i, ∑ j, if i.val + 1 = j.val then rat t i * u.val i j else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    · rw [hs]
    split_ifs with hij
    · rw [hconj]; simp only [of_apply, rat]
      have hlt : i.val + 1 < m + 1 := by have := j.isLt; omega
      rw [dif_pos hlt]
      have hj : j = ⟨i.val + 1, hlt⟩ := Fin.ext hij.symm
      subst hj; ring
    · rfl
  · intro a' u hu hu'
    show W (t * (a' * u)) = W (t * a')
    rw [← mul_assoc]; exact hK _ u hu hu'
  · intro ϖ' hϖ' i hi g
    have := hH ϖ' hϖ' i hi (t * g)
    unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.localHeckeOperator at this ⊢
    simp only [mul_assoc] at this ⊢
    exact this

end ArtinGaloisProofs.UnramifiedInertPeriod
