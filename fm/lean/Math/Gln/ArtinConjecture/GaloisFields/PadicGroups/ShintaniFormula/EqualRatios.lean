import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.Transfer
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShintaniRecursion
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph

variable {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k} {N : ℕ}

theorem main (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (hN : 0 < N) {ψ : AddChar (Fv k w) Circle} {t : GL (Fin N) (Fv k w)}
    (hT : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.IsDiagonalNormalizingAddChar w ψ t) {e : Fin N → ℂ} {W : GL (Fin N) (Fv k w) → ℂ} (h0 : ∀ i, e i ≠ 0)
    (hS : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.IsTranslatedSphericalWhittaker w ψ t e W) :
    (∀ μ : Fin N → ℤ, W (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.cocharacterDiagonal D μ) = W 1 * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace.casselmanShalikaValue₂ w μ e) ∧
      (W 1 = 0 → ∀ g, W g = 0) := by
  obtain ⟨hdiag, hadj⟩ := hT
  set τ : Fin N → Fv k w := fun i => t.val i i with hτ
  have ht : t.val = diagonal τ := hdiag.diagonal_diag.symm
  have hτ0 : ∀ i, τ i ≠ 0 := by
    intro i hi
    have hdet : t.val.det ≠ 0 := (Matrix.isUnits_det_units t).ne_zero
    apply hdet; rw [ht, det_diagonal]; exact Finset.prod_eq_zero (mem_univ i) hi
  let a0 : Fin N := ⟨0, hN⟩
  obtain ⟨c0, ψ', hc0, hψ', hψc, hnorm⟩ : ∃ (c0 : Fv k w) (ψ' : AddChar (Fv k w) Circle), c0 ≠ 0 ∧ Unram w ψ' ∧
      (1 < N → ∀ y, ψ (c0 * y) = ψ' y) ∧ ∀ a b : Fin N, b.val = a.val + 1 → ‖τ a * (τ b)⁻¹‖ = ‖c0‖ := by
    by_cases hN1 : 1 < N
    · let a1 : Fin N := ⟨1, hN1⟩
      obtain ⟨h1, h2⟩ := hadj a0 a1 rfl
      have hc : τ a0 * (τ a1)⁻¹ ≠ 0 := mul_ne_zero (hτ0 _) (inv_ne_zero (hτ0 _))
      refine ⟨τ a0 * (τ a1)⁻¹, ψ.mulShift (τ a0 * (τ a1)⁻¹), hc, ⟨fun x hx => ?_, ?_⟩, fun _ y => ?_,
        fun a b hab => ?_⟩
      · rw [AddChar.mulShift_apply]; exact h1 x hx
      · obtain ⟨y, hy, hne⟩ := h2
        exact ⟨y, hy, by rw [AddChar.mulShift_apply]; exact hne⟩
      · rw [AddChar.mulShift_apply]
      · obtain ⟨g1, g2⟩ := hadj a b hab
        have hab0 : τ a * (τ b)⁻¹ ≠ 0 := mul_ne_zero (hτ0 _) (inv_ne_zero (hτ0 _))
        exact le_antisymm (norm_le_of hab0 g1 h2) (norm_le_of hc h1 g2)
    · obtain ⟨a, ha, -⟩ := RankinSelbergTheory.ex_unr (v := w) D.cont D.ne
      exact ⟨1, _, one_ne_zero, ha, fun h => absurd h hN1, fun a b hab => absurd hab (by have := b.2; omega)⟩
  have hτn : ∀ (m : ℕ) (hm : m < N), ‖τ ⟨m, hm⟩‖ = ‖τ a0‖ * ‖c0⁻¹‖ ^ m := by
    intro m
    induction m with
    | zero => intro hm; simp [a0]
    | succ m ih =>
      intro hm
      have h := hnorm ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
      have hm0 : ‖τ ⟨m + 1, hm⟩‖ ≠ 0 := norm_ne_zero_iff.2 (hτ0 _)
      have hc0' : ‖c0‖ ≠ 0 := norm_ne_zero_iff.2 hc0
      rw [norm_mul, norm_inv] at h
      rw [pow_succ, ← mul_assoc, ← ih (by omega), norm_inv, ← h]
      field_simp
      rw [div_self (norm_ne_zero_iff.2 (hτ0 _))]
  set σ : Fin N → Fv k w := fun i => τ a0 * c0⁻¹ ^ i.val with hσ
  have hσ0 : ∀ i, σ i ≠ 0 := fun i => mul_ne_zero (hτ0 _) (pow_ne_zero _ (inv_ne_zero hc0))
  let ud : Fin N → (Fv k w)ˣ := fun i => Units.mk0 (σ i * (τ i)⁻¹) (mul_ne_zero (hσ0 i) (inv_ne_zero (hτ0 i)))
  have hdK : dg ud ∈ RamanujanSelberg.KO w N := by
    rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
    refine diagonal_mem_integralGL_iff.2 fun i => ?_
    show ‖σ i * (τ i)⁻¹‖ = 1
    have := hτn i.val i.2
    rw [norm_mul, norm_inv, hσ, norm_mul, norm_pow]
    simp only [Fin.eta] at this
    rw [this, mul_inv_cancel₀ (by rw [← this]; exact norm_ne_zero_iff.2 (hτ0 i))]
  have hs : (t * dg ud).val = diagonal σ := by
    rw [Units.val_mul, ht, diagonalGL_val, diagonal_mul_diagonal]
    congr 1; funext i
    show τ i * (σ i * (τ i)⁻¹) = σ i
    field_simp [hτ0 i]
  have hσc : ∀ a b : Fin N, a.val + 1 = b.val → σ a * (σ b)⁻¹ = c0 := fun a b hab => by
    rw [hσ]; simp only
    rw [← hab, pow_succ]
    field_simp [hτ0 a0, hc0]
  exact conv D hψ' hψc h0 hS rfl hdK hs hσ0 hσc

end ArtinGaloisProofs.ShintaniRecursion
