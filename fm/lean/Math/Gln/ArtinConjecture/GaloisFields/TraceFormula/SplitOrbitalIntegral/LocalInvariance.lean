import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegral.IdentityBall
set_option autoImplicit false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem norm_apply_and_inv_le_one_of_mem_Vb {G : Glob F k} (Q : QS G) (r : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε < 1) (p : Q.x.G r)
    (hp : p.val ∈ IdentityEntrywiseBall r ε) : (∀ i j, ‖p.val i j‖ ≤ 1) ∧ (∀ i j, ‖(p⁻¹).val i j‖ ≤ 1) := by
  have h1 := norm_entry_le_one_of_mem_identityEntrywiseBall r ε hε1.le p.val hp
  refine ⟨h1, fun i j => ?_⟩
  rw [Matrix.coe_units_inv]
  exact norm_inv_apply_le_one_of_norm_det_eq_one _ h1 (ultrametric_norm_det_eq_one _ ε hε hε1 hp) i j

theorem phi_inv {G : Glob F k} (Q : QS G) (n r : ℕ) (hr : r ≤ n) (ω : Q.x.Kˣ →* ℂˣ)
    (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hT : Q.Test ω Φ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ p₁ p₂ : Q.x.G r, p₁.val ∈ IdentityEntrywiseBall r ε → p₂.val ∈ IdentityEntrywiseBall r ε →
      ∀ s, Φ ((upperLeftBlockEmbed n p₁.val)⁻¹ * s * upperLeftBlockEmbed n p₂.val) = Φ s := by
  obtain ⟨⟨W, hW, hinv⟩, -, -⟩ := hT
  obtain ⟨ε, hε, hε1, hV⟩ := exists_eps Q n r W hW
  exact ⟨ε, hε, hε1, fun p₁ p₂ h₁ h₂ s => hinv s _ _ (hV _ h₁) (hV _ h₂) (isUnit_det_upperLeftBlockEmbed Q n r hr p₁)
    (isUnit_det_upperLeftBlockEmbed Q n r hr p₂)⟩

theorem V_part {G : Glob F k} (Q : QS G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (hT : Q.Test ω Φ) (hr : 2 * (r' + 1) < m + 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ p₁ p₂ : Q.x.G (r' + 1), p₁.val ∈ IdentityEntrywiseBall (r' + 1) ε → p₂.val ∈ IdentityEntrywiseBall (r' + 1) ε →
      ∀ s, Φ ((upperLeftBlockEmbed (m + 1) p₁.val)⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s) ∧
    (∀ a₁ a₂ p₁ p₂ : Q.x.G (r' + 1), p₁.val ∈ IdentityEntrywiseBall (r' + 1) ε → p₂.val ∈ IdentityEntrywiseBall (r' + 1) ε →
      (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂) := by
  obtain ⟨ε, hε, hε1, hΦ⟩ := phi_inv Q (m + 1) (r' + 1) (by omega) ω Φ hT
  refine ⟨ε, hε, hε1, hΦ, fun a₁ a₂ p₁ p₂ h₁ h₂ l₁ l₂ => ?_⟩
  obtain ⟨i₁, i₁'⟩ := norm_apply_and_inv_le_one_of_mem_Vb Q (r' + 1) ε hε.le hε1 p₁ h₁
  obtain ⟨i₂, i₂'⟩ := norm_apply_and_inv_le_one_of_mem_Vb Q (r' + 1) ε hε.le hε1 p₂ h₂
  have hlast : (⟨r' + 1 - 1, by omega⟩ : Fin (r' + 1)) = Fin.last r' := Fin.ext (by simp)
  have hd : ∀ (p : Q.x.G (r' + 1)), (∀ j, p.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      ∀ bF, dlt Q (m + 1) (r' + 1) hr (by omega) p.val bF = 0 := by
    intro p hl bF
    apply superdiagonalCorrection_eq_zero_of_mirabolic
    intro c
    rw [hlast, hl c, Matrix.one_apply]
    by_cases e : c = Fin.last r'
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg (Ne.symm e)]
  refine HH_mul_right_eq_of_character_dlt_eq_one Q (m + 1) (r' + 1) hr (by omega) Φ a₁ a₂ p₁ p₂ i₁ i₁' i₂ i₂' (hΦ p₁ p₂ h₁ h₂) ?_
  intro bM bF bF' _
  rw [hd p₁ l₁, hd p₂ l₂, AddChar.map_zero_eq_one]
  simp
end ArtinGaloisProofs.SplitLocalKernelBlocks
