import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.SplitInvariance
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology
noncomputable section
namespace ArtinGaloisProofs.LocalDataUniqueness
open ArtinGalois.LocalZetaUnfolding ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem upperLeftBlockEmbed_continuous (x : LocalCorrespondence.LF) (n r : ℕ) : Continuous (upperLeftBlockEmbed (x := x) n (r := r)) := by
  refine continuous_matrix fun i j => ?_
  simp only [upperLeftBlockEmbed, Matrix.of_apply]
  split_ifs
  · exact (continuous_id.matrix_elem _ _)
  · exact continuous_const
  · exact continuous_const

theorem upperLeftBlockEmbed_det_isUnit {x : LocalCorrespondence.LF} {n r : ℕ} (hle : r ≤ n) (P : x.G r) : IsUnit (upperLeftBlockEmbed n P.val).det := by
  have : upperLeftBlockEmbed n P.val * upperLeftBlockEmbed n (P⁻¹).val = 1 := by
    rw [← ArtinGaloisProofs.SplitOrbitalJointIntegrability.upperLeftBlockEmbed_mul₄ hle, Units.mul_inv, ArtinGaloisProofs.SplitOrbitalJointIntegrability.upperLeftBlockEmbed_one₃]
  exact Matrix.isUnit_det_of_right_inverse this

theorem exS (hSp : ArtinGalois.AutomorphicHeckeAnalysis.SpecialWhittakerExistence.SpecEx) : ExS := by
  intro F k _ _ _ _ _ G Q m r' hr σ₁ σ₂ hg1 hg2 ω ω' Φ E E' hT hT'
  have hle : r' + 1 ≤ m + 1 := by omega
  obtain ⟨VΦ, hVΦ, hΦinv⟩ := hT.1
  obtain ⟨VE, hVE, hEinv⟩ := E.level
  obtain ⟨VE', hVE', hE'inv⟩ := E'.level
  have hN : upperLeftBlockEmbed (m + 1) ⁻¹' (VΦ ∩ VE ∩ VE') ∈ 𝓝 (1 : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) := by
    refine (upperLeftBlockEmbed_continuous Q.x (m + 1) (r' + 1)).continuousAt.preimage_mem_nhds ?_
    rw [ArtinGaloisProofs.SplitOrbitalJointIntegrability.upperLeftBlockEmbed_one₃]
    exact inter_mem (inter_mem hVΦ hVE) hVE'
  obtain ⟨l₁, hl₁⟩ := V_small hN
  obtain ⟨l₂, hl₂⟩ := hSp Q.x Q.D r' σ₁ hg1 Q.D.ψ⁻¹ (Or.inr rfl)
  obtain ⟨l₃, hl₃⟩ := hSp Q.x Q.D r' σ₂ hg2 Q.D.ψ (Or.inl rfl)
  have hl1 : l₁ ≤ max (max l₁ (max l₂ l₃)) 1 := by omega
  obtain ⟨W₁, hW₁, hs1⟩ := hl₂ (max (max l₁ (max l₂ l₃)) 1) (by omega)
  obtain ⟨W₂, hW₂, hs2⟩ := hl₃ (max (max l₁ (max l₂ l₃)) 1) (by omega)
  have hinv : ∀ p : Q.x.G (r' + 1), (upperLeftBlockEmbed (m + 1) p.val)⁻¹ = upperLeftBlockEmbed (m + 1) p.val⁻¹ := fun p => by
    rw [ArtinGaloisProofs.SplitOrbitalConvergence.upperLeftBlockEmbed_inv Q hle p, Matrix.coe_units_inv]
  refine ⟨{p | ∀ i j, ‖(p - 1) i j‖ ≤ (Q.x.q : ℝ) ^ (-((max (max l₁ (max l₂ l₃)) 1 : ℕ) : ℤ))},
    V_nhds _, ArtinGaloisProofs.z6int2.isCompact_setOf_inK _ _, fun p hp q hq => ArtinGaloisProofs.z6int2.inK_mul_of_norm_sub_one_le hp hq, ?_, ?_, ?_,
    W₁, hW₁, W₂, hW₂, hs1, hs2⟩
  · intro a₁ a₂ p₁ p₂ hp₁ hp₂ hl₁' hl₂'
    have m1 := hl₁ _ hl1 p₁.val hp₁
    have m2 := hl₁ _ hl1 p₂.val hp₂
    exact HH_mul_right_split_of_invariant Q hr Φ p₁ p₂ (V_det (by omega) hp₁) (V_det (by omega) hp₂) hl₁' hl₂'
      (fun s => hΦinv s _ _ m1.1.1 m2.1.1 (upperLeftBlockEmbed_det_isUnit hle p₁) (upperLeftBlockEmbed_det_isUnit hle p₂)) a₁ a₂
  · intro o g₁ g₂ p₁ p₂ hp₁ hp₂ _ _ h₁ h₂ e₁ e₂
    have m1 := hl₁ _ hl1 p₁.val hp₁
    have m2 := hl₁ _ hl1 p₂.val hp₂
    refine ⟨(hEinv o g₁ h₁ (by rw [e₁]; exact m1.1.2)).1, (hEinv o g₂ h₂ (by rw [e₂]; exact m2.1.2)).2.1, fun s => ?_⟩
    rw [← hinv]
    exact hΦinv s _ _ m1.1.1 m2.1.1 (upperLeftBlockEmbed_det_isUnit hle p₁) (upperLeftBlockEmbed_det_isUnit hle p₂)
  · intro o g₁ g₂ p₁ p₂ hp₁ hp₂ _ _ h₁ h₂ e₁ e₂
    have m1 := hl₁ _ hl1 p₁.val hp₁
    have m2 := hl₁ _ hl1 p₂.val hp₂
    refine ⟨(hE'inv o g₁ h₁ (by rw [e₁]; exact m1.2)).1, (hE'inv o g₂ h₂ (by rw [e₂]; exact m2.2)).2.1, fun s => ?_⟩
    rw [← hinv]
    exact hΦinv s _ _ m1.1.1 m2.1.1 (upperLeftBlockEmbed_det_isUnit hle p₁) (upperLeftBlockEmbed_det_isUnit hle p₂)

end ArtinGaloisProofs.LocalDataUniqueness
