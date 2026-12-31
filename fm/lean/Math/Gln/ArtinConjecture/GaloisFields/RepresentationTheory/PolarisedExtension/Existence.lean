import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolarisedExtension.Intertwiner
set_option autoImplicit false
open IsLocalRing Matrix

namespace ArtinGaloisProofs.PolarisedExtension

section
variable {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R]
  [IsLocalRing R] {f : ℕ} {π : G →* Multiplicative (ZMod f)}

theorem pow_f_eq (h10 : ArtinGalois.ReciprocityTheoremAssembly.R10_2) (h2 : IsUnit (2 : R)) (r' : π.ker →* Matrix n n R) (τ : G)
    (hτ : π τ = Multiplicative.ofAdd 1) (c : G →* G) (hc : ∀ g, π (c g) = π g)
    (V : G →* Matrix n n (ResidueField R)) (hsp : ArtinGalois.ReciprocityTheoremAssembly.Spans r')
    (hV : ∀ g : π.ker, (r' g).map (residue R) = V g) (hVτ : V τ = 1)
    (X Q Qi : Matrix n n R) (hXr : X.map (residue R) = 1)
    (hX : ∀ k ∈ π.ker, X * rho π r' k = rho π r' (τ * k * τ⁻¹) * X)
    (hQ2 : Q * Qi = 1) (hQ : ∀ k ∈ π.ker, (rho π r' k)ᵀ * Q * rho π r' (c k) = Q)
    (hF1 : Xᵀ * Q * X * rho π r' (τ⁻¹ * c τ) = Q) :
    X ^ f = rho π r' (τ ^ f) := by
  have hf := tau_pow_mem τ hτ
  have hfi := inv_mem hf
  have hcomm : ∀ κ : π.ker, (rho π r' (τ ^ f)⁻¹ * X ^ f) * r' κ
      = r' κ * (rho π r' (τ ^ f)⁻¹ * X ^ f) := by
    intro κ
    have hk := κ.2
    rw [← rho_coe π r' κ, Matrix.mul_assoc, pow_intertw r' τ X hX f _ hk,
      rho_mul π r' (mul_mem hf hk) hfi, rho_mul π r' hf hk]
    simp only [← Matrix.mul_assoc]
    rw [← rho_mul π r' hfi hf, inv_mul_cancel, rho_one, Matrix.one_mul]
  obtain ⟨lam, hlam⟩ := comm_scalar h10 r' hsp _ hcomm
  have hXf : X ^ f = lam • rho π r' (τ ^ f) := by
    calc X ^ f = rho π r' (τ ^ f) * (rho π r' (τ ^ f)⁻¹ * X ^ f) := by
          rw [← Matrix.mul_assoc, ← rho_mul π r' hf hfi, mul_inv_cancel, rho_one, Matrix.one_mul]
      _ = lam • rho π r' (τ ^ f) := by rw [hlam, Matrix.mul_smul, Matrix.mul_one]
  have hlamr : residue R lam = 1 := by
    have h1 := congrArg (fun M => M.map (residue R)) hlam
    rw [red_mul, red_pow, hXr, one_pow, Matrix.mul_one, rho_of_mem π r' hfi, hV, red_smul,
      red_one] at h1
    exact scalar_eq_one _ (h1.symm.trans (V_pow_inv τ hVτ f))
  have h3 : (lam * lam) • Q = Q := by
    have e : rho π r' (τ ^ f) * rho π r' ((τ ^ f)⁻¹ * c τ ^ f) = rho π r' (c (τ ^ f)) := by
      rw [← rho_mul π r' hf (b_mem τ c hc f), mul_inv_cancel_left, map_pow]
    calc (lam * lam) • Q
        = (lam * lam) • ((rho π r' (τ ^ f))ᵀ * Q *
            (rho π r' (τ ^ f) * rho π r' ((τ ^ f)⁻¹ * c τ ^ f))) := by rw [e, hQ _ hf]
      _ = (X ^ f)ᵀ * Q * X ^ f * rho π r' ((τ ^ f)⁻¹ * c τ ^ f) := by
          rw [hXf, transpose_smul]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = Q := Phi_form r' τ X c Q hX hc hF1 f
  have hsq : lam * lam = 1 := by
    have h4 := congrArg (· * Qi) h3
    simp only [Matrix.smul_mul, hQ2] at h4
    exact scalar_eq_one _ h4
  rw [hXf, eq_one_of_sq h2 lam hlamr hsq, one_smul]

theorem exists_ext [IsAdicComplete (maximalIdeal R) R] [NeZero f] (h10 : ArtinGalois.ReciprocityTheoremAssembly.R10_2)
    (h2 : IsUnit (2 : R)) (τ : G) (hτ : π τ = Multiplicative.ofAdd 1) (c : G →* G)
    (hc : ∀ g, π (c g) = π g) (r' : π.ker →* Matrix n n R) (V : G →* Matrix n n (ResidueField R))
    (hsp : ArtinGalois.ReciprocityTheoremAssembly.Spans r')
    (hconj : ∀ g g' : π.ker, (g' : G) = τ * g * τ⁻¹ → (r' g').trace = (r' g).trace)
    (polarization_condition : ∀ g g' : π.ker, (g' : G) = c g → (r' g').trace = (r' g⁻¹).trace)
    (hV : ∀ g : π.ker, (r' g).map (residue R) = V g) (hVτ : V τ = 1) (hVp : ArtinGalois.ReciprocityTheoremAssembly.Pol c V) :
    ∃ r : G →* Matrix n n R, (∀ g : π.ker, r g = r' g) ∧ ArtinGalois.ReciprocityTheoremAssembly.Pol c r ∧
      ∀ g, (r g).map (residue R) = V g := by
  obtain ⟨X1, hX1r, hX1⟩ := exists_X1 h10 r' τ V hsp hconj hV hVτ
  obtain ⟨Q, Qi, hQ1, hQ2, hQ⟩ := exists_Q h10 r' hsp c hc polarization_condition
  obtain ⟨X, hXr, hX, hF1⟩ :=
    exists_pinned h10 h2 r' τ c hc V hsp hV hVτ hVp X1 Q Qi hX1r hX1 hQ1 hQ2 hQ
  have hP := pow_f_eq h10 h2 r' τ hτ c hc V hsp hV hVτ X Q Qi hXr hX hQ2 hQ hF1
  obtain ⟨r, hr⟩ := exists_hom r' τ X hX hτ hP
  refine ⟨r, ?_, ?_, ?_⟩
  · intro g
    rw [hr g 0 (by simp)]
    simp [Phi, rho_coe]
  · exact pol_of_form r c Q Qi hQ1 hQ2 (form_of_hom r' τ X c Q hX hc hτ hQ hF1 r hr)
  · intro g
    rw [hr g _ (memD_idx τ hτ g)]
    exact Phi_red r' τ X hV hVτ hXr (memD_idx τ hτ g)

end
end ArtinGaloisProofs.PolarisedExtension
