import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolarisedExtension.InvariantForm
set_option autoImplicit false
open IsLocalRing Matrix

namespace ArtinGaloisProofs.PolarisedExtension

section
variable {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R]
  [IsLocalRing R] {f : ℕ} {π : G →* Multiplicative (ZMod f)}

theorem exists_pinned [IsAdicComplete (maximalIdeal R) R] (h10 : ArtinGalois.ReciprocityTheoremAssembly.R10_2)
    (h2 : IsUnit (2 : R)) (r' : π.ker →* Matrix n n R) (τ : G) (c : G →* G)
    (hc : ∀ g, π (c g) = π g) (V : G →* Matrix n n (ResidueField R)) (hsp : ArtinGalois.ReciprocityTheoremAssembly.Spans r')
    (hV : ∀ g : π.ker, (r' g).map (residue R) = V g) (hVτ : V τ = 1) (hVp : ArtinGalois.ReciprocityTheoremAssembly.Pol c V)
    (X1 Q Qi : Matrix n n R) (hX1r : X1.map (residue R) = 1)
    (hX1 : ∀ k ∈ π.ker, X1 * rho π r' k = rho π r' (τ * k * τ⁻¹) * X1)
    (hQ1 : Qi * Q = 1) (hQ2 : Q * Qi = 1)
    (hQ : ∀ k ∈ π.ker, (rho π r' k)ᵀ * Q * rho π r' (c k) = Q) :
    ∃ X : Matrix n n R, X.map (residue R) = 1 ∧
      (∀ k ∈ π.ker, X * rho π r' k = rho π r' (τ * k * τ⁻¹) * X) ∧
      Xᵀ * Q * X * rho π r' (τ⁻¹ * c τ) = Q := by
  have hk0 : τ⁻¹ * c τ ∈ π.ker := by simpa using b_mem τ c hc 1
  have hExp_neg_tsum_add_half_pairing : V τ⁻¹ = 1 := by simpa using V_pow_inv τ hVτ 1
  obtain ⟨Bm, hBm⟩ : ∃ Bm, Bm = X1ᵀ * Q * X1 * rho π r' (τ⁻¹ * c τ) := ⟨_, rfl⟩
  have hBinv : ∀ k ∈ π.ker, (rho π r' k)ᵀ * Bm * rho π r' (c k) = Bm := by
    intro k hk
    have hk' : τ * k * τ⁻¹ ∈ π.ker := π.normal_ker.conj_mem k hk τ
    have hck' : c (τ * k * τ⁻¹) ∈ π.ker :=
      MonoidHom.mem_ker.2 (by rw [hc]; exact MonoidHom.mem_ker.1 hk')
    have hck : c k ∈ π.ker := MonoidHom.mem_ker.2 (by rw [hc]; exact MonoidHom.mem_ker.1 hk)
    have hm : τ⁻¹ * c (τ * k * τ⁻¹) * τ ∈ π.ker := by
      simpa using π.normal_ker.conj_mem _ hck' τ⁻¹
    have t1 : ∀ Y : Matrix n n R,
        (rho π r' k)ᵀ * (X1ᵀ * Y) = X1ᵀ * ((rho π r' (τ * k * τ⁻¹))ᵀ * Y) := by
      intro Y
      have := congrArg Matrix.transpose (hX1 k hk)
      rw [transpose_mul, transpose_mul] at this
      rw [← Matrix.mul_assoc, this, Matrix.mul_assoc]
    have t2 : X1 * (rho π r' (τ⁻¹ * c τ) * rho π r' (c k))
        = rho π r' (c (τ * k * τ⁻¹)) * (X1 * rho π r' (τ⁻¹ * c τ)) := by
      have e : (τ⁻¹ * c τ) * c k = (τ⁻¹ * c (τ * k * τ⁻¹) * τ) * (τ⁻¹ * c τ) := by
        simp only [map_mul, map_inv]; group
      rw [← rho_mul π r' hk0 hck, e, rho_mul π r' hm hk0, ← Matrix.mul_assoc, hX1 _ hm,
        Matrix.mul_assoc]
      have e2 : τ * (τ⁻¹ * c (τ * k * τ⁻¹) * τ) * τ⁻¹ = c (τ * k * τ⁻¹) := by group
      rw [e2]
    have t3 : ∀ Y : Matrix n n R, (rho π r' (τ * k * τ⁻¹))ᵀ *
        (Q * (rho π r' (c (τ * k * τ⁻¹)) * Y)) = Q * Y := by
      intro Y
      simpa only [Matrix.mul_assoc] using congrArg (· * Y) (hQ _ hk')
    rw [hBm]
    simp only [Matrix.mul_assoc]
    rw [t1, t2, t3]
  have hcommZ : ∀ κ : π.ker, (Bm * Qi)ᵀ * r' κ = r' κ * (Bm * Qi)ᵀ := by
    intro κ
    have hk := κ.2
    have hQk := hQ _ hk
    have hBk := hBinv _ hk
    rw [← rho_coe π r' κ]
    have u1 : rho π r' (c κ) * Qi * (rho π r' κ)ᵀ = Qi := by
      have h1 : (Qi * (rho π r' κ)ᵀ * Q) * rho π r' (c κ) = 1 := by
        calc (Qi * (rho π r' κ)ᵀ * Q) * rho π r' (c κ)
            = Qi * ((rho π r' κ)ᵀ * Q * rho π r' (c κ)) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hQk, hQ1]
      rw [mul_eq_one_comm] at h1
      calc rho π r' (c κ) * Qi * (rho π r' κ)ᵀ
          = rho π r' (c κ) * (Qi * (rho π r' κ)ᵀ * Q) * Qi := by
            simp only [Matrix.mul_assoc, hQ2, Matrix.mul_one]
        _ = Qi := by rw [h1, Matrix.one_mul]
    have h : (rho π r' κ)ᵀ * (Bm * Qi) = Bm * Qi * (rho π r' κ)ᵀ := by
      calc (rho π r' κ)ᵀ * (Bm * Qi)
          = (rho π r' κ)ᵀ * Bm * (rho π r' (c κ) * Qi * (rho π r' κ)ᵀ) := by
            rw [u1, Matrix.mul_assoc]
        _ = ((rho π r' κ)ᵀ * Bm * rho π r' (c κ)) * Qi * (rho π r' κ)ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Bm * Qi * (rho π r' κ)ᵀ := by rw [hBk]
    have h' := congrArg Matrix.transpose h
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using h'
  obtain ⟨ν, hν⟩ := comm_scalar h10 r' hsp _ hcommZ
  have hBν : Bm = ν • Q := by
    have h1 := congrArg Matrix.transpose hν
    rw [transpose_transpose, transpose_smul, transpose_one] at h1
    calc Bm = Bm * Qi * Q := by rw [Matrix.mul_assoc, hQ1, Matrix.mul_one]
      _ = ν • Q := by rw [h1, Matrix.smul_mul, Matrix.one_mul]
  have hVk0 : V (τ⁻¹ * c τ) = residue R ν • 1 := by
    have h1 := congrArg (fun M => M.map (residue R)) hBν
    rw [hBm, red_mul, red_mul, red_mul, transpose_map, hX1r, transpose_one, Matrix.one_mul,
      Matrix.mul_one, rho_of_mem π r' hk0, hV, red_smul] at h1
    have hQ1r : Qi.map (residue R) * Q.map (residue R) = 1 := by rw [← red_mul, hQ1, red_one]
    calc V (τ⁻¹ * c τ) = Qi.map (residue R) * (Q.map (residue R) * V (τ⁻¹ * c τ)) := by
          rw [← Matrix.mul_assoc, hQ1r, Matrix.one_mul]
      _ = residue R ν • 1 := by
          rw [show V (τ⁻¹ * c τ) = V ((⟨τ⁻¹ * c τ, hk0⟩ : π.ker) : G) from rfl, h1,
            Matrix.mul_smul, hQ1r]
  obtain ⟨κ, hκ⟩ := exists_unit_trace r' hsp 1 1 (Matrix.one_mul 1)
  rw [Matrix.one_mul] at hκ
  have ht : residue R (r' κ).trace ≠ 0 := (residue_ne_zero_iff_isUnit _).2 hκ
  have hVκ : (V κ).trace = residue R (r' κ).trace := by rw [← hV, red_trace]
  have hcτ : V (c τ) = residue R ν • 1 := by
    have : c τ = τ * (τ⁻¹ * c τ) := by group
    rw [this, map_mul, hVτ, Matrix.one_mul]; exact hVk0
  have e1 : (V (c (τ * (κ : G)⁻¹))).trace = residue R ν * (V κ).trace := by
    rw [map_mul, map_mul, hcτ, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, hVp,
      inv_inv]
  have e2 : (V ((τ * (κ : G)⁻¹)⁻¹)).trace = (V κ).trace := by
    rw [_root_.mul_inv_rev, inv_inv, map_mul, hExp_neg_tsum_add_half_pairing, Matrix.mul_one]
  have e3 : residue R ν * (V κ).trace = 1 * (V κ).trace := by
    rw [← e1, hVp, e2, one_mul]
  have hνr : residue R ν = 1 := mul_right_cancel₀ (by rw [hVκ]; exact ht) e3
  obtain ⟨μ, hμ, hμr⟩ := exists_sqrt h2 ν hνr
  refine ⟨μ • X1, ?_, ?_, ?_⟩
  · rw [red_smul, hX1r, hμr, one_smul]
  · intro k hk
    rw [Matrix.smul_mul, Matrix.mul_smul, hX1 k hk]
  · have : (μ • X1)ᵀ * Q * (μ • X1) * rho π r' (τ⁻¹ * c τ) = (μ * μ) • Bm := by
      rw [hBm, transpose_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [this, hBν, smul_smul, hμ, one_smul]

end
end ArtinGaloisProofs.PolarisedExtension
