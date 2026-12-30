import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.SphericalSums
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par ArtinGalois.Aut Matrix
open LocalCorrespondence (lf WD)

theorem unit_cast {x : LocalCorrespondence.LF} {Φ : x.W} {n m : ℕ} (h : n = m) {V : WD x n} {U : WD x m}
    (hI : (h ▸ V : WD x m).Iso U) (hN : V.N = 0)
    (he : ∀ (μ : ℂ) (a : Fin n → ℂ), a ≠ 0 → V.ρ Φ *ᵥ a = μ • a → ‖μ‖ = 1) :
    U.N = 0 ∧ ∀ (μ : ℂ) (a : Fin m → ℂ), a ≠ 0 → U.ρ Φ *ᵥ a = μ • a → ‖μ‖ = 1 := by
  subst h
  obtain ⟨X, hXN, hXρ⟩ := hI
  have hXX : X.val * X⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXX' : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  constructor
  · have h0 : U.N * X.val = 0 := by rw [hXN, hN, Matrix.mul_zero]
    calc U.N = U.N * X.val * X⁻¹.val := by rw [Matrix.mul_assoc, hXX, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  · intro μ a ha he'
    refine he μ (X⁻¹.val *ᵥ a) (fun h0 => ha ?_) ?_
    · have := congrArg (X.val *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, hXX] using this
    · have hV : V.ρ Φ = X⁻¹.val * U.ρ Φ * X.val := by
        rw [Matrix.mul_assoc, hXρ, ← Matrix.mul_assoc, hXX', Matrix.one_mul]
      rw [hV, Matrix.mulVec_mulVec, Matrix.mul_assoc (X⁻¹.val * U.ρ Φ), hXX, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, he', Matrix.mulVec_smul]

theorem locEig_of (hLB : ArtinGalois.RamifiedPlaceBounds.LocBdW) : LocEig := by
  unfold LocEig
  intro htemperedMember hSubgroupTreeOfCharts hMain hGW hMS hCT hE2 hA12 k k' L K _ _ _ _ hS T Tw hB hd a ε r hL Bv hBv hn hAE
  obtain ⟨θB, hθB, hBgd⟩ := exists_dual_eigenvalue_bound hMain hMS hL Bv hBv
  obtain ⟨e₁, he₁⟩ := hLB ⟨hSubgroupTreeOfCharts, hMain, hGW, hMS, hCT, hE2, hA12⟩ k k' L K hS T Tw hB hd
  refine ⟨1 / 2 - θB, by linarith, e₁, ?_⟩
  intro e he t ht SK m c η SKp hc hBC hη hpl Φ hΦ i v hv l y hy hy0 hyl
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  have hsph := sph_all (hS.le1.trans hS.le2) hBC
  have hU := isobaric_unitary_of_isBC_of_memBC htemperedMember hS Tw e t ht SK hBC
  obtain ⟨Ψ, θ, hθ, hsum, hpar⟩ := sum_fam hSubgroupTreeOfCharts hMain hL SK hsph
  obtain ⟨w, hw, hvw⟩ := hpl v hv
  have hbdd : ArtinGalois.RamifiedPlaceBounds.Bdd (Ψ.fin v) :=
    he₁ e he t ht SK hsph hBC a ε r hL v (by rw [hvw]; exact hw) _ _ (hpar v)
  have hsb := summand_bdd (hsum v) (fun j => by rw [hU j, Complex.ofReal_zero]) hbdd (c i) (Φ v)
  obtain ⟨φ, ψ, ψ', hφ, hψ, hD, hT⟩ := (hη i).2
  obtain ⟨h, hI⟩ := fam_iso hMain hL (hθ (c i)) hφ
  obtain ⟨hN', hb'⟩ := unit_cast h (hI v) hsb.1 hsb.2
  have hgφ : ArtinGaloisProofs.a12_ht.Gd (Φ v) 0 (φ.fin v) :=
    gd_of_eigenvalue_norm_bounds _ _ hN' fun μ a ha he' => by
      rw [hb' μ a ha he', Real.rpow_zero, neg_zero, Real.rpow_zero]
      exact ⟨le_rfl, le_rfl⟩
  have hgψ := hBgd ψ ψ' hψ hD v (Φ v) (hΦ v)
  have hfin := norm_eigenvalue_tensor_invariants_le (hT.1 v) hgφ hgψ hy hy0 hyl
  have e2 : (1 : ℝ) / 2 - (1 / 2 - θB) = 0 + θB := by ring
  rw [e2]
  exact hfin

end ArtinGaloisProofs.entLocA
