import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.EigenpartStatement
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem eq_zero_of_norm_inv_pow_smul_le_one {l : ℕ} [Fact l.Prime] {w : ℕ} (x : Fin w → ℚ_[l])
    (h : ∀ n : ℕ, ∀ i, ‖(((l : ℚ_[l]) ^ n)⁻¹ • x) i‖ ≤ 1) : x = 0 := by
  funext i
  by_contra hx
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hpos : 0 < ‖x i‖ := norm_pos_iff.mpr hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖x i‖)⁻¹ hl
  have h1 := h n i
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at h1
  have : (‖x i‖)⁻¹ * ‖x i‖ < (l : ℝ) ^ n * ‖x i‖ := mul_lt_mul_of_pos_right hn hpos
  rw [inv_mul_cancel₀ hpos.ne'] at this
  linarith
theorem eq_zero_of_zsmul_eq_zero_of_ratModule {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℤ} (hn : n ≠ 0) {x : V} (hx : n • x = 0) : x = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_zero] at hx
  exact hx.resolve_left (by exact_mod_cast hn)

theorem correspondence_commuting_matrix_of_equivariant (hTM : ArtinSchreierPicard.TM) (hC : ExistsEquivariantCorrespondence) : ExistsCorrespondenceCommutingMatrix := by
  intro hND hSR l _ Ω F X _ _ _ _ _ j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hG hA0
  obtain ⟨φ, J, g, g', ψ, N', Z, Z', hCr, hN', hRs, hRs', hFu, hψ0, hgn, hgs, hZZ', hZ'Z, hZV, hsurj, hecomm, hcomm, hφ⟩ :=
    hC hND hSR l Ω F X j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hG hA0
  obtain ⟨Φ, hΦ, -⟩ := (hTM l Ω X T').1 T.w (φ.comp T.b) (fun v hv => by simp [(T.ker v).2 hv])
  have hsubV : ∀ (M : Matrix (Fin T.w) (Fin T.w) ℚ_[l]), (∀ v ∈ Vp T a θ, M *ᵥ v ∈ Vp T a θ) →
      ∀ v ∈ Vp T a θ, (M - 1) *ᵥ v ∈ Vp T a θ := by
    intro M hM v hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; exact (Vp T a θ).sub_mem (hM v hv) hv
  have hZ1 := hsubV Z (fun v hv => (hZV v hv).1)
  have hZ'1 := hsubV Z' (fun v hv => (hZV v hv).2)
  have heV : ∀ v ∈ Vp T a θ, ((Z - 1) * (Z' - 1)) *ᵥ v ∈ Vp T a θ := by
    intro v hv; rw [← Matrix.mulVec_mulVec]; exact hZ1 _ (hZ'1 v hv)
  let eV : Vp T a θ →ₗ[ℚ_[l]] Vp T a θ :=
    (Matrix.toLin' ((Z - 1) * (Z' - 1))).restrict (p := Vp T a θ) (q := Vp T a θ) (fun v hv => by
      rw [Matrix.toLin'_apply]; exact heV v hv)
  have heVa : ∀ v : Vp T a θ, (eV v).1 = ((Z - 1) * (Z' - 1)) *ᵥ v.1 := fun v => by
    rw [← Matrix.toLin'_apply]; rfl
  have hcg : ∀ x : Option (Au l), (x = none ∨ ∃ σ, IsIsometryFixingField k σ ∧ x = some σ) → eV ∘ₗ g x = g x ∘ₗ eV := by
    intro x hx
    apply LinearMap.ext; intro v; apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, heVa]
    rcases hx with rfl | ⟨σ, hσ, rfl⟩
    · rw [(hRs v).1, (hRs (eV v)).1, heVa]; exact (hecomm v.1 v.2).1
    · rw [((hRs v).2 σ hσ), ((hRs (eV v)).2 σ hσ), heVa]; exact (hecomm v.1 v.2).2 σ hσ
  refine ⟨φ, Φ, Z' - 1, J, g, g', N' • (ψ ∘ₗ eV), hCr, fun v => by simpa using hΦ v, hRs, hRs', hFu, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hψ0
    apply LinearMap.ext; intro u
    obtain ⟨v1, hv1, e1⟩ := hsurj u.1 u.2
    obtain ⟨v2, hv2, e2⟩ := hsurj v1 hv1
    have hw : -(Z *ᵥ v2) ∈ Vp T a θ := (Vp T a θ).neg_mem (hZV v2 hv2).1
    have hEw : ((Z - 1) * (Z' - 1)) *ᵥ (-(Z *ᵥ v2)) = u.1 := by
      have : (Z - 1) * (Z' - 1) * Z = -((Z - 1) * (Z - 1)) := by
        rw [Matrix.mul_assoc, Matrix.sub_mul Z' 1 Z, hZ'Z, Matrix.one_mul, show (1 : Matrix (Fin T.w) (Fin T.w) ℚ_[l]) - Z = -(Z - 1) by abel, Matrix.mul_neg]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, this, Matrix.neg_mulVec, neg_neg, ← Matrix.mulVec_mulVec, e2, e1]
    have h1 := LinearMap.congr_fun h0 ⟨_, hw⟩
    have h2 : eV ⟨_, hw⟩ = u := Subtype.ext (by rw [heVa]; exact hEw)
    rw [LinearMap.smul_apply, LinearMap.comp_apply, h2, LinearMap.zero_apply] at h1
    rw [LinearMap.zero_apply]
    have : (((N' • ψ u : Vp T' a' (N * θ)) : Fin T'.w → ℚ_[l])) = 0 := by rw [h1]; rfl
    apply Subtype.ext
    have h3 : N' • ((ψ u : Vp T' a' (N * θ)) : Fin T'.w → ℚ_[l]) = 0 := by rw [← this]; rfl
    exact eq_zero_of_zsmul_eq_zero_of_ratModule hN' h3
  · rintro ⟨v, hv⟩
    have hv' : (Z' - 1) *ᵥ v ∈ Vp T a θ := hZ'1 v hv
    have exists_pow_mul_mem₂ : ∀ c : ℚ_[l], φ (T.b (c • ((Z' - 1) *ᵥ v))) = T'.b (c • (N' • (ψ (eV ⟨v, hv⟩))).1) := by
      intro c
      have hcv : c • ((Z' - 1) *ᵥ v) ∈ Vp T a θ := (Vp T a θ).smul_mem c hv'
      obtain ⟨h, hφc⟩ := hφ _ hcv
      have hc2 : (⟨(Z - 1) *ᵥ (c • ((Z' - 1) *ᵥ v)), h⟩ : Vp T a θ) = c • eV ⟨v, hv⟩ := by
        apply Subtype.ext
        show (Z - 1) *ᵥ (c • ((Z' - 1) *ᵥ v)) = c • (eV ⟨v, hv⟩).1
        rw [heVa, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      rw [hφc, hc2, ψ.map_smul]
      congr 1
      simp only [SetLike.val_smul, smul_comm N' c]
      rfl
    rw [LinearMap.smul_apply, LinearMap.comp_apply, ← Matrix.mulVec_mulVec]
    symm
    rw [← sub_eq_zero]
    apply eq_zero_of_norm_inv_pow_smul_le_one
    intro n i
    have e1 := exists_pow_mul_mem₂ (((l : ℚ_[l]) ^ n)⁻¹)
    have e2 := hΦ (((l : ℚ_[l]) ^ n)⁻¹ • ((Z' - 1) *ᵥ v))
    rw [AddMonoidHom.comp_apply, e1, Matrix.mulVec_smul] at e2
    have e3 : T'.b (((l : ℚ_[l]) ^ n)⁻¹ • (Φ *ᵥ ((Z' - 1) *ᵥ v) - (N' • ψ (eV ⟨v, hv⟩)).1)) = 0 := by
      rw [smul_sub, map_sub, e2, sub_self]
    exact (T'.ker _).1 e3 i
  · apply LinearMap.ext; intro v
    have h := LinearMap.congr_fun hgn (eV v)
    have hc := LinearMap.congr_fun (hcg none (Or.inl rfl)) v
    simp only [LinearMap.smul_apply, LinearMap.comp_apply] at h hc ⊢
    rw [hc, smul_comm, h, map_zsmul]
  · intro σ hσ
    apply LinearMap.ext; intro v
    have h := LinearMap.congr_fun (hgs σ hσ) (eV v)
    have hc := LinearMap.congr_fun (hcg (some σ) (Or.inr ⟨σ, hσ, rfl⟩)) v
    simp only [LinearMap.smul_apply, LinearMap.comp_apply] at h hc ⊢
    rw [hc, h, map_zsmul]
  · intro s hs
    obtain ⟨h1, h2⟩ := hcomm s hs
    refine ⟨?_, h2⟩
    rw [Matrix.map_sub _ (map_sub (algebraMap ℚ_[l] ℂ_[l])), Matrix.map_one (algebraMap ℚ_[l] ℂ_[l]) (map_zero _) (map_one _), Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, h1]
end PadicSections.G.LocalCurveModels
