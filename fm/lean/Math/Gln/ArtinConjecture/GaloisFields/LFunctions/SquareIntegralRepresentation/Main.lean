import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.OneFamilyIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

theorem adm_mono {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (Y : Set (Option B.Form)) (n₀ r r' : ℕ) (hr : r' ≤ r)
    (vdm : Bool) (ψ : Fin (hh B n₀) → Option B.Form) (η : Fin (hh B n₀) → ℝ → ℂ) (j : ℤ)
    (h : Adm W i Y n₀ r vdm ψ η j) : Adm W i Y n₀ r' vdm ψ η j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun a => ⟨(h4 a).1, (h4 a).2.1, ?_, (h4 a).2.2.2.1, fun k hk => (h4 a).2.2.2.2 k (hk.trans hr)⟩⟩
  exact (h4 a).2.2.1.of_le (by exact_mod_cast hr)

end ArtinGaloisProofs.A6Flat

open ArtinGaloisProofs.A6Flat in
theorem ArtinGalois.MonomialIntegralShift.flatAsm3_holds : ArtinGalois.MonomialIntegralShift.FlatAsm3 := by
  intro hFM hQ0 hKm hLo hKz hyp309 hE71 hMI hPI
  obtain ⟨⟨hMono, hMexp, hPoly, -, hMeanStatement, -, hPoint⟩, -⟩ := hyp309
  intro B c Y p hA hY hcl
  obtain ⟨g₁, G₁⟩ := hFM B c Y p hA hY hcl
  obtain ⟨g₂, G₂⟩ := hQ0 B c Y p hA hY hcl
  obtain ⟨g₃, G₃⟩ := hKm B c Y p hA hY hcl
  obtain ⟨g₄, G₄⟩ := hLo B c Y p hA hY hcl
  obtain ⟨g₅, G₅⟩ := hKz B c Y p hA hY hcl
  refine ⟨max (max (max g₁ g₂) (max g₃ g₄)) (max g₅ 0), fun e₂ he₂ => ?_⟩
  have le₁ : g₁ ≤ e₂ := le_trans (by simp) he₂
  have le₂ : g₂ ≤ e₂ := le_trans (by simp) he₂
  have le₃ : g₃ ≤ e₂ := le_trans (by simp) he₂
  have le₄ : g₄ ≤ e₂ := le_trans (by simp) he₂
  have le₅ : g₅ ≤ e₂ := le_trans (by simp) he₂
  have le₀ : 0 ≤ e₂ := le_trans (by simp) he₂
  obtain ⟨h₁, H₁⟩ := G₁ e₂ le₁
  obtain ⟨h₂, H₂⟩ := G₂ e₂ le₂
  obtain ⟨h₃, H₃⟩ := G₃ e₂ le₃
  obtain ⟨h₄, H₄⟩ := G₄ e₂ le₄
  obtain ⟨h₅, H₅⟩ := G₅ e₂ le₅
  refine ⟨max (max (max h₁ h₂) (max h₃ h₄)) h₅, fun e₃ he₃ => ?_⟩
  obtain ⟨k₁, K₁⟩ := H₁ e₃ (le_trans (by simp) he₃)
  obtain ⟨k₂, K₂⟩ := H₂ e₃ (le_trans (by simp) he₃)
  obtain ⟨k₃, K₃⟩ := H₃ e₃ (le_trans (by simp) he₃)
  obtain ⟨k₄, K₄⟩ := H₄ e₃ (le_trans (by simp) he₃)
  obtain ⟨k₅, K₅⟩ := H₅ e₃ (le_trans (by simp) he₃)
  refine ⟨max (max (max k₁ k₂) (max k₃ k₄)) k₅, fun e₄ he₄ => ?_⟩
  obtain ⟨r₁, N₁, R₁⟩ := K₁ e₄ (le_trans (by simp) he₄)
  obtain ⟨r₂, N₂, R₂⟩ := K₂ e₄ (le_trans (by simp) he₄)
  obtain ⟨r₃, N₃, R₃⟩ := K₃ e₄ (le_trans (by simp) he₄)
  obtain ⟨r₄, N₄, R₄⟩ := K₄ e₄ (le_trans (by simp) he₄)
  obtain ⟨r₅, N₅, R₅⟩ := K₅ e₄ (le_trans (by simp) he₄)
  refine ⟨max (max (max r₁ r₂) (max r₃ r₄)) r₅, max (max (max N₁ N₂) (max N₃ N₄)) N₅, fun W hN hW => ?_⟩
  obtain ⟨C', hC'⟩ := hE71 c e₂ le₀
  obtain ⟨Kβ, T₀, hKβ, hT₀⟩ := hC' B W hW 0
  obtain ⟨Kx1, T₁, hKx1, L₁⟩ := R₁ W (le_trans (by simp) hN) hW
  obtain ⟨Kx2, T₂, hKx2, L₂⟩ := R₂ W (le_trans (by simp) hN) hW
  obtain ⟨Kx3, T₃, hKx3, L₃⟩ := R₃ W (le_trans (by simp) hN) hW
  obtain ⟨Kx4, T₄, hKx4, L₄⟩ := R₄ W (le_trans (by simp) hN) hW
  obtain ⟨Kx5, T₅, hKx5, L₅⟩ := R₅ W (le_trans (by simp) hN) hW
  refine ⟨1, max (max (max T₀ T₁) (max T₂ T₃)) (max T₄ T₅), one_pos, fun i hTi => ?_⟩
  intro vdm ψ η j hAdm u u' y' l M f Θ₀ hu hu' hy hyc hl hf hΘ hΘs
  have hr : ∀ r', r' ≤ max (max (max r₁ r₂) (max r₃ r₄)) r₅ → ArtinGalois.HankelTransformContinuation.Adm W i Y p.natDegree r' vdm ψ η j :=
    fun r' hr' => adm_mono W i Y p.natDegree _ r' hr' vdm ψ η j hAdm
  have a₁ := L₁ i (le_trans (by simp) hTi) vdm ψ η j (hr r₁ (by simp))
  have a₂ := L₂ i (le_trans (by simp) hTi) vdm ψ η j (hr r₂ (by simp))
  have a₃ := L₃ i (le_trans (by simp) hTi) vdm ψ η j (hr r₃ (by simp))
  have a₄ := L₄ i (le_trans (by simp) hTi) vdm ψ η j (hr r₄ (by simp))
  have a₅ := L₅ i (le_trans (by simp) hTi) vdm ψ η j (hr r₅ (by simp))
  have hβ := (hT₀ i (le_trans (by simp) hTi)).1
  exact core hMono hMexp hPoly hMeanStatement hPoint hMI hPI c W hW i Y hY e₂ e₃ e₄ _ hβ vdm ψ η j
    (fun a => (hAdm.2.2.2 a).1) a₁
    (fun y' u hu hy hyc => a₂ (ArtinGalois.A9.ηlo W i) y' u (ηlo_smooth W i) (ηlo_support W i) hu hy hyc)
    a₃ a₄ a₅ u u' y' l M f Θ₀ hu hu' hy hyc hl hf hΘ hΘs
