import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.SimplicialApproximation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeDegree
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.RelativeCycleDegree ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem sum_sub_fs {α : Type} (P Q : α →₀ ℤ) (g : α → ℂ) :
    ∑ x ∈ (P - Q).support, ((P - Q) x : ℂ) * g x =
      ∑ x ∈ P.support, (P x : ℂ) * g x - ∑ x ∈ Q.support, (Q x : ℂ) * g x := by
  have h := Finsupp.sum_sub_index (f := P) (g := Q) (h := fun x (n : ℤ) => (n : ℂ) * g x)
    (fun a b₁ b₂ => by push_cast; ring)
  simpa [Finsupp.sum] using h

theorem sum_add_fs {α : Type} (P Q : α →₀ ℤ) (g : α → ℂ) :
    ∑ x ∈ (P + Q).support, ((P + Q) x : ℂ) * g x =
      ∑ x ∈ P.support, (P x : ℂ) * g x + ∑ x ∈ Q.support, (Q x : ℂ) * g x := by
  have h := Finsupp.sum_add_index' (f := P) (g := Q) (h := fun x (n : ℤ) => (n : ℂ) * g x)
    (fun a => by simp) (fun a b₁ b₂ => by push_cast; ring)
  simpa [Finsupp.sum] using h

theorem relDeg_of (h1 : TriAll) (h2 : Approx) (h3 : RelativeCycleConnectedness) (h4 : FundRep) : ArtinGalois.ConeIntegralRelativeDegree.RelDeg := by
  unfold ArtinGalois.ConeIntegralRelativeDegree.RelDeg
  intro K _ _ N X o c F D hS hc hc' hF hFs hD hDc
  obtain ⟨T, R, hT⟩ := h1 K N X o c hS hc hc'
  obtain ⟨a, P₁, R₁, haR, hac, hP₁, hR₁, hs₁⟩ := h2 K N X o c T R D hS hc hc' hT hD hDc
  obtain ⟨k, P₃, R₃, hk, hP₃, hR₃, hs₃⟩ := h3 K N X o c T R a hS hc hc' hT haR hac
  obtain ⟨P₂, R₂, hP₂, hR₂, hs₂⟩ := h4 K N X o c T R F k hS hc hc' hT hF hFs hk
  refine ⟨k, P₁ + P₃ - P₂, R₁ + R₃ - R₂, hk, ?_, ?_, ?_⟩
  · intro τ hτ
    rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      · exact hP₁ τ h
      · exact hP₃ τ h
    · exact hP₂ τ h
  · intro σ hσ
    rcases Finset.mem_union.1 (Finsupp.support_sub hσ) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      · exact hR₁ σ h
      · exact hR₃ σ h
    · exact hR₂ σ h
  · intro f hf
    have e1 := hs₁ f hf
    have e2 := hs₂ f hf
    have e3 := hs₃ f hf
    unfold chainPairing boundaryPairing at *
    rw [sum_sub_fs, sum_add_fs, sum_sub_fs, sum_add_fs]
    linear_combination e1 + e3 - e2

end ArtinGaloisProofs.RelativeDegree
