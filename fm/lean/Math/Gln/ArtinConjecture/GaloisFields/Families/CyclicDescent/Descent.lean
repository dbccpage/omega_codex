import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.AxisPrimeInclusion
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l5
open ArtinGalois.ReciprocityTheoremAssembly

variable [ArtinGalois.Fam.CanP]

def Gam : Prop := FIn → SIn → K_ext → K_coord → FamilyBaseChangeExistsUnique → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B), Recip Δ →
  ∀ (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p) (hW : IsPadicFamilySystem Δ D₀ 𝓦), FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ)
  (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK), Pre 𝓦 i' n C τ → ∀ k,
  ∃ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)) (γ : (𝓦.Y i' k).T ≃+* (𝓦.Y i' k).T),
    Y.L = hW.L h ∧ Y.γ = toAbsoluteGalois B.p τ ∧ Y.Spl ∧ IsGam (𝓦.bc h k) (B.p ^ n) τ γ ∧
    Y.IsGam (hW.𝓕 i' k) (((hW.l₀ i' k).eT.symm.trans γ).trans (hW.l₀ i' k).eT)

def FamilyDescent : Prop := FIn → SIn → K_ext → K_coord → FamilyBaseChangeExistsUnique → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B), Recip Δ →
  ∀ (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p) (hW : IsPadicFamilySystem Δ D₀ 𝓦), FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ)
  (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK), Pre 𝓦 i' n C τ → ∀ k₀, ∃ k₁,
  (𝓦.cf k₀).O ≤ (𝓦.cf k₁).O ∧ ∀ k, (𝓦.cf k₁).O ≤ (𝓦.cf k).O →
    Nat.card (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) = B.p ^ n →
    ∀ (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)) (γ : (𝓦.Y i' k).T ≃+* (𝓦.Y i' k).T),
    Y.L = hW.L h → Y.γ = toAbsoluteGalois B.p τ → Y.Spl → IsGam (𝓦.bc h k) (B.p ^ n) τ γ →
    Y.IsGam (hW.𝓕 i' k) (((hW.l₀ i' k).eT.symm.trans γ).trans (hW.l₀ i' k).eT) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] (σ : WeightAlgebra (𝓦.cf k) (𝓦.m i) →+* L) (y : (𝓦.Y i' k).T →+* L),
        Function.Injective σ → (∀ s, y (algebraMap _ _ s) = σ (𝓦.sm h k s)) → (∀ a, y (γ a) = y a) →
        RingHom.ker y ≤ (𝓦.ax i k).P.comap (𝓦.bc h k).b → ∃ j β ι, 𝓦.Descends h k C σ y j β ι

theorem desc (hG : Gam) (hD : FamilyDescent) : Desc := by
  unfold Desc AllR
  intro hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl i' i h n C τ hP k₀
  obtain ⟨k₁, h01, hk⟩ := hD hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl h n C τ hP k₀
  refine ⟨k₁, h01, fun k h1k hcard => ?_⟩
  obtain ⟨Y, γ, hYL, hYγ, hYs, hγ, hγF⟩ := hG hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl h n C τ hP k
  exact ⟨γ, hγ, hk k h1k hcard Y γ hYL hYγ hYs hγ hγF⟩

def ForallFamilyDescent : Prop := ∀ [ArtinGalois.Fam.CanP], FamilyDescent

end ArtinGaloisProofs.rk_l5
