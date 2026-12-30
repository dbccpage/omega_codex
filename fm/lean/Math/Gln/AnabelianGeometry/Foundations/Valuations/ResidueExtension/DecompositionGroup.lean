import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ResidueAutomorphism
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.DecompositionSurjective
import Gln.AnabelianGeometry.Foundations.Valuations.LayerStabilizer.TrivialDecomposition

noncomputable section

namespace PadicSections
namespace G

theorem grdOne2GenResCnt_card {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (W : ValuationSubring L)
    (hI : ∀ σ ∈ valuationDecompositionSubgroup (K := K) W, (∀ y ∈ W, W.valuation (σ y - y) < 1) → σ = 1) :
    letI := (grdResGalMap (K := K) W).toAlgebra
    Nat.card (IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K L))]
      IsLocalRing.ResidueField W) = Nat.card (valuationDecompositionSubgroup (K := K) W) := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  classical
  let f : valuationDecompositionSubgroup (K := K) W → (IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField
      (W.comap (algebraMap K L))] IsLocalRing.ResidueField W) :=
    fun σ => Classical.choose (GrdResC1_aut W σ.1 σ.2)
  have hf : ∀ (σ : valuationDecompositionSubgroup (K := K) W) (a : L) (ha : a ∈ W) (hs : σ.1 a ∈ W),
      IsLocalRing.residue W ⟨σ.1 a, hs⟩ = f σ (IsLocalRing.residue W ⟨a, ha⟩) :=
    fun σ => Classical.choose_spec (GrdResC1_aut W σ.1 σ.2)
  have hinj : Function.Injective f := by
    intro σ₁ σ₂ h
    have hD1 : ∀ y, σ₁.1 y ∈ W ↔ y ∈ W := σ₁.2
    have hD2 : ∀ y, σ₂.1 y ∈ W ↔ y ∈ W := σ₂.2
    have hρD : σ₂.1⁻¹ * σ₁.1 ∈ valuationDecompositionSubgroup (K := K) W := mul_mem (inv_mem σ₂.2) σ₁.2
    have hρ := hI _ hρD (fun y hy => by
      have e1 := hf σ₁ y hy ((hD1 y).2 hy)
      have e2 := hf σ₂ y hy ((hD2 y).2 hy)
      rw [h, ← e2, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff] at e1
      have e3 : W.valuation (σ₁.1 y - σ₂.1 y) < 1 := e1
      have e4 : σ₂.1 ((σ₂.1⁻¹ * σ₁.1) y - y) = σ₁.1 y - σ₂.1 y := by
        rw [map_sub, AlgEquiv.mul_apply]
        rw [show σ₂.1 (σ₂.1⁻¹ (σ₁.1 y)) = σ₁.1 y from AlgEquiv.apply_symm_apply σ₂.1 _]
      rw [← e4, grdOne2StabFTriv_lt] at e3
      rw [grdOne2StabFTriv_lt]
      rcases e3 with h0 | h0
      · left
        exact (map_eq_zero_iff _ σ₂.1.injective).1 h0
      · right
        intro hm
        apply h0
        rw [← map_inv₀]
        exact (hD2 _).2 hm)
    apply Subtype.ext
    have : σ₁.1 = σ₂.1 * (σ₂.1⁻¹ * σ₁.1) := by group
    rw [this, hρ, mul_one]
  have hsurj : Function.Surjective f := by
    intro τ
    obtain ⟨σ, hσD, hσ⟩ := (GrdResSurj_holds K L W).2 τ
    refine ⟨⟨σ, hσD⟩, ?_⟩
    ext r
    obtain ⟨⟨a, ha⟩, rfl⟩ := IsLocalRing.residue_surjective r
    rw [← hf ⟨σ, hσD⟩ a ha ((hσD a).2 ha), hσ a ha]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

theorem grdOne2GenResCnt_comm {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (W : ValuationSubring L) (hc : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) :
    letI := (grdResGalMap (K := K) W).toAlgebra
    ∀ τ₁ τ₂ : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K L))]
      IsLocalRing.ResidueField W, τ₁ * τ₂ = τ₂ * τ₁ := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  intro τ₁ τ₂
  obtain ⟨σ₁, hD1, h1⟩ := (GrdResSurj_holds K L W).2 τ₁
  obtain ⟨σ₂, hD2, h2⟩ := (GrdResSurj_holds K L W).2 τ₂
  ext r
  obtain ⟨⟨a, ha⟩, rfl⟩ := IsLocalRing.residue_surjective r
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← h2 a ha ((hD2 a).2 ha), ← h1 a ha ((hD1 a).2 ha),
    ← h1 _ ((hD2 a).2 ha) ((hD1 _).2 ((hD2 a).2 ha)), ← h2 _ ((hD1 a).2 ha) ((hD2 _).2 ((hD1 a).2 ha))]
  congr 2
  have := congrArg (fun ρ : L ≃ₐ[K] L => ρ a) (hc σ₁ σ₂)
  simpa [AlgEquiv.mul_apply] using this

theorem grdOne2GenResCnt_pow {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (W : ValuationSubring L) (l : ℕ) (hp : ∀ σ : L ≃ₐ[K] L, σ ^ l = 1) :
    letI := (grdResGalMap (K := K) W).toAlgebra
    ∀ τ : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K L))]
      IsLocalRing.ResidueField W, τ ^ l = 1 := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  intro τ
  obtain ⟨σ, hD, h⟩ := (GrdResSurj_holds K L W).2 τ
  have hDn : ∀ (m : ℕ) (y : L), (σ ^ m) y ∈ W ↔ y ∈ W := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih => intro y; rw [pow_succ, AlgEquiv.mul_apply, ih, hD]
  have key : ∀ (m : ℕ) (a : L) (ha : a ∈ W), (τ ^ m) (IsLocalRing.residue W ⟨a, ha⟩) =
      IsLocalRing.residue W ⟨(σ ^ m) a, (hDn m a).2 ha⟩ := by
    intro m
    induction m with
    | zero => intro a ha; rfl
    | succ m ih =>
      intro a ha
      rw [pow_succ, AlgEquiv.mul_apply, ← h a ha ((hD a).2 ha), ih]
      rfl
  ext r
  obtain ⟨⟨a, ha⟩, rfl⟩ := IsLocalRing.residue_surjective r
  have e : (σ ^ l) a = a := by rw [hp σ]; rfl
  rw [key l a ha, AlgEquiv.one_apply]
  exact congrArg _ (Subtype.ext e)

end G
end PadicSections
