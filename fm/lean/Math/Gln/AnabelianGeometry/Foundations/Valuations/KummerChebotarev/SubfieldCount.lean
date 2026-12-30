import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.CountReduction

noncomputable section

namespace PadicSections
namespace G

def KummerExtensionModel : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (L₁ : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))),
    HE.kz p ≤ L₁ → 0 < (HE.kz p).relfinrank L₁ → (∀ x ∈ L₁, IsSeparable (RatFunc (ZMod p)) x) →
    ∀ h : L₁, h ≠ 0 → (h : HE.Cl (RatFunc (ZMod p))) ∉ HE.kSet (K := RatFunc (ZMod p)) p →
    ∀ c₀ ∈ HE.kSet (K := RatFunc (ZMod p)) p, c₀ ≠ 0 →
    ∃ (E : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) (ka : Subfield E)
      (K₁ : IntermediateField E (HE.Cl (RatFunc (ZMod p)))) (b : ℕ),
      E ≤ HE.kz (F := ZMod p) p ∧ Finite ka ∧ B.IsFunField ka E ∧ FiniteDimensional E K₁ ∧
      IsGalois E K₁ ∧ (∃ ω : E, IsPrimitiveRoot ω (l ^ b)) ∧
      ∃ hc : c₀ ∈ E, ∃ g₀ : K₁, (g₀ : HE.Cl (RatFunc (ZMod p))) = h ∧
        ∃ σ : K₁ ≃ₐ[E] K₁, ∀ τ : K₁ ≃ₐ[E] K₁, σ (τ g₀) = τ g₀ ∧
          ∃ y : K₁, y ^ (l ^ b) * algebraMap E K₁ ⟨c₀, hc⟩ = τ g₀ ∧ σ y ≠ y

def GaloisTransitiveOnValuationRings : Prop :=
  ∀ (E K : Type) [Field E] [Field K] [Algebra E K], FiniteDimensional E K → IsGalois E K →
    ∀ w w' : ValuationSubring K, w.comap (algebraMap E K) = w'.comap (algebraMap E K) →
      ∃ τ : K ≃ₐ[E] K, ∀ a : K, a ∈ w' ↔ τ a ∈ w

def FrobeniusPlaceKummerResidue : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (K : Type) [Field K] (ι : K →+* HE.Cl (RatFunc (ZMod p)))
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) (σ : K ≃+* K) (q b : ℕ),
    (∀ a ∈ W.comap ι, (W.comap ι).valuation (σ a - a ^ q) < 1) →
    ∀ ω : K, IsPrimitiveRoot ω (l ^ b) → σ ω = ω →
    ∀ g y c : K, σ g = g → σ c = c → y ^ (l ^ b) * c = g → σ y ≠ y →
    ι c ∈ HE.kSet (K := RatFunc (ZMod p)) p → ι c ≠ 0 →
    ¬ (W.valuation (ι g) = 1 ∧ ∃ c' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      W.valuation (ι g - c') < 1 ∧ HE.COneLPart l c' (ι c))

theorem kummer_chebotarev_over_subfield_of_model (hM : KummerExtensionModel) (hT : GaloisTransitiveOnValuationRings)
    (hL : FrobeniusPlaceKummerResidue) : KummerChebotarevOverSubfield := by
  intro hC p l _ hl hpl L₁ h1 h2 h3 h hh0 hhk c₀ hc₀ hc₀0
  obtain ⟨E, ka, K₁, b, hEk, hka, hfun, hfd, hgal, ⟨ω, hω⟩, hcE, g₀, hg₀, σ, hσ⟩ :=
    hM p l hl hpl L₁ h1 h2 h3 h hh0 hhk c₀ hc₀ hc₀0
  refine ⟨E, hEk, ?_⟩
  have hCh := hC ka E K₁ hfun hfd hgal σ
  refine hCh.mono ?_
  rintro v ⟨hv, w, hwv, -, hwF⟩
  refine ⟨hv, ?_⟩
  intro W hW
  have hw' : w.comap (algebraMap E K₁) =
      (W.comap K₁.val.toRingHom).comap (algebraMap E K₁) := by
    rw [hwv, ValuationSubring.comap_comap]
    exact hW.symm
  obtain ⟨τ, hτ⟩ := hT E K₁ hfd hgal w _ hw'
  let ι : K₁ →+* HE.Cl (RatFunc (ZMod p)) :=
    K₁.val.toRingHom.comp τ.symm.toRingEquiv.toRingHom
  have hι : W.comap ι = w := by
    ext a
    rw [ValuationSubring.mem_comap]
    have := hτ (τ.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    rw [← this]
    rfl
  obtain ⟨hfix, y, hy, hσy⟩ := hσ τ
  have hιg : ι (τ g₀) = (h : HE.Cl (RatFunc (ZMod p))) := by
    simp [ι, hg₀]
  have hιc : ι (algebraMap E K₁ ⟨c₀, hcE⟩) = c₀ := by
    simp [ι]
  have hloc := hL p l hl hpl K₁ ι W σ.toRingEquiv (Nat.card (IsLocalRing.ResidueField v)) b
    (by rw [hι]; exact hwF) (algebraMap E K₁ ω) (hω.map_of_injective (algebraMap E K₁).injective)
    (σ.commutes ω) (τ g₀) y (algebraMap E K₁ ⟨c₀, hcE⟩) hfix (σ.commutes _) hy hσy
    (by rw [hιc]; exact hc₀) (by rw [hιc]; exact hc₀0)
  rw [hιg, hιc] at hloc
  exact hloc

end G
end PadicSections
