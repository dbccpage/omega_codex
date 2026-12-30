import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Derivation
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.NonPowerElement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.UniformizerValuation

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem derivationExistence_glue (hDsc : PlacesDiscrete) (hPb : PBasisOfNotPthPower) (hFn : DerivationUnitAlmostAllPlaces) (hGn : PlaceDivisorTowerClause) :
    DerivationStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hM
  haveI := UniformizerNotPthPower.charP hU C
  haveI : Fact p.Prime := ⟨hp⟩
  have hG1 := (hGn p K k Ω hp hU C hM).1
  obtain ⟨t₀, ht₀, hnp⟩ := UniformizerNotPthPower.exists_t0 hp hU C hG1
  have hPb0 := hPb p K k Ω hp hU C hM t₀ hnp
  obtain ⟨dr, hdr1⟩ : ∃ dr : Derivation Ω C.F C.F, dr t₀ = 1 :=
    ⟨_, PBasisDerivationConstruction.der_tau hPb0 (UniformizerNotPthPower.const_pow hp hU C)⟩
  have hex : ∀ V : C.CurvePlace₂, ∃ τ : C.F, B.IsUnif V τ := fun V => by
    obtain ⟨t, -, -, hu⟩ := hG1 V
    exact ⟨_, hu⟩
  have hPbU : ∀ (V : C.CurvePlace₂) (τ : C.F), B.IsUnif V τ →
      ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ) := fun V τ hτ =>
    hPb p K k Ω hp hU C hM τ (UniformizerNotPthPower.unif_not_pow hp V τ hτ)
  have hne : ∀ (V : C.CurvePlace₂) (τ : C.F), B.IsUnif V τ → dr τ ≠ 0 := fun V τ hτ =>
    DerivationTermValuation.derivation_ne_zero_of_pBasis dr (hPbU V τ hτ) hdr1
  have hmem : ∀ (V : C.CurvePlace₂) (τ : C.F), B.IsUnif V τ → τ ∈ V.1 := fun V τ hτ =>
    (V.1.valuation_le_one_iff τ).1 hτ.1.le
  have hval : ∀ (V : C.CurvePlace₂) (τ σ : C.F), B.IsUnif V τ → B.IsUnif V σ →
      V.1.valuation (dr τ) = V.1.valuation (dr σ) := by
    intro V τ σ hτ hσ
    exact DerivationRegularUniformizer.val_eq_of V (hne V τ hτ) (hne V σ hσ)
      (DerivationRegularUniformizer.reg hp V hσ (hDsc p K k Ω hp hU C hM V σ hσ) (hPbU V σ hσ) dr (hne V σ hσ) τ
        (hmem V τ hτ))
      (DerivationRegularUniformizer.reg hp V hτ (hDsc p K k Ω hp hU C hM V τ hτ) (hPbU V τ hτ) dr (hne V τ hτ) σ
        (hmem V σ hσ))
  let u : C.CurvePlace₂ → C.F := fun V => Classical.choose (hex V)
  have hu : ∀ V, B.IsUnif V (u V) := fun V => Classical.choose_spec (hex V)
  have hn : ∀ V : C.CurvePlace₂, ∃ n : ℤ, V.1.valuation (dr (u V)) = V.1.valuation (u V) ^ n := fun V =>
    hDsc p K k Ω hp hU C hM V (u V) (hu V) _ (hne V _ (hu V))
  let g : C.CurvePlace₂ → ℤ := fun V => -Classical.choose (hn V)
  have hg : ∀ V, V.1.valuation (dr (u V)) = V.1.valuation (u V) ^ (-g V) := fun V => by
    simp only [g, neg_neg]
    exact Classical.choose_spec (hn V)
  have hfin : (Function.support g).Finite := by
    refine (hFn p K k Ω hp hU C hM t₀ dr ht₀ hdr1).subset fun V hV => ?_
    refine ⟨u V, hu V, fun h1 => hV ?_⟩
    have h2 := hg V
    rw [h1, ← zpow_zero (V.1.valuation (u V))] at h2
    have := PBasisCoeffIntegral.uniformizer_valuation_zpow_inj V (hu V) h2
    omega
  refine ⟨⟨t₀, dr, Finsupp.ofSupportFinite g hfin, ht₀, hdr1, fun V τ hτ => ?_⟩⟩
  rw [Finsupp.ofSupportFinite_coe, hval V τ (u V) hτ (hu V), hg V,
    DerivationRegularUniformizer.unif_val_eq V hτ (hu V)]

end PadicSections.G
