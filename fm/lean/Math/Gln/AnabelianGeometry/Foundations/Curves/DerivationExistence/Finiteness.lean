import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.NonPowerElement
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.UniformizerValuation
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.DiscretePlaces
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.PBasis
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.LocalParameter

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem derivationUnitAlmostAllPlaces_holds : DerivationUnitAlmostAllPlaces := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hM t₀ dr ht₀ hdr1
  haveI := UniformizerNotPthPower.charP hU C
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := hU.2.2.1
  haveI : CharP Ω p := by
    haveI := hU.1
    exact charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hdd : PadicSections.O.dd (k := Ω) t₀ ≠ 0 := by
    intro h0
    have h1 := Derivation.liftKaehlerDifferential_comp_D dr t₀
    simp only [PadicSections.O.dd] at h0
    rw [h0, map_zero, hdr1] at h1
    exact zero_ne_one h1
  have hS := OOpPar_charP p Ω C.F hp hM.1 t₀ hdd
  refine hS.subset fun V hV => ?_
  rintro ⟨c, hc⟩
  obtain ⟨τ, hτ, hne1⟩ := hV
  apply hne1
  have hd1 : dr (t₀ - algebraMap Ω C.F c) = 1 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero, hdr1]
  have hPbU : ∀ σ : C.F, B.IsUnif V σ →
      ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * σ ^ (i : ℕ) := fun σ hσ =>
    pBasisOfNotPthPower_holds p K k Ω hp hU C hM σ (UniformizerNotPthPower.unif_not_pow hp V σ hσ)
  have hne : ∀ σ : C.F, B.IsUnif V σ → dr σ ≠ 0 := fun σ hσ =>
    DerivationTermValuation.derivation_ne_zero_of_pBasis dr (hPbU σ hσ) hdr1
  have hmem : ∀ σ : C.F, B.IsUnif V σ → σ ∈ V.1 := fun σ hσ =>
    (V.1.valuation_le_one_iff σ).1 hσ.1.le
  have hval : V.1.valuation (dr τ) = V.1.valuation (dr (t₀ - algebraMap Ω C.F c)) :=
    DerivationRegularUniformizer.val_eq_of V (hne τ hτ) (hne _ hc)
      (DerivationRegularUniformizer.reg hp V hc (placesDiscrete_holds p K k Ω hp hU C hM V _ hc) (hPbU _ hc) dr (hne _ hc) τ
        (hmem τ hτ))
      (DerivationRegularUniformizer.reg hp V hτ (placesDiscrete_holds p K k Ω hp hU C hM V τ hτ) (hPbU τ hτ) dr (hne τ hτ) _
        (hmem _ hc))
  rw [hval, hd1, map_one]

end PadicSections.G
