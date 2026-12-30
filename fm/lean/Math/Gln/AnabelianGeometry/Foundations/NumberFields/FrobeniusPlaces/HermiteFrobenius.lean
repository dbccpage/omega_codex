import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobeniusStatement
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.PadicPlace
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.OpenSubgroups
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteRamification
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.FromHermiteFrobenius

noncomputable section

namespace PadicSections
namespace G

open PrimeNormPlaces OpenSubgroupCore

theorem hermite_frobenius_open_subgroup : HermiteFrobeniusOpenSubgroup := by
  intro K _ _ S hS W hWo
  classical
  have hNo : IsOpen (W.normalCore : Set (HE.GK K)) := isOpen_normalCore_of_isOpen₇ W hWo
  obtain ⟨T, hTf, hT⟩ := finiteRamification_holds₂ K W.normalCore hNo (Subgroup.normalCore_normal W)
  have hSbf : (S ∪ T).Finite := hS.union hTf
  have hPf : ((fun v : ValuationSubring K => ringChar (IsLocalRing.ResidueField v)) ''
    (S ∪ T)).Finite := hSbf.image _
  set PS := hPf.toFinset with hPS
  have hoff : ∀ (q : ℕ) [Fact q.Prime] (j : HE.Cl K →+* PadicAlgCl q), q ∉ PS →
      HE.below (V.AlgClosureEmbeddingValuationRing j) ∉ S ∪ T := by
    intro q _ j hq hb
    apply hq
    rw [hPS, Set.Finite.mem_toFinset]
    exact ⟨_, hb, ringChar_residueField_below_embeddingValuationRing j⟩
  have hinN : ∀ σ ∈ B.InertiaElementsOver₂ K {p | p ∉ PS}, σ ∈ W.normalCore := by
    intro σ hσ
    obtain ⟨q, hq, j, hqS, hpw⟩ := hσ
    exact hT _ (algClosureEmbeddingValuationRing_ne_top j) (fun h => hoff q j hqS (Or.inr h)) σ (inertAt_algClosureEmbeddingValuationRing j σ hpw)
  have hNW : W.normalCore ≤ W := W.normalCore_le
  refine ⟨{σ : W | (σ : HE.GK K) ∈ B.InertiaElementsOver₂ K {p | p ∉ PS}}, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨q, hq, j, hqS, hpw⟩ := hσ
    exact ⟨V.AlgClosureEmbeddingValuationRing j, algClosureEmbeddingValuationRing_ne_top j, fun h => hoff q j hqS (Or.inl h),
      inertAt_algClosureEmbeddingValuationRing j _ hpw⟩
  · intro Bd
    obtain ⟨W0, hW0n, hW0o, hIW0, hmin⟩ := B.hermiteOpenSubgroupFiniteness_holds K PS (max Bd 1 * W.index)
    refine ⟨W0.subgroupOf W, hW0n.subgroupOf W, ?_, ?_, ?_⟩
    · rw [Subgroup.coe_subgroupOf]
      exact continuous_subtype_val.isOpen_preimage _ hW0o
    · intro σ hσ
      rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
      exact hIW0 hσ
    · intro W' hW'o hidx hIW' x hx
      rw [Subgroup.mem_subgroupOf] at hx
      have hle := hmin (W'.map W.subtype) (isOpen_map_subtype_of_isOpen W hWo W' hW'o)
        (by
          rw [Subgroup.index_map_subtype]
          exact Nat.mul_le_mul_right _ (hidx.trans (le_max_left _ _)))
        (fun σ hσ => ⟨⟨σ, hNW (hinN σ hσ)⟩, hIW' hσ, rfl⟩)
      obtain ⟨y, hy, hyx⟩ := hle hx
      have : y = x := Subtype.ext hyx
      subst this
      exact hy
  · intro W' U hUn hUo hUW' g hg
    have hU1o : IsOpen ((U.map W.subtype).normalCore : Set (HE.GK K)) :=
      isOpen_normalCore_of_isOpen₇ _ (isOpen_map_subtype_of_isOpen W hWo U hUo)
    obtain ⟨p, hp, j, σ, hσ, hNp, hpw, τ, hτ, n, hU⟩ := B.frobeniusElementsDensity_holds K (W'.map W.subtype)
      (U.map W.subtype).normalCore (Subgroup.normalCore_normal _) hU1o
      ((Subgroup.normalCore_le _).trans (Subgroup.map_mono hUW')) (g : HE.GK K)
      ⟨g, hg, rfl⟩ (PS.sup id)
    obtain ⟨σ', hσ', rfl⟩ := hσ
    obtain ⟨τ', hτ', rfl⟩ := hτ
    refine ⟨σ', hσ', ⟨p, V.AlgClosureEmbeddingValuationRing j, hp.out, algClosureEmbeddingValuationRing_ne_top j,
      fun h => hoff p j ?_ (Or.inl h), frobenius_algClosureEmbeddingValuationRing j _ hpw⟩, τ', hτ', n, ?_⟩
    · intro h
      have := Finset.le_sup (f := id) h
      simp only [id] at this
      omega
    · obtain ⟨y, hy, hye⟩ := (Subgroup.normalCore_le _) hU
      have : y = g⁻¹ * (τ' * σ' ^ n * τ'⁻¹) := by
        apply Subtype.ext
        have e : (y : HE.GK K) = W.subtype y := rfl
        rw [e, hye]
        simp
      rw [← this]
      exact hy

end G
end PadicSections
