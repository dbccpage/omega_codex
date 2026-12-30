import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EndomorphismIdempotent.AdjointInvariance

noncomputable section

open Classical

namespace PadicSections.G.RangeEndomorphism

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians Matrix

theorem i2 (hZKa : ZarhinThetaJacobians.ZKa) (hBc : JacobianBaseChange₂) (hAlgebraicBaseChangeProperty : AlgebraicBaseChangeProperty) : PadicSections.G.Statements₃.I2 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hfg l _ ζ n _ ι₀ Ψ hl hζ hTl F₁ hF₁ hFG W hW
  have hk : IsAlgClosure K k := hU.2.1
  have : IsAlgClosed Ω := hU.2.2.1
  have : IsAlgClosed k := hk.isAlgClosed
  haveI : Algebra.IsAlgebraic K k := hk.isAlgebraic
  have hconstAlgebraic : ∀ x ∈ k0 K k Ω, IsAlgebraic K x := by
    rintro _ ⟨y, rfl⟩
    exact (Algebra.IsAlgebraic.isAlgebraic y).algHom (IsScalarTower.toAlgHom K k Ω)
  haveI hF₁fin : FiniteDimensional K F₁ := by
    obtain ⟨t, ht⟩ := hFG
    rw [← ht]
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    have hx1 : x ∈ F₁ := ht ▸ IntermediateField.subset_adjoin K _ hx
    exact (hconstAlgebraic x (hF₁ hx1)).isIntegral
  haveI : Algebra.IsAlgebraic K F₁ := Algebra.IsAlgebraic.of_finite K F₁
  have htr : Algebra.trdeg K F₁ < Cardinal.aleph0 := by
    rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos
  obtain ⟨hOKb, hUb⟩ := hBc p K k Ω hp hU h T hT F₁ htr
  have hfg1 : ∃ s : Finset F₁, Subfield.closure (s : Set F₁) = ⊤ := PadicSections.G.Mv.FinitelyGeneratedDefinitionField.fg hfg F₁
  let φ : k ≃ₐ[K] k0 K k Ω := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)
  have hφ : ∀ y : k, ((φ y : k0 K k Ω) : Ω) = algebraMap k Ω y := fun y => rfl
  let ι1 : F₁ →+* k := φ.symm.toRingHom.comp (IntermediateField.inclusion hF₁).toRingHom
  letI : Algebra F₁ k := ι1.toAlgebra
  haveI : IsScalarTower F₁ k Ω := .of_algebraMap_eq fun x => by
    show (x : Ω) = algebraMap k Ω (φ.symm (IntermediateField.inclusion hF₁ x))
    rw [← hφ, φ.apply_symm_apply]
    rfl
  haveI : IsScalarTower K F₁ k := .of_algebraMap_eq fun c => by
    show algebraMap K k c = φ.symm (IntermediateField.inclusion hF₁ (algebraMap K F₁ c))
    rw [AlgHom.commutes]
    exact (φ.symm.commutes c).symm
  haveI : Algebra.IsAlgebraic F₁ k := Algebra.IsAlgebraic.tower_top (K := K) (L := F₁) (A := k)
  have hUF : IsUniversalDomain p F₁ k Ω := by
    haveI := hU.1
    exact ⟨charP_of_injective_algebraMap (algebraMap K F₁).injective p,
      ⟨inferInstance, inferInstance⟩, hU.2.2.1, hU.2.2.2⟩
  have hk0 : k0 F₁ (algebraicClosure F₁ Ω) Ω = k0 F₁ k Ω := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have h1 : IsAlgebraic F₁ (y : Ω) := mem_algebraicClosure_iff.mp y.2
      have h2 : IsAlgebraic k (y : Ω) := h1.tower_top k
      haveI : Algebra.IsAlgebraic k (IntermediateField.adjoin k {(y : Ω)}) :=
        IntermediateField.isAlgebraic_adjoin_simple h2.isIntegral
      obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
        (K := IntermediateField.adjoin k {(y : Ω)})).2 ⟨y, IntermediateField.mem_adjoin_simple_self k _⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨_, mem_algebraicClosure_iff.mpr
        ((Algebra.IsAlgebraic.isAlgebraic y).algHom (IsScalarTower.toAlgHom F₁ k Ω))⟩, rfl⟩
  have hOK : (Bcd T F₁).IsThetaVariety p k h := PadicSections.G.AdjointInvariance.ok_of_k0_eq hk0 hOKb
  have hGl : ∀ g : Matrix n n ℚ_[l], IsAutomorphismMatrix (T := Bcd T F₁) ι₀ g → W.map g.mulVecLin ≤ W := by
    rintro g ⟨σ, hσ⟩
    have hfix : Fix F₁ (rsK F₁ σ) := fun a ha => σ.commutes (⟨a, ha⟩ : F₁)
    exact hW (rsK F₁ σ) g hfix hσ
  obtain ⟨𝒜, h𝒜, hsup⟩ := hZKa p F₁ k Ω hp hUF h (Bcd T F₁) hOK hfg1 l ζ n ι₀ Ψ hl hζ hTl W hGl
  refine ⟨𝒜, fun a ha => ?_, hsup⟩
  have hEs : MatricesOfMapsWithAdjoint k (T := Bcd T F₁) (T' := Bcd T F₁) ι₀ ι₀ ⊆ MatricesOfMapsWithAdjoint k (T := T) (T' := T) ι₀ ι₀ := by
    rintro b ⟨u, ⟨u', hAd⟩, hMx⟩
    refine ⟨u, ⟨u', ?_⟩, hMx⟩
    have e1 := ((hAlgebraicBaseChangeProperty p F₁ k Ω hp hUF h (Bcd T F₁) hOK h (Bcd T F₁) hOK).2 u u').mpr hAd
    have hfl : (fun X : T.M => IntermediateField.adjoin k
        ((IntermediateField.adjoin F₁ (T.fl X : Set Ω) : IntermediateField F₁ Ω) : Set Ω)) =
        (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).fl := by
      funext X
      show _ = IntermediateField.adjoin k (T.fl X : Set Ω)
      refine le_antisymm ?_ (IntermediateField.adjoin.mono _ _ _ (IntermediateField.subset_adjoin F₁ _))
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have : IntermediateField.adjoin F₁ (T.fl X : Set Ω) ≤
          (IntermediateField.adjoin k (T.fl X : Set Ω)).restrictScalars F₁ := by
        rw [IntermediateField.adjoin_le_iff]
        exact fun y hy => IntermediateField.subset_adjoin k _ hy
      exact this hx
    have e2 := (PadicSections.G.AdjointInvariance.adjoint_congr_definitionField (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) _ hfl u u').mp e1
    exact ((hAlgebraicBaseChangeProperty p K k Ω hp hU h T hT h T hT).2 u u').mp e2
  exact Submodule.span_mono hEs (h𝒜 ha)

end PadicSections.G.RangeEndomorphism
