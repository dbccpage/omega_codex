import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.EffectivePartFixed
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.OrbitDecomposition

noncomputable section

open Classical

namespace PadicSections.G.OrbitDecompositionProof

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.OrbitCorrespondence

theorem coDec_of : CoDec := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' C C' Φ d η iJ Φ' d' η' iJ' Fk Fk' _ _ _ _ j e j' e'
    hMd hMd' hJd hJd' hF hF' hL hL' u hu n P z hP hz hu' hfl y₁ D₁ m hzy hD₁ hℓ hiy
  have hcl := (c0_of p K k Ω hp hU).1
  have hPc : GaloisActionFirstClause := rationalPlaceClosedFieldCriterion_of gn_holds₃ (ac_of gn_holds₃) placeDivisorSecondStatement_holds
  set L : Set Ω := (IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) : Set Ω) with hLdef
  have hk0 : ∀ c ∈ k0 K k Ω, c ∈ L := by
    intro c hc
    apply IntermediateField.subset_adjoin
    apply IntermediateField.subset_adjoin
    exact Or.inl hc
  have hfix0 : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → ∀ V, C'.IsRationalPointOver (k0 K k Ω) V → C'.gp σ V = V :=
    fun σ hσ V hV => (hPc p K k Ω hp hU C' hMd'.1 (k0 K k Ω) V hcl).1.2 hV σ (fun c hc => hσ c (hk0 c hc))
  have hfix := PadicSections.G.GaloisFixedDivisor.fix_D1 hp hU hMd' hJd' L hk0 y₁ (hfl y₁ hzy) D₁ m hD₁ hℓ hiy
  exact PadicSections.G.OrbitDecomposition₃.dec hMd'.1 L (k0 K k Ω) hfix0 D₁ hfix

end PadicSections.G.OrbitDecompositionProof
