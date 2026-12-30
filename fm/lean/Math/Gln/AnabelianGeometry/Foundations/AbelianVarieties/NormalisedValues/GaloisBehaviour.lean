import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.FiniteIndexStabiliser
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.CommonGaloisFactor
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaQuotients.Main
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing

noncomputable section

open Classical

namespace PadicSections.G.GaloisBehaviour

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField PadicSections.G.DegreeBoundStatements
  PadicSections.G.FiniteIndexStabiliser PadicSections.G.CommonGaloisFactor

theorem dG_of (hF2 : F2) : RatioMovedByRootOfUnity := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb
  have hS0a : S0a := s0a_of (thetaFunctionFirstStatement_of_quadraticProductRelation quadraticProductRelation_holds c0_of)
  obtain ⟨V, hV0, hV⟩ := finiteIndexMovesByLattice_holds p K k Ω hp hU h T hT e C hC N b hb
  have he2 : 1 ≤ e ^ 2 := Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 he.ne_zero)
  refine ⟨4 ^ h * V.index, 2 * e ^ 2, by omega, ?_⟩
  intro m W β f hL κ hκ hP
  obtain ⟨-, -, U, hU0, hU4, hUσ⟩ :=
    hF2 p K k Ω hp hU h T hT l m W β f hl hlp hL.1 hL.2.2.2.1 hL.2.2.1
  refine ⟨U ⊓ V, Subgroup.index_inf_ne_zero hU0 hV0,
    le_trans Subgroup.index_inf_le (Nat.mul_le_mul_right _ hU4), ?_⟩
  intro σ hσ c hc j₀ hj₀ j
  have hSy := hL.2.2.2.1
  have hν : 2 ≤ l ^ (2 * m) := le_trans hl.two_le (Nat.le_self_pow (by have := hL.1; omega) l)
  have hA : T.IsFixedOverSubfield (k0 K k Ω) (l ^ (2 * m) • β) := galoisFixed_nsmul₃ T _ _ β hSy.1
  obtain ⟨-, -, Q, hQd, hQ⟩ := hT.o4 σ
  obtain ⟨a, η, hfa⟩ := hUσ σ hσ.1 Q hQ hQd
  obtain ⟨G, hG, hGj⟩ := sig_pow hp hU T hT hS0a (l ^ (2 * m)) (e ^ 2) hν he2 _ hA f hSy.2.2.1 σ Q
    hQd a η (fun X => hfa X) c ((hV σ hσ.2).1 c hc)
  have key : ∀ i, σ (psi T (l ^ (2 * m)) e b κ f i c ^ (2 * e ^ 2)) =
      psi T (l ^ (2 * m)) e b κ f i c ^ (2 * e ^ 2) * G :=
    fun i => hGj (b i) (κ i) (hb.1 i).1 ((hV σ hσ.2).2 i) (hP i)
  set t := psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c with htdef
  have hσt : σ (t ^ (2 * e ^ 2)) = t ^ (2 * e ^ 2) := by
    rw [htdef, div_pow, map_div₀, key j, key j₀, mul_div_mul_right _ _ hG]
  by_cases ht : t = 0
  · exact ⟨1, one_pow _, by rw [ht, map_zero, mul_zero]⟩
  · refine ⟨σ t / t, ?_, ?_⟩
    · rw [div_pow, ← map_pow, hσt, div_self (pow_ne_zero _ ht)]
    · rw [div_mul_cancel₀ _ ht]

end PadicSections.G.GaloisBehaviour
