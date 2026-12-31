import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupStabilizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.IntegralPolynomial
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.ConjugateCyclicSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.BivariatePolynomial

namespace PadicSections
namespace G

open Polynomial

theorem fixed_root_count_openNormal_key {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hpl : p ≠ l) {ka K : Type} [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (hR1 : RootC1)
    (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) (io ch) (hKo : HE.EmbeddingWithCharacters p l D io ch) (m : ℕ)
    (t : D.Om) (ht : t ∈ D.Omm m) (htc : t ∉ HE.algebraicConstants p D) (e1 : D.Om → HE.RatFuncZModClosure p)
    (he1 : HE.IsConstantFieldEmbedding p D e1) (C : Subgroup (HE.RatFuncZModGaloisGroup p)) (hC : IsOpen (C : Set (HE.RatFuncZModGaloisGroup p))) :
    ∃ (β : HE.RatFuncZModClosure p) (NS : Subgroup (HE.GK K)) (P : Polynomial (HE.RatFuncZModClosure p)), P ≠ 0 ∧
      P.eval β = 0 ∧ (∀ σ : HE.RatFuncZModGaloisGroup p, σ β = β ↔ σ ∈ C) ∧
      (∀ α, P.eval α = 0 → ∃ σ : HE.RatFuncZModGaloisGroup p, σ β = α) ∧
      HE.OpenNormalIn (D.Km m).fixingSubgroup NS ∧
      ∀ g g' x x', g ∈ (D.Km m).fixingSubgroup → g⁻¹ * g' ∈ NS →
        (g, x) ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m → (g', x') ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m →
        {α | P.eval α = 0 ∧ x α = α}.ncard = {α | P.eval α = 0 ∧ x' α = α}.ncard := by
  have hp0 : (p : D.Om) = 0 := datum_natCast_char_eq_zero (ka := ka) D hR
  have : CharP D.Om p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero Fact.out hp0)
  obtain ⟨β, hβs, hβC⟩ := exists_separable_stabilizer_eq C hC
  obtain ⟨Q, β', hQm, hQs, hQβ, hQst, hQr⟩ :=
    exists_integral_polynomial_same_stabilizer (R := Polynomial (ZMod p)) (F := RatFunc (ZMod p)) (A := HE.RatFuncZModClosure p) β hβs
  obtain ⟨P₀, hP₀m, hP₀c, hcb⟩ := exists_monic_bivariate_enc D e1 he1 Q hQm
  obtain ⟨NS, hNS, hcnt⟩ := hR1 p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1
    (D.Km m).fixingSubgroup (HE.CkP p D) (Or.inr ⟨rfl, rfl⟩) P₀ hP₀m hP₀c (by rw [hcb]; exact hQs)
  refine ⟨β', NS, bivariateTransport e1 P₀, ?_, ?_, ?_, ?_, hNS, hcnt⟩
  · rw [hcb]; exact (hQm.map _).ne_zero
  · rw [hcb]; exact hQβ
  · intro σ; rw [hQst, hβC]
  · intro α hα; rw [hcb] at hα; exact hQr α hα

end G
end PadicSections
