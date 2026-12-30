import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

namespace VBelowMap

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem sa_integral [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (y : K₁) : @IsIntegral F K₁ _ _ z.toRingHom.toAlgebra y := by
  letI := z.toRingHom.toAlgebra
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hzx : Transcendental k (z x) := fun h =>
    hx ((isAlgebraic_algHom_iff z z.toRingHom.injective).1 h)
  obtain ⟨D, hD⟩ := (PadicSections.K.poleDegreeEqFieldDegree_holds k K₁ hK (z x) hzx).1
  haveI := ((PadicSections.K.poleDegreeEqFieldDegree_holds k K₁ hK (z x) hzx).2 D hD).1
  set E := IntermediateField.adjoin k {z x}
  have hE : E ≤ z.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by simpa using AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  obtain ⟨p, hpm, hp⟩ := IsIntegral.of_finite E y
  have hlift : p.map (algebraMap E K₁) ∈ Polynomial.lifts (algebraMap F K₁) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hE (p.coeff n).2)
    exact ⟨f, hf⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hpm.map _)
  refine ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq, ← Polynomial.eval₂_eq_eval_map]
  exact hp

theorem sa_mem (z : F →ₐ[k] K₁) (P : HPlace k K₁) (c : k) : algebraMap k F c ∈ VBs z P := by
  unfold VBs
  rw [ValuationSubring.mem_comap]
  change z (algebraMap k F c) ∈ P.1
  rw [z.commutes]
  exact P.2.1 c

theorem sa_ne_top [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (P : HPlace k K₁) : VBs z P ≠ ⊤ := by
  letI := z.toRingHom.toAlgebra
  haveI : IsScalarTower k F K₁ := IsScalarTower.of_algebraMap_eq (fun c => (z.commutes c).symm)
  exact PadicSections.H.YFixQuotA.comap_ne_top (K := k) (sa_integral hF hK z) P

theorem pointDivisor_eq_single_placeBelow [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (P : HPlace k K₁) : VPt z P = Finsupp.single (placeBelowAlongEmbedding hF hK z P) 1 := by
  unfold VPt
  rw [dif_pos ⟨sa_mem z P, sa_ne_top hF hK z P⟩]
  rfl

theorem placeBelow_surjective [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁) :
    Function.Surjective (placeBelowAlongEmbedding hF hK z) := by
  intro V
  let _ := z.toRingHom.toAlgebra
  have : IsScalarTower k F K₁ := IsScalarTower.of_algebraMap_eq (fun c => (z.commutes c).symm)
  obtain ⟨Q, hQ⟩ := PadicSections.H.YFixQuotA.exists_above (K := k) (FY := K₁) V
  exact ⟨Q, Subtype.ext hQ⟩

theorem placeBelow_fiber_finite [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁)
    (V : HPlace k F) : (placeBelowAlongEmbedding hF hK z ⁻¹' {V}).Finite := by
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF V
  have ht0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  have hzt0 : z t ≠ 0 := fun h => ht0 (z.toRingHom.injective (by change z t = z 0; rw [h, map_zero]))
  obtain ⟨D, hD⟩ := PadicSections.K.exists_isDivOf_of_ne_zero₃ hK hzt0
  refine D.support.finite_toSet.subset ?_
  intro P hP
  have hPV : VBs z P = V.1 := congrArg Subtype.val hP
  have htV : t ∈ V.1 := (V.1.valuation_le_one_iff t).1 ht.1.le
  have hti : t⁻¹ ∉ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, not_le]
    exact (one_lt_inv₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht))).2 ht.1
  have h1 : z t ∈ P.1 := by
    have : t ∈ VBs z P := hPV ▸ htV
    exact ValuationSubring.mem_comap.1 this
  have h2 : (z t)⁻¹ ∉ P.1 := by
    intro h
    apply hti
    rw [← hPV]
    unfold VBs
    rw [ValuationSubring.mem_comap]
    change z t⁻¹ ∈ P.1
    rw [map_inv₀]; exact h
  obtain ⟨T, hT⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hK P
  have hv := hD P T hT
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  rw [h0, zpow_zero] at hv
  apply h2
  rw [← P.1.valuation_le_one_iff, map_inv₀, hv, inv_one]

end VBelowMap

theorem sa_vBelowMap : PlaceBelowMapExists := by
  intro k F _ _ _ p l n hS K₁ _ _ hK z
  obtain ⟨hk, -, -, -, -, hF, -⟩ := hS
  exact ⟨VBelowMap.placeBelowAlongEmbedding hF hK z, fun P => rfl, VBelowMap.pointDivisor_eq_single_placeBelow hF hK z, VBelowMap.placeBelow_surjective hF hK z,
    VBelowMap.placeBelow_fiber_finite hF hK z⟩

end G
end PadicSections

end
