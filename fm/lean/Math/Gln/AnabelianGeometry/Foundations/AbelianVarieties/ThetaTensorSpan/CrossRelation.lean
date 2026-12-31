import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.FinePoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.ThetaRatioRational
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ZeroFinitenessStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaCrossIdentity

theorem cross {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hZ : ThetaZeroPlacesFinite) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a : T.M}
    {D D' : C.Dv} {e e' : T.M → C.F} {c c' : C.CurvePlace₂ → T.M → Ωˣ} (hK : Kvc C T π a D e c)
    (hK' : Kvc C T π a D' e' c') {b β : T.M}
    (hb : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) ≠ 0)
    (hβ : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + β) ≠ 0) :
    e' b * e β = e b * e' β := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hZb := hZ p K k Ω hp hU C hC h T hT π hπ b hb
  have hZβ := hZ p K k Ω hp hU C hC h T hT π hπ β hβ
  have hfin := ((hZb.union hZβ).union (Finset.finite_toSet D.support)).union (Finset.finite_toSet D'.support)
  have hinf : Infinite C.CurvePlace₂ := (PadicSections.V.CBaseT_base Ω C.F hC.1).2.2.2.2.1
  refine eq_of_values_eq_on_infinite p K k Ω hp hU C hC hfin.infinite_compl (fun V hV => ?_)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Finset.mem_coe, Finsupp.mem_support_iff, not_not,
    Set.mem_ofPred_eq] at hV
  obtain ⟨⟨⟨hVb, hVβ⟩, hD⟩, hD'⟩ := hV
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (π V)
  have hcl : π V = ZarhinThetaJacobians.cl T y := hy.symm
  have nb : T.ϑ (y + b) ≠ 0 := fun h0 => hVb ⟨y, hcl, h0⟩
  have nβ : T.ϑ (y + β) ≠ 0 := fun h0 => hVβ ⟨y, hcl, h0⟩
  obtain ⟨m1, v1⟩ := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π hK' hD' hcl nb
  obtain ⟨m2, v2⟩ := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π hK hD hcl nβ
  obtain ⟨m3, v3⟩ := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π hK hD hcl nb
  obtain ⟨m4, v4⟩ := value_eq_mul_theta_ratio p K k Ω hp hU C hC T π hK' hD' hcl nβ
  refine ⟨mul_mem m1 m2, mul_mem m3 m4, ?_⟩
  rw [value_mul_of_regular p K k Ω hp hU C hC V m1 m2, value_mul_of_regular p K k Ω hp hU C hC V m3 m4, v1, v2, v3, v4]
  ring

end ThetaCrossIdentity

end PadicSections.G.Mv
