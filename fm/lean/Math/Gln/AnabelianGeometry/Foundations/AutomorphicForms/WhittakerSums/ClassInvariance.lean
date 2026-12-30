import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdentityRelation

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem om_smul_eq_of_sub_mem (d : AD l ka K) (hW : WeilDifferentialData ka K d.g d.K0 d.om) {D : B.HDiv ka K}
    {ξ ξ' : B.HPlace ka K → K} (h : ξ - ξ' ∈ PadicSections.K.RrA D) {a : K} (ha : a ∈ B.LSp (d.K0 - D)) :
    d.om (a • ξ) = d.om (a • ξ') := by
  have hin : a • (ξ - ξ') ∈ PadicSections.K.RrA d.K0 := by
    intro V t ht
    have h1 := PadicSections.K.inL_of_mem_LSp ha V t ht
    have h2 := h V t ht
    have hv := B.Voc_unif_ne_zero V ht
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul] at h2 ⊢
    calc V.1.valuation a * V.1.valuation (ξ V - ξ' V)
        ≤ V.1.valuation t ^ (-((d.K0 - D) V)) * V.1.valuation t ^ (-(D V)) := by gcongr
      _ = V.1.valuation t ^ (-(d.K0 V)) := by
        rw [← zpow_add₀ hv]; congr 1; simp only [Finsupp.coe_sub, Pi.sub_apply]; ring
  have h0 := (hW.2.2.2.2.2.1 d.K0).2 le_rfl _ hin
  rw [smul_sub, map_sub] at h0
  exact sub_eq_zero.1 h0

theorem Ph_congr_of_sub_mem_RrA (d : AD l ka K) (hW : WeilDifferentialData ka K d.g d.K0 d.om) {D : B.HDiv ka K}
    {ξ ξ' : B.HPlace ka K → K} (h : ξ - ξ' ∈ PadicSections.K.RrA D) : WhittakerSum d D ξ = WhittakerSum d D ξ' := by
  unfold WhittakerSum
  congr 1
  apply finsum_congr; intro a
  apply finsum_congr; intro ha
  rw [om_smul_eq_of_sub_mem d hW h ha.1]

theorem isDivOf_unique_of_baseP (hb : FunctionFieldBasicProperties ka K) {f : K} {D1 D2 : B.HDiv ka K}
    (h1 : B.IsDivOf ka K f D1) (h2 : B.IsDivOf ka K f D2) : D1 = D2 := by
  ext V
  obtain ⟨t, ht⟩ := hb.1 V
  have hv := B.Voc_unif_ne_zero V ht
  have e := (h1 V t ht).symm.trans (h2 V t ht)
  exact zpow_right_injective₀ (zero_lt_iff.2 hv) (ne_of_lt ht.1) e

theorem dvF_eq_of_isDivOf_of_baseP (hb : FunctionFieldBasicProperties ka K) {f : K} {D : B.HDiv ka K} (h : B.IsDivOf ka K f D) :
    dvF ka f = D := by
  have hex : ∃ D : B.HDiv ka K, B.IsDivOf ka K f D := ⟨D, h⟩
  unfold dvF
  rw [dif_pos hex]
  exact isDivOf_unique_of_baseP hb hex.choose_spec h

theorem mem_LSp_iff_inL₂ {D : B.HDiv ka K} {f : K} : f ∈ B.LSp D ↔ B.InL D f :=
  ⟨PadicSections.K.inL_of_mem_LSp, fun h => Submodule.subset_span h⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
