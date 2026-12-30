import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.FunctionZerosFinite
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.FiniteDenominatorFamily
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ZeroFinitenessStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaZeroPlacesFinite_of_thetaRatioIsValue (hH1 : ThetaRatioIsValue) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hGv : GenericValuesStatement) (hS0a : S0a) (hS0b : S0b) :
    ThetaZeroPlacesFinite := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ b ⟨V₀, y₀', hV₀, hne⟩
  haveI : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨L, hL, hbL⟩ := hT.o5h b
  have hbb : T.IsFixedOverSubfield L (b + b) := fun σ hσ => by rw [smul_add, hbL σ hσ]
  obtain ⟨P, hP⟩ := (hGv p K k Ω hp hU C hC L).1 hL.2
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π P)
  have hy : π P = ZarhinThetaJacobians.cl T y₀ := hy₀.symm
  have hS := hS0a p K k Ω hp hU h T hT L hL
  let B0 : Fin 2 → T.M := ![b, b]
  have hB0 : ∀ i, T.IsFixedOverSubfield L (B0 i) := Fin.forall_fin_two.2 ⟨hbL, hbL⟩
  have hsum0 : ∑ i, B0 i = b + b := by simp [B0, Fin.sum_univ_two]
  have hdn0 : ∀ X, T.ThetaTranslateProduct B0 X = T.ϑ (X + b) * T.ϑ (X + b) := by
    intro X; simp [ThetaVarietyData.ThetaTranslateProduct, B0, Fin.prod_univ_two]
  have hSec : ∀ B : Fin 2 → T.M, (∀ i, T.IsFixedOverSubfield L (B i)) → ∑ i, B i = b + b →
      T.ThetaTranslateProduct B ∈ T.Sec L 2 (b + b) := by
    intro B h1 h2
    have := hS.1 2 B le_rfl h1
    rwa [h2] at this
  have hmove : ∀ B : Fin 2 → T.M, (∀ i, T.IsFixedOverSubfield L (B i)) → ∑ i, B i = b + b → T.ThetaTranslateProduct B y₀ = 0 →
      ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ThetaTranslateProduct B y = 0 := by
    intro B h1 h2 h0 V y hV
    obtain ⟨z, hz, hz0⟩ := exists_sub_mem_lattice_and_eq_zero hp hU hC hT hπ hXt hJR hS0b hL hP hy le_rfl hbb
      (hSec B h1 h2) h0 V y hV
    have e : y = z + (y - z) := by abel
    rw [e]; exact (denominator_add_lattice_eq_zero_iff hT B z _ hz).2 hz0
  have hP0 : T.ThetaTranslateProduct B0 y₀ ≠ 0 := by
    intro h0
    have := hmove B0 hB0 hsum0 h0 V₀ y₀' hV₀
    rw [hdn0] at this
    exact hne (mul_self_eq_zero.1 this)
  obtain ⟨S, hSf, hSB, hScov⟩ := exists_finite_family_denominator_ne_zero hp hU hT hS0a hL hbb
  refine (hSf.biUnion (t := fun B => {V : C.CurvePlace₂ | ∃ y, π V = ZarhinThetaJacobians.cl T y ∧ T.ThetaTranslateProduct B y ≠ 0 ∧
    T.ϑ (y + b) = 0}) fun B hB => ?_).subset ?_
  · by_cases hBy : T.ThetaTranslateProduct B y₀ = 0
    · apply Set.Finite.subset Set.finite_empty
      rintro V ⟨y, hV, hy', -⟩
      exact hy' (hmove B (hSB B hB).1 (hSB B hB).2 hBy V y hV)
    · obtain ⟨φ, hφ⟩ := hH1 p K k Ω hp hU C hC h T hT π hπ 2 B0 B
        (hsum0.trans (hSB B hB).2.symm) ⟨P, y₀, hy, hBy⟩
      have hφ0 : φ ≠ 0 := by
        intro e
        have hv := (hφ P y₀ hy hBy).2
        rw [e, placeValue_map_zero] at hv
        exact div_ne_zero hP0 hBy hv.symm
      refine (finite_places_placeValue_eq_zero C hC.1 hφ0).subset ?_
      rintro V ⟨y, hV, hy', hz⟩
      obtain ⟨hm, hv⟩ := hφ V y hV hy'
      refine ⟨hm, ?_⟩
      rw [hv, hdn0, hz, zero_mul, zero_div]
  · rintro V ⟨y, hV, hz⟩
    obtain ⟨B, hB, hBy⟩ := hScov y
    exact Set.mem_biUnion hB ⟨y, hV, hBy, hz⟩

end PadicSections.G.Mv
