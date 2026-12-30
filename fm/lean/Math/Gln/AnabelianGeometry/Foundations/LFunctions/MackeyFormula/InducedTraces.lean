import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.MackeyFormula.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.MackeyFormula.RegroupedSum

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem indFun_inv_eq_indFun_inv_char {G E : Type} [Group G] [Fintype G] [DecidableEq G] [Field E] (C : Subgroup G)
    [DecidablePred (· ∈ C)] (η : C →* Eˣ) (q : G) : indFun C η q⁻¹ = indFun C η⁻¹ q := by
  unfold indFun
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have e : x * q⁻¹ * x⁻¹ = (x * q * x⁻¹)⁻¹ := by group
  by_cases h : x * q * x⁻¹ ∈ C
  · have h' : x * q⁻¹ * x⁻¹ ∈ C := e ▸ C.inv_mem h
    rw [dif_pos h', dif_pos h]
    have hx : (⟨x * q⁻¹ * x⁻¹, h'⟩ : C) = (⟨x * q * x⁻¹, h⟩ : C)⁻¹ := Subtype.ext e
    rw [hx, map_inv, MonoidHom.inv_apply]
  · have h' : x * q⁻¹ * x⁻¹ ∉ C := fun h' => h (by
      have := C.inv_mem h'
      rwa [e, inv_inv] at this)
    rw [dif_neg h', dif_neg h]

theorem extendCharByOneGalois_inv {K : Type} [Field K] {l : ℕ} [Fact l.Prime] (N : Subgroup (HE.GK K)) [N.Normal]
    (C : Subgroup (HE.GK K ⧸ N)) (η : C →* (PadicAlgCl l)ˣ) (g : HE.GK K) :
    extendCharByOneGalois N C η⁻¹ g = (extendCharByOneGalois N C η g)⁻¹ := by
  unfold extendCharByOneGalois
  split_ifs with h
  · rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  · rw [inv_one]

theorem artinInductionPowerSumFormula_of (hBase : Base) (hFin : FunctionFieldDivisorFiniteness) (hBel : ExistsPlaceBelow) (hMack : MackeyFormulaAtFrobeniusPowers) : ArtinInductionPowerSumFormula := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hE N _ hNo hIn _ hPG C hC η M ch hH ka' _ hFF' r hr
    hdeg j pi' hpi' M' ch' hOK m hm
  have hFF : B.IsFunField ka K := hE.1
  have hB := hBase ka K hFF
  have hB' := hBase ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hFF'
  have hdx : ∀ x : B.HPlace ka K, 1 ≤ x.deg := fun x => (hB.2.2.2.2.2.2.1 x).1
  obtain ⟨_, hCX⟩ := (hFin ka K hFF).2.2
  obtain ⟨_, hCY⟩ := (hFin ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hFF').2.2
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      have h1 := Finite.one_lt_card (α := ka')
      rw [hr, pow_zero] at h1
      exact absurd h1 (lt_irrefl 1)
    · exact h0
  have hM1 := hMack l p hp hlp ka K hFF N hNo hIn hPG C hC η ka' hFF' r hr hdeg j
  have hM2 := hMack l p hp hlp ka K hFF N hNo hIn hPG C hC η⁻¹ ka' hFF' r hr hdeg j
  have hbel := hBel l p hp hlp ka K hFF N hNo hIn hPG C hC η ka' hFF' r hr hdeg j
  constructor
  · exact traceSum_eq_sum_over_places_above ka' pi pi' (HeckeConductorPlaces M ch) (HeckeConductorPlaces M' ch') ch ch'
      (fun g => indFun C η (QuotientGroup.mk g)) (fun y => extendCharByOneGalois N C η (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y))) r m hr1 hm
      hdx (fun n => (hCX n).1) (fun n => (hCY n).1) hbel (fun x y h => hOK.2.2.1 x y h)
      (fun x => (hM1 x).1) (fun x y h => (hM1 x).2.1 y h) (fun x _ k hk => (hM1 x).2.2 k hk)
      (fun x y h hx => hOK.2.2.2 x y h hx)
  · refine traceSum_eq_sum_over_places_above ka' pi pi' (HeckeConductorPlaces M ch) (HeckeConductorPlaces M' ch') ch⁻¹ ch'⁻¹
      (fun g => indFun C η (QuotientGroup.mk g⁻¹)) (fun y => extendCharByOneGalois N C η⁻¹ (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y))) r m hr1 hm
      hdx (fun n => (hCX n).1) (fun n => (hCY n).1) hbel (fun x y h => hOK.2.2.1 x y h)
      (fun x => (hM2 x).1) (fun x y h => (hM2 x).2.1 y h) ?_ ?_
    · intro x _ k hk
      show indFun C η (QuotientGroup.mk (frX x ^ k)⁻¹) = _
      rw [QuotientGroup.mk_inv, indFun_inv_eq_indFun_inv_char]
      exact (hM2 x).2.2 k hk
    · intro x y h hx
      rw [MonoidHom.inv_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
        hOK.2.2.2 x y h hx, extendCharByOneGalois_inv, mul_inv, inv_pow]

end FunctionFieldLFunctionRoots
end G
end PadicSections
