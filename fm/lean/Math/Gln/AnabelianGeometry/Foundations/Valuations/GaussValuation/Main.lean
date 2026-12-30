import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ResidueData
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Factorization
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.PointAtInfinity
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.FinitePoint
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.GaussPlace

namespace PadicSections.G.HR

open Polynomial

noncomputable def projLinePointResidueData {F : Type} [Field F] : Option F → residueMapData (RatFunc F) F
  | some a => finitePointResidueData a
  | none => ratFuncResidueDataAtInfty F

theorem projLinePointResidueData_S {F : Type} [Field F] (x : Option F) (r : RatFunc F) :
    r ∈ (projLinePointResidueData x).S ↔ r ∈ projLineLocalRing x := by
  cases x with
  | some a => exact finitePointResidueData_S a r
  | none =>
    show r ∈ ratFuncDegreeLeSet F ↔ _
    rw [ratFuncDegreeLeSet_eq]

theorem projLinePointResidueData_const {F : Type} [Field F] (x : Option F) (r : F) :
    (projLinePointResidueData x).Φ (algebraMap F (RatFunc F) r) = r := by
  cases x with
  | some a => exact finitePointResidueData_const a r
  | none => exact ratFuncValueAtInfty_const r

theorem gaussSetIsValuationRingAll_fac_pt {k : Type} [Field k] (O : ValuationSubring k)
    (x : Option (IsLocalRing.ResidueField O)) (a : O)
    (ha : ∀ b, x = some b → IsLocalRing.residue O a = b) :
    ∀ h : RatFunc k, h ≠ 0 → ∃ c : k, ∃ i : ℤ,
      ∃ u ∈ ((gaussResidueData O).comp (projLinePointResidueData x)).S,
        ((gaussResidueData O).comp (projLinePointResidueData x)).Φ u ≠ 0 ∧
        h = algebraMap k (RatFunc k) c * projLineLocalParameter O x a ^ i * u := by
  have hD : ∀ h : RatFunc k, h ≠ 0 → ∃ c, (fun c => ∃ c' : k, c = algebraMap k (RatFunc k) c') c ∧
      ∃ u ∈ (gaussResidueData O).S, (gaussResidueData O).Φ u ≠ 0 ∧ h = c * u := by
    intro h hh
    obtain ⟨c, u, hu, hΦ, e⟩ := gaussResidueData_units O h hh
    exact ⟨_, ⟨c, rfl⟩, u, hu, hΦ, e⟩
  cases x with
  | none =>
    obtain ⟨hπ, hπΦ⟩ := gaussResidueData_parInf O
    have hf := (gaussResidueData O).factor (ratFuncResidueDataAtInfty _) _ _ hπ
      (by rw [hπΦ]; exact inv_ne_zero RatFunc.X_ne_zero)
      (fun w hw => by rw [hπΦ]; exact gaussSetIsValuationRingAll_inf_decomp w hw) hD
    intro h hh
    obtain ⟨_, ⟨c, rfl⟩, i, u, hu, hΦ, e⟩ := hf h hh
    exact ⟨c, i, u, hu, hΦ, e⟩
  | some b =>
    have hb := ha b rfl
    obtain ⟨hπ, hπΦ⟩ := gaussResidueData_parFin O a
    rw [hb] at hπΦ
    have hπ0 : (RatFunc.X : RatFunc (IsLocalRing.ResidueField O)) -
        algebraMap _ (RatFunc (IsLocalRing.ResidueField O)) b ≠ 0 := by
      rw [← gaussSetIsValuationRingAll_fin_par]; exact gaussSetIsValuationRingAll_fin_ne (X_sub_C_ne_zero b)
    have hf := (gaussResidueData O).factor (finitePointResidueData b) _ _ hπ
      (by rw [hπΦ]; exact hπ0)
      (fun w hw => by rw [hπΦ]; exact finitePointResidueData_decomp b w hw) hD
    intro h hh
    obtain ⟨_, ⟨c, rfl⟩, i, u, hu, hΦ, e⟩ := hf h hh
    exact ⟨c, i, u, hu, hΦ, e⟩

theorem gaussSetIsValuationRing_holds {k : Type} [Field k] (O : ValuationSubring k) : gaussSetIsValuationRing O := by
  refine ⟨(gaussResidueData O).toValuationSubring₂, ?_, (gaussResidueData O).resEquiv, ?_, ?_, ?_⟩
  · ext h; exact gaussResidueData_S O h
  · intro f hf
    rw [residueMapData.resEquiv_apply]
    exact gaussResidueData_poly O f
  · intro h hh
    obtain ⟨c, u, hu, hΦ, rfl⟩ := gaussResidueData_units O h hh
    obtain ⟨v, hv⟩ := (gaussResidueData O).exists_unit u hu hΦ
    exact ⟨c, v, by rw [hv]⟩
  · intro x
    refine ⟨((gaussResidueData O).comp (projLinePointResidueData x)).toValuationSubring₂, ?_,
      ⟨((gaussResidueData O).comp (projLinePointResidueData x)).resEquiv, ?_⟩, ?_⟩
    · ext h
      show (h ∈ (gaussResidueData O).S ∧ (gaussResidueData O).Φ h ∈ (projLinePointResidueData x).S) ↔
        ∃ hG : h ∈ (gaussResidueData O).toValuationSubring₂, (gaussResidueData O).resEquiv
          (IsLocalRing.residue (gaussResidueData O).toValuationSubring₂ ⟨h, hG⟩) ∈ projLineLocalRing x
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (projLinePointResidueData_S x _).1 h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (projLinePointResidueData_S x _).2 h2⟩
    · intro c hc
      rw [residueMapData.resEquiv_apply, residueMapData.comp_Φ, gaussResidueData_const, projLinePointResidueData_const]
    · intro a ha h hh
      obtain ⟨c, i, u, hu, hΦ, e⟩ := gaussSetIsValuationRingAll_fac_pt O x a ha h hh
      obtain ⟨v, hv⟩ := ((gaussResidueData O).comp (projLinePointResidueData x)).exists_unit u hu hΦ
      exact ⟨c, i, v, by rw [hv]; exact e⟩

theorem gaussSetIsValuationRingAll_holds : gaussSetIsValuationRingAll := fun _ _ O => gaussSetIsValuationRing_holds O

end PadicSections.G.HR
