import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.CompatibleFrames
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.ValueOfUnit

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem reduction_sub_placeValue_isUnit {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (C : Cv K Ω) (s : Sp Ω) (u : ValuationSubring C.F)
    (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (hRj : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (T : C.CurvePlace₂ → C.F)
    (hT : ∀ y, T y ∈ C.F₀ ∧ T y ∈ y.1 ∧ B.IsUnif y (T y - algebraMap Ω C.F (C.vl y (T y))))
    (W : C.CurvePlace₂) :
    ∃ hm : T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W))) ∈ u,
      rd ⟨_, hm⟩ = T (rp W) - algebraMap Ω C.F (C.vl (rp W) (T (rp W))) ∧
      IsUnit (⟨_, hm⟩ : u) := by
  obtain ⟨-, hloc, h3, h4, -, h6, -, h8, -⟩ := hRj
  have hTL : T (rp W) ∈ C.FunctionSubfieldOver (k0 K k Ω) := mem_functionsOver_of_mem_baseForm C _ (hT _).1
  obtain ⟨hTu, hTrd⟩ := h4 _ hTL
  obtain ⟨-, hvw⟩ := h6 W _ hTL (hT _).2.1
  obtain ⟨hau, hard⟩ := h3 _ hvw
  have h8' := (h8 ⟨_, hTu⟩ (rp W) (fun x hx => (h6 x _ hTL (by rw [hx]; exact (hT _).2.1)).1)).2 W rfl
  rw [hTrd] at h8'
  obtain ⟨hw', hρ⟩ := h8'
  have hmem : T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W))) ∈ u := u.sub_mem hTu hau
  have hrd : rd ⟨_, hmem⟩ = T (rp W) - algebraMap Ω C.F (C.vl (rp W) (T (rp W))) := by
    have e : (⟨_, hmem⟩ : u) = ⟨_, hTu⟩ - ⟨_, hau⟩ := rfl
    rw [e, map_sub, hTrd, hard, hρ]
  refine ⟨hmem, hrd, ?_⟩
  have hne : rd ⟨_, hmem⟩ ≠ 0 := by
    rw [hrd]; exact PadicSections.G.UniformizerValuationBounds.unif_ne (V := rp W) (hT _).2.2
  exact isUnit_of_map_unit rd _ (Ne.isUnit hne)

theorem placeValue_sub_placeValue_in_fibre (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hOv : s.IsSpecializationOver (k0 K k Ω)) (hRj : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (hCr : PlaceDivisorNinthStatement)
    (T : C.CurvePlace₂ → C.F)
    (hT : ∀ y, T y ∈ C.F₀ ∧ T y ∈ y.1 ∧ B.IsUnif y (T y - algebraMap Ω C.F (C.vl y (T y))))
    (W x : C.CurvePlace₂) (hx : rp x = rp W) (hne : x ≠ W) :
    T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W))) ∈ x.1 ∧
      C.vl x (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) =
        C.vl x (T (rp W)) - C.vl W (T (rp W)) ∧
      C.vl x (T (rp W)) - C.vl W (T (rp W)) ≠ 0 ∧
      x.1.valuation (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) = 1 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hTL : T (rp W) ∈ C.FunctionSubfieldOver (k0 K k Ω) := mem_functionsOver_of_mem_baseForm C _ (hT _).1
  have h6 := hRj.2.2.2.2.2.1
  have hTx : T (rp W) ∈ x.1 := (h6 x _ hTL (by rw [hx]; exact (hT _).2.1)).1
  have hax : algebraMap Ω C.F (C.vl W (T (rp W))) ∈ x.1 := x.2.1 _
  have hmem : T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W))) ∈ x.1 := x.1.sub_mem hTx hax
  have hvl : C.vl x (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) =
      C.vl x (T (rp W)) - C.vl W (T (rp W)) := by
    rw [sub_eq_add_neg, C.placeValue_add₂ hF hΩ x hTx (x.1.neg_mem _ hax),
      C.placeValue_neg₂ hF hΩ x hax, C.placeValue_algebraMap₂ hF hΩ x, ← sub_eq_add_neg]
  have hcr := hCr p K k Ω hp hU C hC s u rd rp hOv hRj W (T (rp W)) hTL (hT _).2.1 (hT _).2.2
  have hv0 : C.vl x (T (rp W)) - C.vl W (T (rp W)) ≠ 0 := by
    intro h0; exact hne (hcr.1.2 x hx (sub_eq_zero.1 h0))
  refine ⟨hmem, hvl, hv0, ?_⟩
  have hu := C.inv_mem_and_placeValue_inv_of_ne_zero hF hΩ x hmem (by rw [hvl]; exact hv0)
  have h1 : x.1.valuation (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ≤ 1 :=
    (x.1.valuation_le_one_iff _).2 hmem
  have h2 : x.1.valuation (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W))))⁻¹ ≤ 1 :=
    (x.1.valuation_le_one_iff _).2 hu.1
  rw [map_inv₀] at h2
  have hne0 : T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W))) ≠ 0 := by
    intro h0; apply hv0; rw [← hvl, h0, C.placeValue_zero hF hΩ x]
  have hz : x.1.valuation (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ≠ 0 :=
    (Valuation.ne_zero_iff x.1.valuation).2 hne0
  exact le_antisymm h1 (by rwa [inv_le_one₀ (zero_lt_iff.2 hz)] at h2)

end PadicSections.G.ThetaVarieties
