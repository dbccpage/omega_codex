import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.ProductLemmas

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem reduction_mem_lsp_mapDomain (hCr : PlaceDivisorNinthStatement) (hLd : PlaceDivisorFourthStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω) (u : ValuationSubring C.F)
    (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (hOv : s.IsSpecializationOver (k0 K k Ω)) (hRj : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp)
    (T : C.CurvePlace₂ → C.F)
    (hT : ∀ y, T y ∈ C.F₀ ∧ T y ∈ y.1 ∧ B.IsUnif y (T y - algebraMap Ω C.F (C.vl y (T y))))
    (Ψ Φ₁ : C.Frm) (hΦ₁t : ∀ y, Φ₁.t y = T y - algebraMap Ω C.F (C.vl y (T y)))
    (hΨt : ∀ x, Ψ.t x = (T (rp x) - algebraMap Ω C.F (C.vl x (T (rp x)))))
    (Z : C.Dv) (h₁ : C.F) (hh₁u : h₁ ∈ u) (hIn : B.InL Z h₁) :
    rd ⟨h₁, hh₁u⟩ ∈ B.LSp (Finsupp.mapDomain rp Z) ∧
    ∀ x : C.CurvePlace₂, s.SpecializesTo₂ (C.cf x (Ψ.t x) (Z x) h₁ *
        ∏ W ∈ (Z.support.filter (fun W => rp W = rp x)).erase x,
          (C.vl x (T (rp x)) - C.vl W (T (rp x))) ^ Z W)
      (C.cf (rp x) (Φ₁.t (rp x)) (Finsupp.mapDomain rp Z (rp x)) (rd ⟨h₁, hh₁u⟩)) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hI := fun W => reduction_sub_placeValue_isUnit C s u rd rp hRj T hT W
  choose hmW hrdW huW using hI
  let uτ : C.CurvePlace₂ → uˣ := fun W => (huW W).unit
  have huτ' : ∀ W, (uτ W : u) = ⟨(T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))), hmW W⟩ := fun W => (huW W).unit_spec
  have hrdτ : ∀ W, rd (uτ W : u) = Φ₁.t (rp W) := fun W => by rw [huτ', hrdW, hΦ₁t]
  have hprodF : ∀ A : Finset C.CurvePlace₂, (((∏ W ∈ A, uτ W ^ Z W : uˣ) : u) : C.F) =
      ∏ W ∈ A, (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ^ Z W := by
    intro A
    have := map_coe_units_prod_zpow (Subring.subtype u.toSubring).toMonoidHom A uτ (fun W => Z W)
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Subring.coe_subtype] at this
    rw [this]
    apply Finset.prod_congr rfl; intro W _; rw [huτ']
  have hprodR : ∀ A : Finset C.CurvePlace₂, rd ((∏ W ∈ A, uτ W ^ Z W : uˣ) : u) =
      ∏ W ∈ A, (Φ₁.t (rp W)) ^ Z W := by
    intro A
    have := map_coe_units_prod_zpow rd.toMonoidHom A uτ (fun W => Z W)
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at this
    rw [this]
    apply Finset.prod_congr rfl; intro W _; rw [hrdτ]
  have hreg : ∀ (y : C.CurvePlace₂) (A : Finset C.CurvePlace₂) (x' : C.CurvePlace₂), rp x' = y →
      (∀ W ∈ A, rp W = y) → (x' ∈ Z.support → x' ∈ A) →
      h₁ * ∏ W ∈ A, (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ^ Z W ∈ x'.1 := by
    intro y A x' hx' hA hsA
    rw [← x'.1.valuation_le_one_iff, map_mul, map_prod]
    have hone : ∀ W ∈ A, W ≠ x' → x'.1.valuation ((T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ^ Z W) = 1 := by
      intro W hW hne
      have := (placeValue_sub_placeValue_in_fibre p K k Ω hp hU C hC s u rd rp hOv hRj hCr T hT W x'
        (by rw [hx', hA W hW]) (Ne.symm hne)).2.2.2
      rw [map_zpow₀, this, one_zpow]
    have hh := hIn x' (Ψ.t x') (Ψ.ht x')
    have hv0 : x'.1.valuation (Ψ.t x') ≠ 0 := B.Voc_unif_ne_zero x' (Ψ.ht x')
    by_cases hxA : x' ∈ A
    · rw [Finset.prod_eq_single_of_mem x' hxA (fun W hW hne => hone W hW hne), map_zpow₀, ← hΨt]
      calc x'.1.valuation h₁ * x'.1.valuation (Ψ.t x') ^ Z x'
          ≤ x'.1.valuation (Ψ.t x') ^ (-(Z x')) * x'.1.valuation (Ψ.t x') ^ Z x' :=
            mul_le_mul_left hh _
        _ = 1 := by rw [← zpow_add₀ hv0, neg_add_cancel, zpow_zero]
    · rw [Finset.prod_eq_one (fun W hW => hone W hW (fun e => hxA (e ▸ hW))), mul_one]
      have hz : Z x' = 0 := Finsupp.notMem_support_iff.1 (fun h => hxA (hsA h))
      rw [hz, neg_zero, zpow_zero] at hh
      exact hh
  have hmemL : rd ⟨h₁, hh₁u⟩ ∈ B.LSp (Finsupp.mapDomain rp Z) := by
    rw [RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅]
    intro y t ht
    rw [valuation_eq_of_isUnif₂ (Φ₁.ht y) ht]
    set A := Z.support.filter (fun W => rp W = y) with hAdef
    have hAy : ∀ W ∈ A, rp W = y := fun W hW => (Finset.mem_filter.1 hW).2
    let g : u := ⟨h₁, hh₁u⟩ * ((∏ W ∈ A, uτ W ^ Z W : uˣ) : u)
    have hg : (g : C.F) = h₁ * ∏ W ∈ A, (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ^ Z W := by
      show h₁ * _ = _; rw [hprodF]
    have h8 := (hRj.2.2.2.2.2.2.2.1 g y (fun x hx => by
      rw [hg]; exact hreg y A x hx hAy (fun hs => Finset.mem_filter.2 ⟨hs, hx⟩))).1
    have hrdg : rd g = rd ⟨h₁, hh₁u⟩ * (Φ₁.t y) ^ (Finsupp.mapDomain rp Z y) := by
      show rd (⟨h₁, hh₁u⟩ * _) = _
      rw [map_mul, hprodR, mapDomain_apply_eq_sum_filter,
        zpow_finset_sum_of_ne_zero _ (PadicSections.G.UniformizerValuationBounds.unif_ne (V := y) (Φ₁.ht y))]
      congr 1
      apply Finset.prod_congr rfl; intro W hW; rw [hAy W hW]
    rw [hrdg, ← y.1.valuation_le_one_iff, map_mul, map_zpow₀] at h8
    have hv0 : y.1.valuation (Φ₁.t y) ≠ 0 := B.Voc_unif_ne_zero y (Φ₁.ht y)
    have hpos : 0 < y.1.valuation (Φ₁.t y) ^ (Finsupp.mapDomain rp Z y) :=
      zero_lt_iff.2 (zpow_ne_zero _ hv0)
    rw [zpow_neg]
    have hc : y.1.valuation (Φ₁.t y) ^ (Finsupp.mapDomain rp Z y) ≠ 0 := zpow_ne_zero _ hv0
    calc y.1.valuation (rd ⟨h₁, hh₁u⟩)
        = (y.1.valuation (rd ⟨h₁, hh₁u⟩) * y.1.valuation (Φ₁.t y) ^ (Finsupp.mapDomain rp Z y)) *
            (y.1.valuation (Φ₁.t y) ^ (Finsupp.mapDomain rp Z y))⁻¹ :=
          (mul_inv_cancel_right₀ hc _).symm
      _ ≤ 1 * (y.1.valuation (Φ₁.t y) ^ (Finsupp.mapDomain rp Z y))⁻¹ := mul_le_mul_left h8 _
      _ = _ := one_mul _
  refine ⟨hmemL, fun x => ?_⟩
  have hTL : T (rp x) ∈ C.FunctionSubfieldOver (k0 K k Ω) := mem_functionsOver_of_mem_baseForm C _ (hT _).1
  have hcr := hCr p K k Ω hp hU C hC s u rd rp hOv hRj x (T (rp x)) hTL (hT _).2.1 (hT _).2.2
  set S := (Z.support.filter (fun W => rp W = rp x)).erase x with hSdef
  have hSy : ∀ W ∈ S, rp W = rp x ∧ W ≠ x := fun W hW => by
    rw [hSdef, Finset.mem_erase, Finset.mem_filter] at hW; exact ⟨hW.2.2, hW.1⟩
  let f : u := ⟨h₁, hh₁u⟩ * ((∏ W ∈ S, uτ W ^ Z W : uˣ) : u)
  have hf : (f : C.F) = h₁ * ∏ W ∈ S, (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ^ Z W := by
    show h₁ * _ = _; rw [hprodF]
  have hfreg : ∀ x' : C.CurvePlace₂, rp x' = rp x → x' ≠ x → (f : C.F) ∈ x'.1 := fun x' hx' hne => by
    rw [hf]
    exact hreg (rp x) S x' hx' (fun W hW => (hSy W hW).1) (fun hs => by
      rw [hSdef, Finset.mem_erase, Finset.mem_filter]; exact ⟨hne, hs, hx'⟩)
  have hto := hcr.2 f hfreg (Z x)
  rw [← hΨt x, ← hΦ₁t (rp x)] at hto
  have hat : ∀ W ∈ S, (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ∈ x.1 ∧
      C.vl x (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) = C.vl x (T (rp W)) - C.vl W (T (rp W)) ∧
      C.vl x (T (rp W)) - C.vl W (T (rp W)) ≠ 0 := fun W hW => by
    have := (placeValue_sub_placeValue_in_fibre p K k Ω hp hU C hC s u rd rp hOv hRj hCr T hT W x (hSy W hW).1.symm (hSy W hW).2.symm)
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  obtain ⟨hPm, hPv⟩ := placeValue_prod_zpow C hF hΩ x S (fun W => (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W))))) (fun W => Z W)
    (fun W hW => ⟨(hat W hW).1, by rw [(hat W hW).2.1]; exact (hat W hW).2.2⟩)
  have hPle : x.1.valuation (∏ W ∈ S, (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ^ Z W) ≤ x.1.valuation (Ψ.t x) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (x.1.valuation_le_one_iff _).2 hPm
  have hLd1 := hLd p K k Ω hp hU C hC x (Ψ.t x) h₁ (∏ W ∈ S, (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ^ Z W) (Z x) 0 (Ψ.ht x)
    (hIn x _ (Ψ.ht x)) hPle
  have hLd0 := hLd p K k Ω hp hU C hC x (Ψ.t x) (∏ W ∈ S, (T (rp W) - algebraMap Ω C.F (C.vl W (T (rp W)))) ^ Z W) 1 0 0 (Ψ.ht x)
    hPle (by rw [map_one, neg_zero, zpow_zero])
  have eL : C.cf x (Ψ.t x) (Z x) (f : C.F) = C.cf x (Ψ.t x) (Z x) h₁ *
      ∏ W ∈ S, (C.vl x (T (rp x)) - C.vl W (T (rp x))) ^ Z W := by
    rw [hf]
    have e1 := hLd1.1
    rw [add_zero] at e1
    rw [e1, hLd0.2, zpow_zero, mul_one, hPv]
    congr 1
    apply Finset.prod_congr rfl
    intro W hW
    rw [(hat W hW).2.1, (hSy W hW).1]
  have ht0 : Φ₁.t (rp x) ≠ 0 := PadicSections.G.UniformizerValuationBounds.unif_ne (V := rp x) (Φ₁.ht (rp x))
  have hrdf : rd f = rd ⟨h₁, hh₁u⟩ * Φ₁.t (rp x) ^ (∑ W ∈ S, Z W) := by
    show rd (_ * _) = _
    rw [map_mul, hprodR, zpow_finset_sum_of_ne_zero _ ht0]
    congr 1
    apply Finset.prod_congr rfl; intro W hW; rw [(hSy W hW).1]
  have hsplit := mapDomain_apply_eq_add_sum_fibre rp Z x
  rw [← hSdef] at hsplit
  have hmL := (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hmemL) (rp x) _ (Φ₁.ht (rp x))
  have hLdR := hLd p K k Ω hp hU C hC (rp x) (Φ₁.t (rp x)) (rd ⟨h₁, hh₁u⟩)
    (Φ₁.t (rp x) ^ (∑ W ∈ S, Z W)) (Finsupp.mapDomain rp Z (rp x)) (-(∑ W ∈ S, Z W))
    (Φ₁.ht (rp x)) hmL (by rw [neg_neg, map_zpow₀])
  have hLdT := hLd p K k Ω hp hU C hC (rp x) (Φ₁.t (rp x)) (Φ₁.t (rp x) ^ (∑ W ∈ S, Z W)) 1
    (-(∑ W ∈ S, Z W)) 0 (Φ₁.ht (rp x)) (by rw [neg_neg, map_zpow₀])
    (by rw [map_one, neg_zero, zpow_zero])
  have hcm : C.cf (rp x) (Φ₁.t (rp x)) (-(∑ W ∈ S, Z W)) (Φ₁.t (rp x) ^ (∑ W ∈ S, Z W)) = 1 := by
    rw [hLdT.2, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero, C.placeValue_one_eq_one hF hΩ]
  have hE : Z x = Finsupp.mapDomain rp Z (rp x) + -(∑ W ∈ S, Z W) := by rw [hsplit]; ring
  have eR : C.cf (rp x) (Φ₁.t (rp x)) (Z x) (rd f) =
      C.cf (rp x) (Φ₁.t (rp x)) (Finsupp.mapDomain rp Z (rp x)) (rd ⟨h₁, hh₁u⟩) := by
    rw [hrdf, hE, hLdR.1, hcm, mul_one]
  rw [eL, eR] at hto
  exact hto

end PadicSections.G.ThetaVarieties
