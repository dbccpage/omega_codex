import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.QuadraticFunctions
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.QuadraticCocycle
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.GaloisInvariance

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

theorem theta_net_product_mem (hJ0 : J0) (hJa : CurveWithFormFirstStatement) (hJ2 : J2) (hJL : CurveWithFormSecondStatement) {p : ℕ} {K k Ω : Type} [Field K]
    [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC0 : C.IsCurveModel) (T : ThetaVarietyData K Ω) (Φ : C.Frm)
    (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (hTh : Cv.IsThetaDeterminant Φ d)
    (hϑ : ∀ X, T.ϑ X = ((Additive.toMul (η (i X)) : Ωˣ) : Ω) * d (C.κ + (i X : C.Dv)))
    (L'' : IntermediateField K Ω) (r : ℕ) (X : Fin r → T.M) (y : Fin r → ↥(B.Prin Ω C.F))
    (hy'' : ∀ j, ∀ V ∈ ((i (X j) : C.Dv) + (y j : C.Dv)).support, C.IsRationalPointOver L'' V)
    (hκ'' : ∀ V ∈ C.κ.support, C.IsRationalPointOver L'' V) (hinf : C.IsRationalPointOver L'' C.inf)
    (ν : (Fin r → ℤ) →₀ ℤ) (hν : K2 ν) (h0 : ∀ v ∈ ν.support, T.ϑ (T.intLinearCombination v X) ≠ 0) :
    (ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n) ∈ L'' := by
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hFun, -, -, -, -, -, -, -, -, hκdeg, -⟩ := id hC0
  have hPD := principal_le_degreeZero₂ (Ω := Ω) (F := C.F) hFun
  let ι : ↥(B.Prin Ω C.F) →+ ↥(B.DegreeZeroDivisors Ω C.F) := AddSubgroup.inclusion hPD
  obtain ⟨c, χ, hc, -⟩ := hJ2 p K k Ω hp hU C hC0 Φ d hTh
  by_cases hν0 : ν = 0
  · subst hν0; simp only [Finsupp.prod_zero_index]; exact one_mem L''
  obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hν0
  let vd : (Fin r → ℤ) →+ T.M :=
    { toFun := fun v => T.intLinearCombination v X
      map_zero' := by simp [ThetaVarietyData.intLinearCombination]
      map_add' := by intro u w; simp [ThetaVarietyData.intLinearCombination, add_smul, Finset.sum_add_distrib] }
  let Dh : (Fin r → ℤ) →+ ↥(B.DegreeZeroDivisors Ω C.F) := (i : T.M →+ ↥(B.DegreeZeroDivisors Ω C.F)).comp vd
  let Yh : (Fin r → ℤ) →+ ↥(B.Prin Ω C.F) :=
    { toFun := fun v => ∑ j, v j • y j
      map_zero' := by simp
      map_add' := by intro u w; simp [add_smul, Finset.sum_add_distrib] }
  let E : (Fin r → ℤ) →+ C.Dv := (B.DegreeZeroDivisors Ω C.F).subtype.comp Dh + (B.Prin Ω C.F).subtype.comp Yh
  have hE : ∀ v, E v = (i (T.intLinearCombination v X) : C.Dv) + (Yh v : C.Dv) := fun v => rfl
  have hEdeg : ∀ v, (C.κ + E v).deg = (C.g : ℤ) - 1 := by
    intro v
    have hm : E v ∈ B.DegreeZeroDivisors Ω C.F := by
      rw [hE]; exact add_mem (i (T.intLinearCombination v X)).2 (hPD (Yh v).2)
    have h1 : B.HDiv.deg (E v) = 0 := AddMonoidHom.mem_ker.mp hm
    have h2 := (B.degHom Ω C.F).map_add C.κ (E v)
    change B.HDiv.deg (C.κ + _) = B.HDiv.deg C.κ + B.HDiv.deg _ at h2
    rw [h2, h1, hκdeg, add_zero]
  have hEsum : ∀ v, E v = ∑ j, v j • ((i (X j) : C.Dv) + (y j : C.Dv)) := by
    intro v
    rw [hE]
    simp [Yh, ThetaVarietyData.intLinearCombination, map_sum, map_zsmul, smul_add, Finset.sum_add_distrib]
  have hsupp : ∀ v, ∀ V ∈ (C.κ + E v).support, C.IsRationalPointOver L'' V := by
    intro v V hV
    rcases Finset.mem_union.mp (Finsupp.support_add hV) with h | h
    · exact hκ'' V h
    · rw [hEsum] at h
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h)
      exact hy'' j V (Finsupp.support_smul hj)
  have h00 : d (C.κ + (i (T.intLinearCombination v₀ X) : C.Dv)) ≠ 0 := by
    have := h0 v₀ hv₀
    rw [hϑ] at this
    exact right_ne_zero_of_mul this
  have hdE : ∀ v, d (C.κ + E v) = (c (Yh v) : Ω) * ((Additive.toMul (χ (Yh v) (i (T.intLinearCombination v X))) : Ωˣ) : Ω) *
      d (C.κ + (i (T.intLinearCombination v X) : C.Dv)) := by
    intro v
    rw [hE, ← add_assoc]
    exact hc (i (T.intLinearCombination v X)) (Yh v)
  have hℓ : C.ℓ (C.κ + E v₀) = 0 := by
    obtain ⟨d₀, hTh₀, hd₀⟩ := hJ0 p K k Ω hp hU C hC0 Φ
    obtain ⟨Q₀, -, hQ₀⟩ := hJa p K k Ω hp hU C hC0 Φ Φ d₀ d hTh₀ hTh
    have hne : d (C.κ + E v₀) ≠ 0 := by
      rw [hdE]
      exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) h00
    have hne0 : d₀ (C.κ + E v₀) ≠ 0 := by
      intro h; apply hne; rw [hQ₀ _ (hEdeg v₀), h, mul_zero]
    by_contra hl
    exact hne0 ((hd₀ _ (hEdeg v₀)).mpr hl)
  let tt : C.CurvePlace₂ → C.F := fun V => if h : C.IsRationalPointOver L'' V then Classical.choose h.1 else Φ.t V
  have htt : ∀ V, B.IsUnif V (tt V) := by
    intro V
    by_cases h : C.IsRationalPointOver L'' V
    · simp only [tt, dif_pos h]; exact (Classical.choose_spec h.1).2
    · simp only [tt, dif_neg h]; exact Φ.ht V
  have httL : ∀ V, C.IsRationalPointOver L'' V → tt V ∈ C.FunctionSubfieldOver L'' := by
    intro V h
    simp only [tt, dif_pos h]; exact (Classical.choose_spec h.1).1
  let Φ' : C.Frm :=
    { t := tt, ht := htt, lt := Φ.lt, strictTotalOrder := Φ.strictTotalOrder, D₀ := C.κ + E v₀, hdeg := hEdeg v₀, hℓ := hℓ }
  obtain ⟨d', hTh', -⟩ := hJ0 p K k Ω hp hU C hC0 Φ'
  obtain ⟨Q', hQ', hQ'v⟩ := hJa p K k Ω hp hU C hC0 Φ Φ' d d' hTh hTh'
  have hmem : ∀ v, d' (C.κ + E v) ∈ L'' := by
    intro v
    refine hJL p K k Ω hp hU C hC0 Φ' d' L'' (C.κ + E v) hTh' (hEdeg v) ?_ (httL _ hinf)
    intro V hV
    have hpt : C.IsRationalPointOver L'' V := by
      rcases Finset.mem_union.mp hV with h | h
      · exact hsupp v V h
      · exact hsupp v₀ V h
    exact ⟨hpt, httL V hpt⟩
  let R : (Fin r → ℤ) → Ωˣ := fun v =>
    Additive.toMul (η (Dh v)) *
      (Q' (C.κ + E v) * c (Yh v) * Additive.toMul (χ (Yh v) (Dh v)))⁻¹
  have hstep : ∀ v, T.ϑ (T.intLinearCombination v X) = d' (C.κ + E v) * (R v : Ω) := by
    intro v
    rw [hQ'v _ (hEdeg v), hdE, hϑ]
    simp only [R, Units.val_mul, Units.val_inv_eq_inv_val]
    change _ = _ * (_ * (_ * _ * ((Additive.toMul (χ (Yh v) (i (T.intLinearCombination v X))) : Ωˣ) : Ω))⁻¹)
    have h1 : ((Q' (C.κ + E v) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    have h2 : ((c (Yh v) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    have h3 : ((Additive.toMul (χ (Yh v) (i (T.intLinearCombination v X))) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    field_simp
    exact mul_comm _ _
  have hcc : ∀ (Z : ↥(B.DegreeZeroDivisors Ω C.F)) (w : ↥(B.Prin Ω C.F)),
      d (C.κ + ((Z + ι w : ↥(B.DegreeZeroDivisors Ω C.F)) : C.Dv)) =
        (c w : Ω) * ((Additive.toMul (χ w Z) : Ωˣ) : Ω) * d (C.κ + (Z : C.Dv)) := by
    intro Z w
    have := hc Z w
    rw [add_assoc] at this
    exact this
  have hcoc := quasiPeriodicity_factor_add ι (fun Z => d (C.κ + (Z : C.Dv))) c χ hcc (i (T.intLinearCombination v₀ X)) h00
  have q1 : IsQuadraticUnitsFunction fun v => Additive.toMul (η (Dh v)) := isQuadraticUnitsFunction_addMonoidHom (η.comp Dh)
  have q2 : IsQuadraticUnitsFunction fun v => Q' (C.κ + E v) := isQuadraticUnitsFunction_comp_affine hQ' E C.κ
  have q3 : IsQuadraticUnitsFunction fun v => c (Yh v) := by
    refine isQuadraticUnitsFunction_of_polarization _ (fun u w => Additive.toMul (χ (Yh w) (ι (Yh u)))) ?_ ?_
    · intro u u' w; simp only [map_add, toMul_add]
    · intro u w; rw [map_add]; exact hcoc (Yh u) (Yh w)
  have q4 : IsQuadraticUnitsFunction fun v => Additive.toMul (χ (Yh v) (Dh v)) := by
    refine isQuadraticUnitsFunction_of_polarization _ (fun u w => Additive.toMul (χ (Yh u) (Dh w)) *
      Additive.toMul (χ (Yh w) (Dh u))) ?_ ?_
    · intro u u' w
      simp only [map_add, AddMonoidHom.add_apply, toMul_add]
      ac_rfl
    · intro u w
      simp only [map_add, AddMonoidHom.add_apply, toMul_add]
      ac_rfl
  have hR : IsQuadraticUnitsFunction R := isQuadraticUnitsFunction_mul q1 (isQuadraticUnitsFunction_inv (isQuadraticUnitsFunction_mul (isQuadraticUnitsFunction_mul q2 q3) q4))
  have hq := quadraticProductRelation_holds Ω r R hR ν hν
  have hq' : (ν.prod fun v n => (R v : Ω) ^ n) = 1 := by
    have := congrArg (fun u : Ωˣ => (u : Ω)) hq
    simpa only [Finsupp.prod, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_one] using this
  have hsplit : (ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n) =
      (ν.prod fun v n => d' (C.κ + E v) ^ n) * ν.prod fun v n => (R v : Ω) ^ n := by
    rw [← Finsupp.prod_mul]
    simp only [hstep, mul_zpow]
  rw [hsplit, hq', mul_one]
  exact prod_mem fun v _ => zpow_mem (hmem v) _

end PadicSections.G.ThetaVarieties
