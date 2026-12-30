import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.Vanishing
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.LatticeProducts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.QuadraticFunctions
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.QuadraticCocycle
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

theorem principal_le_degreeZero₂ {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : B.IsFunField Ω F) : B.Prin Ω F ≤ B.DegreeZeroDivisors Ω F := fun D hD =>
  AddMonoidHom.mem_ker.mpr (PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions Ω F hF D hD)

theorem netProductsFixed_of (hJ2 : J2) (hJ4 : J4) (hJ5 : J5) (hAc : PlaceDivisorThirdStatement) : NetProductsFixed := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hT r X ν hν h0 σ hσ
  have : IsAlgClosed Ω := hU.2.2.1
  have hC0 : C.IsCurveModel := hC.1
  obtain ⟨hFun, -, -, -, -, -, -, -, hκpt, hκdeg, -⟩ := hC.1
  obtain ⟨Φ, d, η, i, -, hTh, -, hϑ, -, hgs, hfl, -⟩ := hT
  obtain ⟨c, χ, hc, -⟩ := hJ2 p K k Ω hp hU C hC0 Φ d hTh
  obtain ⟨Qσ, hQσ, hQσv⟩ := hJ4 p K k Ω hp hU C hC0 Φ d hTh σ
  have hPD := principal_le_degreeZero₂ (Ω := Ω) (F := C.F) hFun
  let ι : ↥(B.Prin Ω C.F) →+ ↥(B.DegreeZeroDivisors Ω C.F) := AddSubgroup.inclusion hPD
  have hgs_add : ∀ A A' : C.Dv, C.gs σ (A + A') = C.gs σ A + C.gs σ A' := by
    intro A A'; unfold Cv.gs; exact map_add _ A A'
  have hκ : C.gs σ C.κ = C.κ := by
    unfold Cv.gs B.HDiv.push
    rw [Finsupp.mapDomain.addMonoidHom_apply]
    conv_rhs => rw [← Finsupp.mapDomain_id (v := C.κ)]
    apply Finsupp.mapDomain_congr
    intro V hV
    exact ((hAc p K k Ω hp hU C hC0).2.2 σ).2.2 ⊥ V (hκpt V hV) (fun c hc' => by
      obtain ⟨c', rfl⟩ := IntermediateField.mem_bot.mp hc'
      exact σ.commutes c')
  have hy : ∀ j, C.gs σ (i (X j) : C.Dv) - (i (X j) : C.Dv) ∈ B.Prin Ω C.F := by
    intro j
    have h5 := hJ5 p K k Ω hp hU C hC0 ⊥ (i (X j)) (i (X j)) (i (X j)).2 (i (X j)).2
    refine (h5.2.2.2.1 σ).2 ?_
    intro a ha
    apply hσ a
    rw [← hfl (X j)] at ha
    exact (le_iSup (fun j => T.fl (X j)) j) ha
  let y : Fin r → ↥(B.Prin Ω C.F) := fun j => ⟨_, hy j⟩
  let Yf : (Fin r → ℤ) → ↥(B.Prin Ω C.F) := fun v => ∑ j, v j • y j
  let vd : (Fin r → ℤ) →+ T.M :=
    { toFun := fun v => T.intLinearCombination v X
      map_zero' := by simp [ThetaVarietyData.intLinearCombination]
      map_add' := by intro u w; simp [ThetaVarietyData.intLinearCombination, add_smul, Finset.sum_add_distrib] }
  let Dh : (Fin r → ℤ) →+ ↥(B.DegreeZeroDivisors Ω C.F) := (i : T.M →+ ↥(B.DegreeZeroDivisors Ω C.F)).comp vd
  have hDh : ∀ v, Dh v = i (T.intLinearCombination v X) := fun v => rfl
  have hYadd : ∀ u w, Yf (u + w) = Yf u + Yf w := by
    intro u w; simp [Yf, add_smul, Finset.sum_add_distrib]
  have hgsD : ∀ v, C.gs σ (i (T.intLinearCombination v X) : C.Dv) = (i (T.intLinearCombination v X) : C.Dv) + (Yf v : C.Dv) := by
    intro v
    have e1 : (i (T.intLinearCombination v X) : C.Dv) = ∑ j, v j • (i (X j) : C.Dv) := by
      simp [ThetaVarietyData.intLinearCombination, map_sum, map_zsmul]
    have e2 : (Yf v : C.Dv) = ∑ j, v j • (C.gs σ (i (X j) : C.Dv) - (i (X j) : C.Dv)) := by
      simp [Yf, y]
    rw [e1, e2]
    unfold Cv.gs
    simp [map_sum, map_zsmul, smul_sub, Finset.sum_sub_distrib]
  let σm : Ω →* Ω := σ.toAlgHom.toRingHom.toMonoidHom
  let R : (Fin r → ℤ) → Ωˣ := fun v =>
    (Additive.toMul (η (Dh v)))⁻¹ * Units.map σm (Additive.toMul (η (Dh v))) * c (Yf v) *
      Additive.toMul (χ (Yf v) (Dh v)) * (Qσ (C.κ + (Dh v : C.Dv)))⁻¹
  have hdeg : ∀ v, (C.κ + (i (T.intLinearCombination v X) : C.Dv)).deg = (C.g : ℤ) - 1 := by
    intro v
    have h1 : B.HDiv.deg (i (T.intLinearCombination v X) : C.Dv) = 0 := AddMonoidHom.mem_ker.mp (i (T.intLinearCombination v X)).2
    have h2 := (B.degHom Ω C.F).map_add C.κ (i (T.intLinearCombination v X) : C.Dv)
    change B.HDiv.deg (C.κ + _) = B.HDiv.deg C.κ + B.HDiv.deg _ at h2
    rw [h2, h1, hκdeg, add_zero]
  have hstep : ∀ v, σ (T.ϑ (T.intLinearCombination v X)) = T.ϑ (T.intLinearCombination v X) * (R v : Ω) := by
    intro v
    have e4 := hQσv (C.κ + (i (T.intLinearCombination v X) : C.Dv)) (hdeg v)
    have e2 := hc (i (T.intLinearCombination v X)) (Yf v)
    rw [hgs_add, hκ, hgsD, ← add_assoc, e2] at e4
    have hQ0 : ((Qσ (C.κ + (i (T.intLinearCombination v X) : C.Dv)) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    have hη0 : ((Additive.toMul (η (i (T.intLinearCombination v X))) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    have hσd : σ (d (C.κ + (i (T.intLinearCombination v X) : C.Dv))) =
        ((Qσ (C.κ + (i (T.intLinearCombination v X) : C.Dv)) : Ωˣ) : Ω)⁻¹ *
          ((c (Yf v) : Ω) * ((Additive.toMul (χ (Yf v) (i (T.intLinearCombination v X))) : Ωˣ) : Ω) *
            d (C.κ + (i (T.intLinearCombination v X) : C.Dv))) := by
      rw [e4]; field_simp
    rw [hϑ, map_mul, hσd]
    simp only [R, hDh, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
    change _ = _ * _ * (_ * σ _ * _ * _ * _)
    field_simp
  by_cases hν0 : ν = 0
  · subst hν0; simp [Finsupp.prod_zero_index]
  obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hν0
  have h00 : d (C.κ + (i (T.intLinearCombination v₀ X) : C.Dv)) ≠ 0 := by
    have := h0 v₀ hv₀
    rw [hϑ] at this
    exact right_ne_zero_of_mul this
  have hcc : ∀ (Z : ↥(B.DegreeZeroDivisors Ω C.F)) (w : ↥(B.Prin Ω C.F)),
      d (C.κ + ((Z + ι w : ↥(B.DegreeZeroDivisors Ω C.F)) : C.Dv)) =
        (c w : Ω) * ((Additive.toMul (χ w Z) : Ωˣ) : Ω) * d (C.κ + (Z : C.Dv)) := by
    intro Z w
    have := hc Z w
    rw [add_assoc] at this
    exact this
  have hcoc := quasiPeriodicity_factor_add ι (fun Z => d (C.κ + (Z : C.Dv))) c χ hcc (i (T.intLinearCombination v₀ X)) h00
  have hDominant_add : ∀ u w, Dh (u + w) = Dh u + Dh w := fun u w => map_add Dh u w
  have q1 : IsQuadraticUnitsFunction fun v => (Additive.toMul (η (Dh v)))⁻¹ :=
    isQuadraticUnitsFunction_inv (isQuadraticUnitsFunction_addMonoidHom (η.comp Dh))
  have q2 : IsQuadraticUnitsFunction fun v => Units.map σm (Additive.toMul (η (Dh v))) :=
    isQuadraticUnitsFunction_units_map (isQuadraticUnitsFunction_addMonoidHom (η.comp Dh)) σm
  have q3 : IsQuadraticUnitsFunction fun v => c (Yf v) := by
    refine isQuadraticUnitsFunction_of_polarization _ (fun u w => Additive.toMul (χ (Yf w) (ι (Yf u)))) ?_ ?_
    · intro u u' w; simp only [hYadd, map_add, toMul_add]
    · intro u w; rw [hYadd]; exact hcoc (Yf u) (Yf w)
  have q4 : IsQuadraticUnitsFunction fun v => Additive.toMul (χ (Yf v) (Dh v)) := by
    refine isQuadraticUnitsFunction_of_polarization _ (fun u w => Additive.toMul (χ (Yf u) (Dh w)) *
      Additive.toMul (χ (Yf w) (Dh u))) ?_ ?_
    · intro u u' w
      simp only [hYadd, hDominant_add, map_add, AddMonoidHom.add_apply, toMul_add]
      ac_rfl
    · intro u w
      simp only [hYadd, hDominant_add, map_add, AddMonoidHom.add_apply, toMul_add]
      ac_rfl
  have q5 : IsQuadraticUnitsFunction fun v => (Qσ (C.κ + (Dh v : C.Dv)))⁻¹ :=
    isQuadraticUnitsFunction_inv (isQuadraticUnitsFunction_comp_affine hQσ ((B.DegreeZeroDivisors Ω C.F).subtype.comp Dh) C.κ)
  have hR : IsQuadraticUnitsFunction R :=
    isQuadraticUnitsFunction_mul (isQuadraticUnitsFunction_mul (isQuadraticUnitsFunction_mul (isQuadraticUnitsFunction_mul q1 q2) q3) q4) q5
  have hq := quadraticProductRelation_holds Ω r R hR ν hν
  have hq' : (ν.prod fun v n => (R v : Ω) ^ n) = 1 := by
    have := congrArg (fun u : Ωˣ => (u : Ω)) hq
    simpa only [Finsupp.prod, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_one] using this
  calc σ (ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n)
      = ν.prod fun v n => (σ (T.ϑ (T.intLinearCombination v X))) ^ n := by
        simp only [Finsupp.prod, map_prod, map_zpow₀]
    _ = ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n * (R v : Ω) ^ n := by
        simp only [hstep, mul_zpow]
    _ = (ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n) * ν.prod fun v n => (R v : Ω) ^ n :=
        Finsupp.prod_mul
    _ = _ := by rw [hq', mul_one]

end PadicSections.G.ThetaVarieties
