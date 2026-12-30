import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem qd_of_map_add {M Ω : Type} [AddCommGroup M] [Field Ω] (f : M → Ωˣ)
    (hf : ∀ x y, f (x + y) = f x * f y) : IsQuadraticUnitsFunction f := by
  intro x a b c
  simp only [hf]
  ac_rfl

theorem qd_comp_affine {M N Ω : Type} [AddCommGroup M] [AddCommGroup N] [Field Ω]
    (Q : N → Ωˣ) (hQ : IsQuadraticUnitsFunction Q) (φ : M →+ N) (c₀ : N) : IsQuadraticUnitsFunction (fun v => Q (c₀ + φ v)) := by
  intro x a b c
  have e := hQ (c₀ + φ x) (φ a) (φ b) (φ c)
  simp only [map_add]
  have e1 : c₀ + (φ x + φ a + φ b + φ c) = c₀ + φ x + φ a + φ b + φ c := by abel
  have e2 : c₀ + (φ x + φ a) = c₀ + φ x + φ a := by abel
  have e3 : c₀ + (φ x + φ b) = c₀ + φ x + φ b := by abel
  have e4 : c₀ + (φ x + φ c) = c₀ + φ x + φ c := by abel
  have e5 : c₀ + (φ x + φ a + φ b) = c₀ + φ x + φ a + φ b := by abel
  have e6 : c₀ + (φ x + φ a + φ c) = c₀ + φ x + φ a + φ c := by abel
  have e7 : c₀ + (φ x + φ b + φ c) = c₀ + φ x + φ b + φ c := by abel
  rw [e1, e2, e3, e4, e5, e6, e7]
  exact e

def LatticeCombinationHom {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {r : ℕ}
    (X : Fin r → T.M) : (Fin r → ℤ) →+ T.M where
  toFun v := T.intLinearCombination v X
  map_zero' := by simp [ThetaVarietyData.intLinearCombination]
  map_add' v w := by simp [ThetaVarietyData.intLinearCombination, add_smul, Finset.sum_add_distrib]

theorem intLinearCombination_reduction {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {r : ℕ}
    (X : Fin r → T.M) (s : Sp Ω) (v : Fin r → ℤ) :
    T.intLinearCombination v (fun j => T.red s (X j)) = T.red s (T.intLinearCombination v X) := by
  simp [ThetaVarietyData.intLinearCombination, map_sum, map_zsmul]

theorem rationalPlace_of_rationalPlace_bot (hPv : PlaceDivisorSecondStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) (h : C.IsRationalPointOver ⊥ V) :
    C.IsRationalPointOver (k0 K k Ω) V := by
  have h1 := (hPv p K k Ω hp hU C hC ⊥ V).1 h
  exact (hPv p K k Ω hp hU C hC (k0 K k Ω) V).2 (fun f hf hfV => (bot_le : (⊥ : IntermediateField K Ω) ≤ k0 K k Ω) (h1 f hf hfV))

theorem jacobianThetaSpecialization_of_thetaSpecialization (hJ7c : J7c) (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) : J7b := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hCM T hJ r X s hOv
  have hC := hCM.1
  have : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Φ, d, η, i, hFr, hTh, hEv, hϑ, hΛ, hσ, hfl, hred⟩ := hJ
  obtain ⟨u, rd, rp, hRj, hi⟩ := hred s hOv
  obtain ⟨Q₀, Q₀', hQ₀, hQ₀', hto⟩ := hJ7c p K k Ω hp hU C hC Φ d s u rd rp hFr hTh hOv hRj
  have hfix := reduction_place_eq_self_of_rational hGn hPv p K k Ω hp hU C hC s u rd rp hOv hRj
  have hκ : Finsupp.mapDomain rp C.κ = C.κ := mapDomain_divisor_eq_self rp _ (fun V hV =>
    hfix V (rationalPlace_of_rationalPlace_bot hPv p K k Ω hp hU C hC V (hC.2.2.2.2.2.2.2.2.1 V hV)))
  let φ : (Fin r → ℤ) →+ C.Dv :=
    (B.DegreeZeroDivisors Ω C.F).subtype.comp (i.toAddMonoidHom.comp (LatticeCombinationHom T X))
  let φ' : (Fin r → ℤ) →+ C.Dv :=
    (B.DegreeZeroDivisors Ω C.F).subtype.comp (i.toAddMonoidHom.comp (LatticeCombinationHom T (fun j => T.red s (X j))))
  let ηu : (Fin r → ℤ) → Ωˣ := fun v => Additive.toMul (η (i (T.intLinearCombination v X)))
  let ηu' : (Fin r → ℤ) → Ωˣ := fun v => Additive.toMul (η (i (T.intLinearCombination v fun j => T.red s (X j))))
  have hηu : ∀ v w, ηu (v + w) = ηu v * ηu w := fun v w => by
    show Additive.toMul (η (i (LatticeCombinationHom T X (v + w)))) = _
    rw [map_add, map_add, map_add, toMul_add]; rfl
  have hηu' : ∀ v w, ηu' (v + w) = ηu' v * ηu' w := fun v w => by
    show Additive.toMul (η (i (LatticeCombinationHom T (fun j => T.red s (X j)) (v + w)))) = _
    rw [map_add, map_add, map_add, toMul_add]; rfl
  refine ⟨fun v => ηu v * Q₀ (C.κ + φ v), fun v => ηu' v * Q₀' (C.κ + φ' v),
    qd_mul₂ (qd_of_map_add ηu hηu) (qd_comp_affine Q₀ hQ₀ φ C.κ),
    qd_mul₂ (qd_of_map_add ηu' hηu') (qd_comp_affine Q₀' hQ₀' φ' C.κ), fun v => ?_⟩
  have hφ' : φ' v = Finsupp.mapDomain rp (φ v) := by
    show ((i (T.intLinearCombination v fun j => T.red s (X j)) : ↥(B.DegreeZeroDivisors Ω C.F)) : C.Dv) = _
    rw [intLinearCombination_reduction, hi]; rfl
  have hD : Finsupp.mapDomain rp (C.κ + φ v) = C.κ + φ' v := by
    rw [Finsupp.mapDomain_add, hκ, hφ']
  have hdeg : (C.κ + φ v).deg = (C.g : ℤ) - 1 := by
    rw [DivisorDegreeRank.divisor_deg_add₁₁, hC.2.2.2.2.2.2.2.2.2.1]
    have h0 : (φ v) ∈ B.DegreeZeroDivisors Ω C.F := (i (T.intLinearCombination v X)).2
    have h0' : B.HDiv.deg (φ v) = 0 := h0
    rw [h0', add_zero]
  have t := hto _ hdeg
  rw [hD] at t
  have e1 : T.ϑ (T.intLinearCombination v X) / ((ηu v * Q₀ (C.κ + φ v) : Ωˣ) : Ω) = d (C.κ + φ v) / (Q₀ (C.κ + φ v) : Ω) := by
    rw [hϑ, Units.val_mul]
    have : ((ηu v : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    field_simp
    rfl
  have e2 : T.ϑ (T.intLinearCombination v fun j => T.red s (X j)) / ((ηu' v * Q₀' (C.κ + φ' v) : Ωˣ) : Ω) =
      d (C.κ + φ' v) / (Q₀' (C.κ + φ' v) : Ω) := by
    rw [hϑ, Units.val_mul]
    have : ((ηu' v : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
    field_simp
    rfl
  rw [e1, e2]
  exact t

end PadicSections.G.ThetaVarieties
