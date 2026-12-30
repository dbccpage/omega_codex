import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Data

noncomputable section

open Classical

namespace PadicSections.G.JacobianGoodData

open PadicSections.G.ThetaVarieties PadicSections.G.JacobianThetaData

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

structure Good (p : ℕ) (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {C : Cv K Ω} (D : Dat C) : Prop where
  hp : p.Prime
  hU : IsUniversalDomain p K k Ω
  md : C.IsCurveModelWithThetaCharacteristic
  fr : ∃ Φ : C.Frm, C.IsRationalFrame (k0 K k Ω) Φ ∧ Cv.IsThetaDeterminant Φ D.d
  j0 : ∀ E : C.Dv, E.deg = (C.g : ℤ) - 1 → (D.d E = 0 ↔ C.ℓ E ≠ 0)
  ev : C.EvC D.d D.η
  j2 : ∀ (X : ↥(B.DegreeZeroDivisors Ω C.F)) (y : ↥(B.Prin Ω C.F)),
    D.d (C.κ + (X : C.Dv) + (y : C.Dv)) =
      ((D.c y : Ωˣ) : Ω) * ((Additive.toMul (D.χ y X) : Ωˣ) : Ω) * D.d (C.κ + (X : C.Dv))
  rj : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∃ (u : ValuationSubring C.F) (rd : u →+* C.F),
    C.IsCurveReductionAlong (k0 K k Ω) s u rd (D.rp s)

theorem exists_good {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModelWithThetaCharacteristic)
    (hFr : Fr) (hJ0 : J0) (hEv : GaloisActionSecondClause) (hJ2 : J2) (hJR : CurveWithFormFifthStatement) (hAc : PlaceDivisorThirdStatement) :
    ∃ D : Dat C, Good p k D := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨Φ, hΦ⟩ := hFr p K k Ω hp hU C hC.1
  obtain ⟨d, hd, hd0⟩ := hJ0 p K k Ω hp hU C hC.1 Φ
  obtain ⟨η, hη⟩ := hEv p K k Ω hp hU C hC Φ d hΦ hd
  obtain ⟨c, χ, hc, -⟩ := hJ2 p K k Ω hp hU C hC.1 Φ d hd
  have hA := hAc p K k Ω hp hU C hC.1
  let rp : Sp Ω → C.CurvePlace₂ → C.CurvePlace₂ := fun s =>
    if h : s.IsSpecializationOver (k0 K k Ω) then (hJR p K k Ω hp hU C hC.1 s h).choose_spec.choose_spec.choose
    else id
  let D : Dat C :=
    { act := fun σ X hX => by
        rw [B.DegreeZeroDivisors, AddMonoidHom.mem_ker] at hX ⊢
        exact ((hA.2.2 σ).1 X).1.trans hX
      one := hA.1
      mul := hA.2.1
      rp := rp
      rpd := fun s X hX => by
        rw [B.DegreeZeroDivisors, AddMonoidHom.mem_ker] at hX ⊢
        exact (deg_map C hC.1.1 (rp s) X).trans hX
      η := η
      d := d
      c := c
      χ := χ }
  refine ⟨D, hp, hU, hC, ⟨Φ, hΦ, hd⟩, hd0, hη, hc, fun s hs => ?_⟩
  have e : D.rp s = (hJR p K k Ω hp hU C hC.1 s hs).choose_spec.choose_spec.choose := by
    show rp s = _
    simp only [rp, dif_pos hs]
  rw [e]
  exact ⟨_, _, (hJR p K k Ω hp hU C hC.1 s hs).choose_spec.choose_spec.choose_spec⟩


variable {p : ℕ} {C : Cv K Ω} {D : Dat C}

theorem isJ (h : Good p k D) : C.IsJacobianOf (k0 K k Ω) (mkT D) := by
  obtain ⟨Φ, hΦ, hd⟩ := h.fr
  refine ⟨Φ, D.d, D.η, AddEquiv.refl _, hΦ, hd, h.ev, fun X => rfl, fun X => Iff.rfl,
    fun σ X => rfl, fun X => rfl, fun s hs => ?_⟩
  obtain ⟨u, rd, hr⟩ := h.rj s hs
  exact ⟨u, rd, D.rp s, hr, fun X => rfl⟩

theorem o1 (h : Good p k D) : ∀ X (y : (mkT D).Λ),
    (mkT D).ϑ (X + y) = (mkT D).c y * (mkT D).χv y X * (mkT D).ϑ X := by
  intro X y
  have e : D.d (C.κ + vv D X + vv D (y : (mkT D).M)) = ((D.c (iota y) : Ωˣ) : Ω) *
      ((Additive.toMul (D.χ (iota y) X) : Ωˣ) : Ω) * D.d (C.κ + vv D X) := h.j2 X (iota y)
  show ((Additive.toMul (D.η (X + (y : (mkT D).M))) : Ωˣ) : Ω) * D.d (C.κ + vv D (X + (y : (mkT D).M))) =
    ((D.c (iota y) * Additive.toMul (D.η (y : (mkT D).M)) : Ωˣ) : Ω) * ((Additive.toMul (D.χ (iota y) X) : Ωˣ) : Ω) *
      (((Additive.toMul (D.η X) : Ωˣ) : Ω) * D.d (C.κ + vv D X))
  have hη : D.η (X + (y : (mkT D).M)) = D.η X + D.η (y : (mkT D).M) := map_add D.η X y
  rw [underlyingDivisor_add, ← add_assoc, e, hη, toMul_add, Units.val_mul, Units.val_mul]
  ring

theorem o2_of (T : ThetaVarietyData K Ω) (h1 : ∀ X (y : T.Λ), T.ϑ (X + y) = T.c y * T.χv y X * T.ϑ X)
    (X₀ : T.M) (h0 : T.ϑ X₀ ≠ 0) :
    ∀ y y' : T.Λ, T.χ y y' = T.χ y' y ∧ T.c (y + y') = T.c y * T.c y' * Additive.toMul (T.χ y y') := by
  have key : ∀ y y' : T.Λ, ((T.c (y + y') : Ωˣ) : Ω) = T.c y * T.c y' * T.χv y y' := by
    intro y y'
    have e1 := h1 X₀ (y + y')
    have e2 : X₀ + ((y + y' : T.Λ) : T.M) = (X₀ + y') + y := by
      simp only [AddSubgroup.coe_add]; abel
    rw [e2, h1 (X₀ + y') y, h1 X₀ y'] at e1
    have hχ1 : T.χv y (X₀ + y') = T.χv y X₀ * T.χv y y' := by
      simp [ThetaVarietyData.χv, map_add, toMul_add]
    have hχ2 : T.χv (y + y') X₀ = T.χv y X₀ * T.χv y' X₀ := by
      simp [ThetaVarietyData.χv, map_add, AddMonoidHom.add_apply, toMul_add]
    rw [hχ1, hχ2] at e1
    have hu1 : T.χv y X₀ ≠ 0 := Units.ne_zero _
    have hu2 : T.χv y' X₀ ≠ 0 := Units.ne_zero _
    have : (((T.c (y + y') : Ωˣ) : Ω) - T.c y * T.c y' * T.χv y y') *
        (T.χv y X₀ * T.χv y' X₀ * T.ϑ X₀) = 0 := by
      linear_combination -e1
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (mul_ne_zero (mul_ne_zero hu1 hu2) h0)
  intro y y'
  have hc : T.c (y + y') = T.c y * T.c y' * Additive.toMul (T.χ y y') := Units.ext (by
    rw [key]; simp [ThetaVarietyData.χv])
  refine ⟨?_, hc⟩
  have e := key y y'
  rw [add_comm, key y' y] at e
  have hcy : ((T.c y : Ωˣ) : Ω) * T.c y' ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have : T.χv y y' = T.χv y' y := by
    have : ((T.c y : Ωˣ) : Ω) * T.c y' * (T.χv y y' - T.χv y' y) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hcy
    · exact (sub_eq_zero.1 h)
  have := Units.ext this
  simpa [ThetaVarietyData.χv] using this

theorem o3 (h : Good p k D) : ∃ ε : ℤˣ, ∀ X, (mkT D).ϑ (-X) = ((ε : ℤ) : Ω) * (mkT D).ϑ X := by
  obtain ⟨ε, -, hε⟩ := h.ev
  refine ⟨ε, fun X => ?_⟩
  show ((Additive.toMul (D.η (-X)) : Ωˣ) : Ω) * D.d (C.κ + vv D (-X)) =
    ((ε : ℤ) : Ω) * (((Additive.toMul (D.η X) : Ωˣ) : Ω) * D.d (C.κ + vv D X))
  rw [underlyingDivisor_neg, ← sub_eq_add_neg, ← mul_assoc]
  exact hε X

end PadicSections.G.JacobianGoodData
