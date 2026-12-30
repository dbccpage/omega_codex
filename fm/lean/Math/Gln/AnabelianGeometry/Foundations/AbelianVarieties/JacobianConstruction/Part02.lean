import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.RationalPoints

noncomputable section

open Classical

namespace PadicSections.G.JacobianQuadraticHom

open PadicSections.G.ThetaVarieties PadicSections.G.JacobianThetaData PadicSections.G.JacobianGoodData PadicSections.G.JacobianAssembly PadicSections.G.JacobianThetaDegree PadicSections.G.JacobianFixedPoints

theorem key4 {G : Type} [CommGroup G] (a b c d a' b' c' d' : G) :
    a * a' * (b * b') * (c * c') * (d * d') = a * b * c * d * (a' * b' * c' * d') := by
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem quadratic_of_map_add_eq_mul {M Ω : Type} [AddCommGroup M] [Field Ω] (f : M → Ωˣ)
    (hf : ∀ x y, f (x + y) = f x * f y) : IsQuadraticUnitsFunction f := by
  intro x a b c
  simp only [hf]
  simp only [mul_assoc, mul_comm, mul_left_comm]

theorem quadratic_units_mul {M Ω : Type} [AddCommGroup M] [Field Ω] {Q Q' : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (hQ' : IsQuadraticUnitsFunction Q') :
    IsQuadraticUnitsFunction fun x => Q x * Q' x := by
  intro x a b c
  show Q _ * Q' _ * (Q _ * Q' _) * (Q _ * Q' _) * (Q _ * Q' _) =
    Q _ * Q' _ * (Q _ * Q' _) * (Q _ * Q' _) * (Q _ * Q' _)
  rw [key4, key4, hQ x a b c, hQ' x a b c]

theorem quadratic_units_inv {M Ω : Type} [AddCommGroup M] [Field Ω] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) :
    IsQuadraticUnitsFunction fun x => (Q x)⁻¹ := by
  intro x a b c
  simp only [← mul_inv, hQ x a b c]

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem quadratic_comp_thetaCharacteristic_add (D : Dat C) (Q0 : C.Dv → Ωˣ) (hQ : IsQuadraticUnitsFunction Q0) :
    IsQuadraticUnitsFunction fun X : (mkT D).M => Q0 (C.κ + vv D X) := by
  intro x a b c
  simp only [underlyingDivisor_add]
  have := hQ (C.κ + vv D x) (vv D a) (vv D b) (vv D c)
  simpa only [add_assoc] using this

theorem η_add (D : Dat C) (x y : (mkT D).M) : D.η (x + y) = D.η x + D.η y := map_add D.η x y

end

theorem s4 : S4 := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL σ
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  obtain ⟨Φ, -, hd⟩ := h.fr
  have H5 := fun (X : (mkT D).M) =>
    hJ5 p K k Ω h.hp h.hU C h.md.1 ⊥ (vv D X) (vv D X) (underlyingDivisor_mem_degreeZero D X) (underlyingDivisor_mem_degreeZero D X)
  obtain ⟨Q0, hQ0, hQe⟩ := hJ4 p K k Ω h.hp h.hU C h.md.1 Φ D.d hd σ
  have hκ : C.gs σ C.κ = C.κ := galois_divisor_eq_self_of_fixed_on_support σ _ fun V hV =>
    ((hAc p K k Ω h.hp h.hU C h.md.1).2.2 σ).2.2 ⊥ V (h.md.1.2.2.2.2.2.2.2.2.1 V hV)
      fun c hc => by
        obtain ⟨c', rfl⟩ := IntermediateField.mem_bot.1 hc
        exact σ.commutes c'
  let Q1 : (mkT D).M → Ωˣ := fun X => Additive.toMul (D.η (σ • X))
  let Q2 : (mkT D).M → Ωˣ := fun X => Units.map (σ : Ω →* Ω) (Additive.toMul (D.η X))
  have h1 : ∀ x y, Q1 (x + y) = Q1 x * Q1 y := fun x y => by
    simp only [Q1]; rw [smul_add, η_add, toMul_add]
  have h2 : ∀ x y, Q2 (x + y) = Q2 x * Q2 y := fun x y => by
    simp only [Q2]; rw [η_add, toMul_add, map_mul]
  refine ⟨fun y hy => B.push_mem_Prin (C.lift σ) hy, fun X => (H5 X).2.2.1 σ,
    fun X => Q1 X * Q0 (C.κ + vv D X) * (Q2 X)⁻¹,
    quadratic_units_mul (quadratic_units_mul (quadratic_of_map_add_eq_mul Q1 h1) (quadratic_comp_thetaCharacteristic_add D Q0 hQ0)) (quadratic_units_inv (quadratic_of_map_add_eq_mul Q2 h2)), fun X => ?_⟩
  have hadd : C.gs σ (C.κ + vv D X) = C.κ + C.gs σ (vv D X) := by
    show B.HDiv.push (C.lift σ) (C.κ + vv D X) = C.κ + B.HDiv.push (C.lift σ) (vv D X)
    rw [map_add]
    congr 1
  rw [ϑ_eq, ϑ_eq, smul_val, ← hadd, hQe _ (deg_thetaCharacteristic_add_underlyingDivisor h X)]
  have hu : σ ((Additive.toMul (D.η X) : Ωˣ) : Ω) ≠ 0 := by
    rw [map_ne_zero]; exact Units.ne_zero _
  simp only [Q1, Q2, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, map_mul]
  field_simp
  rfl

end PadicSections.G.JacobianQuadraticHom
