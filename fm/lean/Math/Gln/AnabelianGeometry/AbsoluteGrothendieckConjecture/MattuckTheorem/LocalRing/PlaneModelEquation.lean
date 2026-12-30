import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
noncomputable section

theorem lc_ker {R F : Type} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R] [Field F] (ψ : R →+* F)
    (hψ : Function.Injective ψ) (y : F) (G₀ : R[X]) (h0 : G₀ ≠ 0) (h1 : eval₂ ψ y G₀ = 0) :
    ∃ G : R[X], ∀ p : R[X], eval₂ ψ y p = 0 ↔ G ∣ p := by
  let K := FractionRing R
  let g : K →+* F := IsFractionRing.lift hψ
  have hg : g.comp (algebraMap R K) = ψ := RingHom.ext fun x => IsFractionRing.lift_algebraMap hψ x
  have hev : ∀ p : R[X], eval₂ ψ y p = eval₂ g y (p.map (algebraMap R K)) := fun p => by rw [eval₂_map, hg]
  obtain ⟨m, hm⟩ := (IsPrincipalIdealRing.principal (RingHom.ker (eval₂RingHom g y))).principal
  have hk : ∀ q : K[X], eval₂ g y q = 0 ↔ m ∣ q := fun q => by
    rw [← Ideal.mem_span_singleton]
    change q ∈ RingHom.ker (eval₂RingHom g y) ↔ _
    rw [hm]
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h2 := (hk _).1 ((hev G₀).symm.trans h1)
    rw [zero_dvd_iff, Polynomial.map_eq_zero_iff (IsFractionRing.injective R K)] at h2
    exact h0 h2
  let m' : R[X] := IsLocalization.integerNormalization (nonZeroDivisors R) m
  have hm' : m' ≠ 0 := fun h => hm0 (IsFractionRing.integerNormalization_eq_zero_iff.1 h)
  have h3 : eval₂ ψ y m' = 0 := by
    rw [← hg]; exact IsLocalization.integerNormalization_eval₂_eq_zero _ g m ((hk m).2 dvd_rfl)
  have h4 : eval₂ ψ y m'.primPart = 0 := eval₂_primPart_eq_zero hψ hm' h3
  refine ⟨m'.primPart, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · refine m'.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (K := K) ?_
    refine dvd_trans ?_ ((hk _).1 ((hev p).symm.trans hp))
    obtain ⟨b, hb, hb2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) m
    have h5 : m'.primPart.map (algebraMap R K) ∣ b • m := by
      rw [← hb2]; exact Polynomial.map_dvd _ m'.primPart_dvd
    have hb0 : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have h6 : m = C (algebraMap R K b)⁻¹ * (b • m) := by
      rw [← IsScalarTower.algebraMap_smul K b m, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb0, C_1, one_mul]
    rw [h6]; exact h5.mul_left _
  · rintro ⟨q, rfl⟩
    rw [eval₂_mul, h4, zero_mul]

theorem lc_dec {k : Type} [Field k] (p : k[X][X]) (a b : k) : ∃ p₁ p₂ : k[X][X],
    p = C (C (p.evalEval a b)) + (X - C (C b)) * p₁ + C (X - C a) * p₂ ∧
      p₁.evalEval a b = (derivative p).evalEval a b := by
  obtain ⟨p₁, h1⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C b)
  obtain ⟨p₂, h2⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C b)) (a := a)
  have h3 : p = C (p.eval (C b)) + (X - C (C b)) * p₁ := by rw [← h1]; ring
  refine ⟨p₁, C p₂, ?_, ?_⟩
  · rw [← C_mul, ← h2, C_sub]; rw [← h1]; ring
  · have h4 : derivative p = p₁ + (X - C (C b)) * derivative p₁ := by
      conv_lhs => rw [h3]
      simp [derivative_mul]
    rw [h4]; simp [evalEval]

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k}

theorem lc_ev (u y : X.F) (p : k[X][X]) : aevalAeval u y p = eval₂ (aeval u : k[X] →ₐ[k] X.F).toRingHom y p := by
  induction p using Polynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, eval₂_add, hp, hq]
  | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul, eval₂_mul, h, eval₂_X, aevalAeval_Y]

theorem lc_val1 {W : Place k X.F} {u : X.F} {a : k} (hu : Val W u a) (c : k[X]) : Val W (aeval u c) (c.eval a) := by
  induction c using Polynomial.induction_on with
  | C c => simpa using place_val_algebraMap W c
  | add p q hp hq => rw [map_add, eval_add]; exact place_val_add₂ hp hq
  | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul, eval_mul, aeval_X, eval_X]; exact place_val_mul₃ h hu

theorem lc_val {W : Place k X.F} {u y : X.F} {a b : k} (hu : Val W u a) (hy : Val W y b) (p : k[X][X]) :
    Val W (aevalAeval u y p) (p.evalEval a b) := by
  induction p using Polynomial.induction_on with
  | C c => rw [aevalAeval_C, evalEval_C]; exact lc_val1 hu c
  | add p q hp hq => rw [map_add, evalEval_add]; exact place_val_add₂ hp hq
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, evalEval_mul, aevalAeval_Y, evalEval_X]; exact place_val_mul₃ h hy

theorem lc_ne {Z : Place k X.F} {u y : X.F} (h : Gd Z u y) (a : k) : u - algebraMap k X.F a ≠ 0 := by
  intro h1
  rw [sub_eq_zero] at h1
  have h2 := place_val_unique₃ (h1 ▸ place_val_algebraMap Z a : Val Z u a) h.u0
  exact h.ne (by rw [h1, h2, map_zero])

theorem lc_eqn {Z : Place k X.F} {u y : X.F} (h : Gd Z u y) : ∃ G : k[X][X],
    (derivative G).evalEval 0 0 ≠ 0 ∧ ∀ p : k[X][X], aevalAeval u y p = 0 ↔ G ∣ p := by
  classical
  have ht : Transcendental k u := fun ha => by
    obtain ⟨c, hc⟩ := FunctionFieldAdelesRiemannRoch.const_of_algebraic ha
    exact lc_ne h c (sub_eq_zero.2 hc)
  obtain ⟨G₀, h1, h2⟩ := h.eqn
  have h0 : G₀ ≠ 0 := by
    rintro rfl
    simp at h2
  obtain ⟨G, hG⟩ := lc_ker (aeval u : k[X] →ₐ[k] X.F).toRingHom (transcendental_iff_injective.1 ht) y G₀ h0
    (lc_ev u y G₀ ▸ h1)
  have hG' : ∀ p : k[X][X], aevalAeval u y p = 0 ↔ G ∣ p := fun p => by rw [lc_ev]; exact hG p
  refine ⟨G, fun h3 => h2 ?_, hG'⟩
  obtain ⟨q, rfl⟩ := (hG' G₀).1 h1
  have h4 := lc_val h.u0 h.y0 G
  rw [(hG' G).2 dvd_rfl] at h4
  rw [derivative_mul, evalEval_add, evalEval_mul, evalEval_mul, h3, place_val_unique₃ h4 (place_val_zero Z), zero_mul, zero_mul, add_zero]

end
end AbsoluteGrothendieck.CurvePlaceCharts
