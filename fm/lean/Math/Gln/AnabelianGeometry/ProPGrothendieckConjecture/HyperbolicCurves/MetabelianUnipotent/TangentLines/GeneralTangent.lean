import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.TwistedCanonicalMovingPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.SpecialDivisorBound

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem div_mem_place_of_ordw_eq_zero (P : Place k F) {a b : F} (m : a ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F)) (b0 : b ≠ 0) (o : formOrder₂ P b = 0) : a / b ∈ P.1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have := ordw_mul_eq_ord_add_ordw P (div_ne_zero a0 b0) b0
  have := ((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left a0 P
  rw [div_mul_cancel₀ _ b0] at *
  rw [mem_iff_ord]
  simp only [Finsupp.zero_apply] at this
  omega
variable (h : ∀ E : FunctionFieldAdelesRiemannRoch.Dv k F, deg E = 2 → dm k (LL E) ≤ 1)
include h
theorem general_tangent_not_hypE : ¬ IsHyperelliptic₂ k F := fun ⟨u, e⟩ => by
  have d : deg (poleDivisor₆ k u) = 2 := by rw [deg_poleDivisor, ← SurfaceActionLimitTower.C.finrank_adjoin_eq_finsum_poles, e]; rfl
  obtain ⟨P, n⟩ : ∃ P : Place k F, ord P u ≠ 0 := by
    by_contra! o
    simp [deg_poleDivisor, o] at d
  have := two_le_finrank_riemannRoch_of_ord_ne_zero (poleDivisor_nonneg₃ u) (pr_pd_le u) P n
  have := h _ d
  omega
variable (g : 6 ≤ gen k F)
include g
theorem exists_form_ord_eq_single (P R : Place k F) : ∃ ω : F, ω ≠ 0 ∧ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F) ∧ formOrder₂ R ω = (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F) R := by
  classical
  obtain ⟨a, b⟩ := sep (k := k) (F := F) (by omega)
  have := finiteDimensional_WS (Finsupp.single P 1 + Finsupp.single R 1 : FunctionFieldAdelesRiemannRoch.Dv k F)
  obtain ⟨ω, m, n⟩ := SetLike.not_le_iff_exists.1 fun l : FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F) ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 + Finsupp.single R 1) => by
    have := Submodule.finrank_mono l
    have := a P
    have := b (general_tangent_not_hypE h) P R
    simp only [dm_WW_eq_finrank_WS] at *
    omega
  rw [mem_formSubspaceOfDivisor_iff] at n
  push Not at n
  obtain ⟨o, U, r⟩ := n
  have := ((mem_formSubspaceOfDivisor_iff _ _).1 m).resolve_left o U
  refine ⟨ω, o, m, ?_⟩
  rw [Finsupp.add_apply, Finsupp.single_apply (a := R)] at r
  split_ifs at r with c
  · subst c; omega
  · omega
theorem multiplier_vanishing_forms_constant (P : Place k F) {u : F} (m : ∀ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F), u * ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F)) : ∃ c, u = algebraMap k F c := by
  rcases eq_or_ne u 0 with rfl | u0
  · exact ⟨0, by simp⟩
  refine const_of_regular fun R => by_contra fun n => ?_
  have a := two_le_finrank_riemannRoch_of_ord_ne_zero (zero_le_single_place P) (u := u) (fun U => by
    obtain ⟨ω, o, a, b⟩ := exists_form_ord_eq_single h g P U
    have := ((mem_formSubspaceOfDivisor_iff _ _).1 (m ω a)).resolve_left (mul_ne_zero u0 o) U
    rw [ordw_mul_eq_ord_add_ordw U u0 o, Finsupp.zero_apply] at this
    omega) R (by omega)
  have := dim_riemannRoch_mono (le_add_of_nonneg_right (zero_le_single_place P) : (Finsupp.single P 1 : FunctionFieldAdelesRiemannRoch.Dv k F) ≤ _)
  have := h (Finsupp.single P 1 + Finsupp.single P 1) (by rw [deg_add, deg_single]; rfl)
  omega
theorem no_vector_field_on_differentials {Ω : Type} [Field Ω] (j : F →+* Ω) (b : Ω) (m : ∀ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F), ∀ ω' ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F), ω ≠ 0 →
    ∃ η ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F), ∃ η' ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F), j (dx k F (ω' / ω)) = b * j (η' / ω - η / ω * (ω' / ω))) : False := by
  have key : ∀ P : Place k F, ∃ c : F, c ≠ 0 ∧ j c = b ∧ formOrder₂ P c ≤ 0 := fun P => by
    obtain ⟨ω, o, a, e⟩ := exists_regular_differential_ord_eq_zero (by omega) P
    obtain ⟨ω', o', a', e'⟩ := exists_form_ord_eq_single h g P P
    have a1 := differentials_anti (zero_le_single_place P) a'
    obtain ⟨η, c, η', c', q⟩ := m ω ((mem_formSubspaceOfDivisor_iff _ _).2 (.inr a)) ω' a1 o
    have y := (mem_iff_ord _ _).1 (sub_mem (div_mem_place_of_ordw_eq_zero P c' o e) (mul_mem (div_mem_place_of_ordw_eq_zero P c o e) (div_mem_place_of_ordw_eq_zero P a1 o e)))
    have t := ordw_mul_eq_ord_add_ordw P (div_ne_zero o' o) o
    rw [div_mul_cancel₀ _ o, e, e', Finsupp.single_eq_same] at t
    obtain ⟨d0, d1⟩ := ordw_dx_eq_ord_sub_one P (f := ω' / ω) (by omega)
    generalize η' / ω - η / ω * (ω' / ω) = v, dx k F (ω' / ω) = x at *
    have v0 : v ≠ 0 := fun z => d0 (by simpa [z] using q)
    have := ordw_mul_eq_ord_add_ordw P v0 (div_ne_zero d0 v0)
    rw [mul_div_cancel₀ _ v0] at this
    exact ⟨x / v, div_ne_zero d0 v0, by rw [map_div₀, q, mul_div_cancel_right₀ _ ((map_ne_zero j).2 v0)], by omega⟩
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  obtain ⟨c, c0, rfl, -⟩ := key P
  have := deg_mono (D := dw k c) (E := 0) fun R => by
    obtain ⟨_, -, e, o⟩ := key R
    obtain rfl := j.injective e
    exact o
  rw [deg_form_divisor_eq_two_genus_sub_two c0, deg_zero] at this
  omega
theorem general_tangent_not_meet_again {P R : Place k F} (n : P ≠ R) (m : ∀ ω : F, ω ≠ 0 → ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F) → 2 ≤ formOrder₂ P ω → 1 ≤ formOrder₂ R ω ∧ (3 ≤ formOrder₂ P ω → 2 ≤ formOrder₂ R ω)) : False := by
  classical
  obtain ⟨E, d, e⟩ : ∃ E : ℤ → ℤ → FunctionFieldAdelesRiemannRoch.Dv k F, (∀ a b, deg (E a b) = a + b) ∧ ∀ a b U, E a b U = if P = U then a else if R = U then b else 0 :=
    ⟨fun a b => Finsupp.single P a + Finsupp.single R b, fun a b => by rw [deg_add, deg_single, deg_single], fun a b U => by
      simp only [Finsupp.add_apply, Finsupp.single_apply]; grind⟩
  have w : ∀ a b : ℤ, 0 ≤ a → (∀ ω : F, ω ≠ 0 → ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv k F) → a ≤ formOrder₂ P ω → b ≤ formOrder₂ R ω) → b + 1 ≤ dm k (LL (E a b)) := fun a b a0 q => by
    have := finiteDimensional_WS (E a b)
    have l : (0 : FunctionFieldAdelesRiemannRoch.Dv k F) ≤ E a 0 := fun U => by rw [e]; simp only [Finsupp.zero_apply]; grind
    have := Submodule.finrank_mono (show FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (E a 0) ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (E a b) from fun ω z => (mem_formSubspaceOfDivisor_iff _ _).2 (or_iff_not_imp_left.2 fun o U => by
      have y := ((mem_formSubspaceOfDivisor_iff _ _).1 z).resolve_left o
      have := q ω o (differentials_anti l z) (by have := y P; grind)
      have := y U
      grind))
    have := dim_riemannRoch_mono l
    have := riemann_roch₂ (E a 0)
    have := riemann_roch₂ (E a b)
    simp only [dm_WW_eq_finrank_WS, d, dim_riemannRoch_zero] at *
    omega
  have a1 := w 2 1 (by omega) fun ω o a b => (m ω o a b).1
  have a2 := w 3 2 (by omega) fun ω o a b => (m ω o a (by omega)).2 b
  have := riemannRochSpace_finiteDimensional (E 1 1)
  have := riemannRochSpace_finiteDimensional (E 4 2)
  obtain ⟨f, f1, f2⟩ := SetLike.not_le_iff_exists.1 fun l : RiemannRochSubspace₄ (E 2 1) ≤ RiemannRochSubspace₄ (E 1 1) => by
    have := Submodule.finrank_mono l
    have := h (E 1 1) (d 1 1)
    simp only [dim_eq_finrank_riemannRochSpace] at *
    omega
  rw [mem_riemannRochSpace_iff₆] at f1 f2
  push Not at f2
  obtain ⟨f0, U, f2⟩ := f2
  replace f1 := f1.resolve_left f0
  have f3 : ord P f = -2 := by have := f1 U; grind
  have a3 := Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2 ⟨riemannRochSpace_mono₁₁ (D := E 3 2) (E := E 4 2) fun U => by grind, f * f,
    (mem_riemannRochSpace_iff₆ _ _).2 (.inr fun U => by have := f1 U; rw [ord_mul U f0 f0]; grind), fun z => by
      have := ((mem_riemannRochSpace_iff₆ _ _).1 z).resolve_left (mul_ne_zero f0 f0) P
      rw [ord_mul P f0 f0] at this
      grind⟩)
  rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace] at a3
  have r4 := riemann_roch₂ (E 4 2)
  have r5 := cliffordInequality_holds₃ (E 4 2)
  have r7 := d 4 2
  rcases clifford_equality_case (E 4 2) (by omega) (by omega) (by have := r5 (by omega) (by omega); omega) with ⟨f, -, z⟩ | ⟨f, o, z⟩ | z
  · have := deg_principal_divisor_eq_zero₂ (k := k) f
    rw [show dv k f = -E 4 2 from Finsupp.ext z, deg_neg] at this
    omega
  · have := deg_form_divisor_eq_two_genus_sub_two (k := k) o
    rw [show dw k f = E 4 2 from Finsupp.ext z] at this
    omega
  · exact general_tangent_not_hypE h z
end ProPGrothendieck.HyperbolicCurves
