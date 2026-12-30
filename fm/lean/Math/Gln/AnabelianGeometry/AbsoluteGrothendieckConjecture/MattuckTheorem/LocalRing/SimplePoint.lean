import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.LocalRing.PlaneModelEquation
import Mathlib.RingTheory.Valuation.LocalSubring

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k}

theorem exists_place_val_eq_of_evalEval_eq_zero {u y : X.F} {a b : k} (ht : u - algebraMap k X.F a ≠ 0)
    (hk : ∀ p : k[X][X], aevalAeval u y p = 0 → p.evalEval a b = 0) : ∃ W : Place k X.F, Val W u a ∧ Val W y b := by
  let φ : k[X][X] →+* X.F := (aevalAeval u y : k[X][X] →ₐ[k] X.F).toRingHom
  let J : Ideal k[X][X] := RingHom.ker (evalEvalRingHom a b)
  have hI : J.map φ.rangeRestrict ≠ ⊤ := by
    intro h
    have h1 := Ideal.comap_map_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective J
    rw [h, Ideal.comap_top, sup_eq_left.2] at h1
    · exact RingHom.ker_ne_top _ h1.symm
    · intro p hp
      exact hk p (congrArg Subtype.val (Ideal.mem_comap.1 hp : φ.rangeRestrict p ∈ (⊥ : Ideal _)))
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h3 : ∀ p : k[X][X], p.evalEval a b = 0 → B.valuation (aevalAeval u y p) < 1 := fun p hp =>
    B.mem_nonunits_iff.1 (h2 ⟨φ.rangeRestrict p, Ideal.mem_map_of_mem _ hp, rfl⟩)
  have h4 : B.valuation (u - algebraMap k X.F a) < 1 := by
    have e := h3 (C (Polynomial.X - C a)) (by simp [evalEval])
    rwa [aevalAeval_C, map_sub, aeval_X, aeval_C] at e
  have h5 : B.valuation (y - algebraMap k X.F b) < 1 := by
    have e := h3 (Polynomial.X - C (C b)) (by simp [evalEval])
    rwa [map_sub, aevalAeval_C, aevalAeval_Y, aeval_C] at e
  refine ⟨⟨B, fun c => h1 ⟨C (C c), by simp [φ]⟩, fun h => ?_⟩, h4, h5⟩
  have h6 : B.valuation (u - algebraMap k X.F a)⁻¹ ≤ 1 := (B.valuation_le_one_iff _).2 (h ▸ ValuationSubring.mem_top _)
  have h7 := mul_lt_one_of_nonneg_of_lt_one_left zero_le h4 h6
  rw [← map_mul, mul_inv_cancel₀ ht, map_one] at h7
  exact lt_irrefl _ h7

theorem lc_step {u y : X.F} {a b : k} {G : k[X][X]} (h1 : aevalAeval u y G = 0) (h2 : G.evalEval a b = 0)
    (h3 : (derivative G).evalEval a b ≠ 0) (p : k[X][X]) (hp : p.evalEval a b = 0) : ∃ p' q : k[X][X],
    q.evalEval a b ≠ 0 ∧ aevalAeval u y p * aevalAeval u y q = (u - algebraMap k X.F a) * aevalAeval u y p' := by
  obtain ⟨g₁, g₂, e1, e2⟩ := lc_dec G a b
  obtain ⟨p₁, p₂, e3, -⟩ := lc_dec p a b
  refine ⟨g₁ * p₂ - g₂ * p₁, g₁, e2 ▸ h3, ?_⟩
  have e4 := congrArg (aevalAeval u y) e1
  have e5 := congrArg (aevalAeval u y) e3
  rw [h1, h2] at e4
  rw [hp] at e5
  simp only [map_add, map_mul, map_sub, map_zero, aevalAeval_C, aevalAeval_Y, aeval_C, aeval_X] at e4 e5 ⊢
  rw [e5]
  linear_combination (-aevalAeval u y p₁) * e4

theorem lc_pow {W : Place k X.F} {u y : X.F} {a b : k} {G : k[X][X]} (hu : Val W u a) (hy : Val W y b)
    (ht : u - algebraMap k X.F a ≠ 0) (h1 : aevalAeval u y G = 0) (h3 : (derivative G).evalEval a b ≠ 0) (n : ℕ) :
    ∀ p : k[X][X], aevalAeval u y p ≠ 0 → ord W (aevalAeval u y p) < n → ∃ (m : ℕ) (p' q : k[X][X]),
      p'.evalEval a b ≠ 0 ∧ q.evalEval a b ≠ 0 ∧
        aevalAeval u y p * aevalAeval u y q = (u - algebraMap k X.F a) ^ m * aevalAeval u y p' := by
  have h2 : G.evalEval a b = 0 := place_val_unique₃ (lc_val hu hy G) (h1 ▸ place_val_zero W)
  induction n with
  | zero =>
    intro p _ hp
    have := (FunctionFieldAdelesRiemannRoch.mem_iff_ord W _).1 (mem_place_of_val₈ (lc_val hu hy p))
    omega
  | succ n ih =>
    intro p hp0 hp
    by_cases h : p.evalEval a b = 0
    · obtain ⟨p₁, q₁, e1, e2⟩ := lc_step h1 h2 h3 p h
      obtain ⟨e3, e4⟩ := ne_zero_and_ord_eq_zero_of_val_ne_zero (lc_val hu hy q₁) e1
      have e5 : aevalAeval u y p₁ ≠ 0 := fun e => mul_ne_zero hp0 e3 (by rw [e2, e, mul_zero])
      have e6 := congrArg (ord W) e2
      rw [FunctionFieldAdelesRiemannRoch.ord_mul W hp0 e3, FunctionFieldAdelesRiemannRoch.ord_mul W ht e5, e4] at e6
      have e7 := ((FunctionFieldAdelesRiemannRoch.val_lt_one_iff W _).1 hu).resolve_left ht
      obtain ⟨m, p', q, e8, e9, e10⟩ := ih p₁ e5 (by push_cast at hp; omega)
      refine ⟨m + 1, p', q₁ * q, e8, by rw [evalEval_mul]; exact mul_ne_zero e1 e9, ?_⟩
      rw [map_mul, ← mul_assoc, e2, mul_assoc, e10]; ring
    · exact ⟨0, p, 1, h, by simp, by simp⟩

theorem lc_frac {Z W : Place k X.F} {u y : X.F} {a b : k} {G : k[X][X]} (h : Gd Z u y) (hu : Val W u a) (hy : Val W y b)
    (h1 : aevalAeval u y G = 0) (h3 : (derivative G).evalEval a b ≠ 0) {f : X.F} (hf : f ≠ 0) :
    ∃ (m n : ℕ) (p q : k[X][X]), p.evalEval a b ≠ 0 ∧ q.evalEval a b ≠ 0 ∧
      f * (u - algebraMap k X.F a) ^ n * aevalAeval u y q = (u - algebraMap k X.F a) ^ m * aevalAeval u y p := by
  obtain ⟨p, q, e1, e2⟩ := h.gen f
  obtain ⟨m, p₁, q₁, e3, e4, e5⟩ := lc_pow hu hy (lc_ne h a) h1 h3 ((ord W (aevalAeval u y p)).toNat + 1) p
    (e2 ▸ mul_ne_zero hf e1) (by push_cast; omega)
  obtain ⟨n, p₂, q₂, e6, e7, e8⟩ := lc_pow hu hy (lc_ne h a) h1 h3 ((ord W (aevalAeval u y q)).toNat + 1) q
    e1 (by push_cast; omega)
  refine ⟨m, n, p₁ * q₂, p₂ * q₁, by rw [evalEval_mul]; exact mul_ne_zero e3 e7,
    by rw [evalEval_mul]; exact mul_ne_zero e6 e4, ?_⟩
  rw [map_mul, map_mul]
  linear_combination (-f * aevalAeval u y q₁) * e8 + aevalAeval u y q₂ * e5 + aevalAeval u y q₁ * aevalAeval u y q₂ * e2

end
end AbsoluteGrothendieck.CurvePlaceCharts
