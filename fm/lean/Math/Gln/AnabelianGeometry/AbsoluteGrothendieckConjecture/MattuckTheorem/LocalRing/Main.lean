import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.LocalRing.SimplePoint

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k}

theorem lc_ord {W : Place k X.F} {u y : X.F} {a b : k} (hu : Val W u a) (hy : Val W y b)
    (ht : u - algebraMap k X.F a ≠ 0) {f : X.F} (hf : f ≠ 0) {m n : ℕ} {p q : k[X][X]} (hp : p.evalEval a b ≠ 0)
    (hq : q.evalEval a b ≠ 0)
    (e : f * (u - algebraMap k X.F a) ^ n * aevalAeval u y q = (u - algebraMap k X.F a) ^ m * aevalAeval u y p) :
    ord W f = ((m : ℤ) - n) * ord W (u - algebraMap k X.F a) := by
  obtain ⟨e1, e2⟩ := ne_zero_and_ord_eq_zero_of_val_ne_zero (lc_val hu hy p) hp
  obtain ⟨e3, e4⟩ := ne_zero_and_ord_eq_zero_of_val_ne_zero (lc_val hu hy q) hq
  have e5 := congrArg (ord W) e
  rw [FunctionFieldAdelesRiemannRoch.ord_mul W (mul_ne_zero hf (pow_ne_zero _ ht)) e3, FunctionFieldAdelesRiemannRoch.ord_mul W hf (pow_ne_zero _ ht),
    FunctionFieldAdelesRiemannRoch.ord_mul W (pow_ne_zero _ ht) e1, FunctionFieldAdelesRiemannRoch.ord_pow, FunctionFieldAdelesRiemannRoch.ord_pow, e2, e4] at e5
  linear_combination e5

theorem lc_one {Z W : Place k X.F} {u y : X.F} {a b : k} {G : k[X][X]} (h : Gd Z u y) (hu : Val W u a) (hy : Val W y b)
    (h1 : aevalAeval u y G = 0) (h3 : (derivative G).evalEval a b ≠ 0) : ord W (u - algebraMap k X.F a) = 1 := by
  obtain ⟨f, hf, e⟩ := FunctionFieldAdelesRiemannRoch.exists_ord_eq W 1
  obtain ⟨m, n, p, q, e1, e2, e3⟩ := lc_frac h hu hy h1 h3 hf
  have e4 := lc_ord hu hy (lc_ne h a) hf e1 e2 e3
  have e7 := ((FunctionFieldAdelesRiemannRoch.val_lt_one_iff W _).1 hu).resolve_left (lc_ne h a)
  rw [e] at e4
  exact Int.eq_one_of_mul_eq_one_left (by omega) e4.symm

variable (X) in
theorem local_ring_at_simple_point : EigenbasisWeightCount X := by
  intro Z u y h
  obtain ⟨G, h0, hG⟩ := lc_eqn h
  have h1 := (hG G).2 dvd_rfl
  refine ⟨G, h0, hG, fun a b hab => exists_place_val_eq_of_evalEval_eq_zero (lc_ne h a) fun p hp => ?_,
    fun W a b hu hy => ⟨lc_val hu hy, fun h3 => ⟨fun f hf => ?_, lc_one h hu hy h1 h3, fun W' hu' hy' => ?_⟩⟩⟩
  · obtain ⟨q, rfl⟩ := (hG p).1 hp
    rw [evalEval_mul, hab, zero_mul]
  · by_cases hf0 : f = 0
    · exact ⟨0, 1, by simp, by simp [hf0]⟩
    obtain ⟨m, n, p, q, e1, e2, e3⟩ := lc_frac h hu hy h1 h3 hf0
    have e4 := lc_ord hu hy (lc_ne h a) hf0 e1 e2 e3
    rw [lc_one h hu hy h1 h3] at e4
    have e5 := (FunctionFieldAdelesRiemannRoch.mem_iff_ord W f).1 hf
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = n + d := ⟨m - n, by omega⟩
    refine ⟨C (Polynomial.X - C a) ^ d * p, q, e2, mul_left_cancel₀ (pow_ne_zero n (lc_ne h a)) ?_⟩
    rw [map_mul, map_pow, aevalAeval_C, map_sub, aeval_X, aeval_C]
    linear_combination e3
  · refine Subtype.ext (SetLike.ext fun f => ?_)
    by_cases hf0 : f = 0
    · simp [hf0]
    obtain ⟨m, n, p, q, e1, e2, e3⟩ := lc_frac h hu hy h1 h3 hf0
    rw [FunctionFieldAdelesRiemannRoch.mem_iff_ord, FunctionFieldAdelesRiemannRoch.mem_iff_ord, lc_ord hu hy (lc_ne h a) hf0 e1 e2 e3,
      lc_ord hu' hy' (lc_ne h a) hf0 e1 e2 e3, lc_one h hu hy h1 h3, lc_one h hu' hy' h1 h3]

end
end AbsoluteGrothendieck.CurvePlaceCharts
