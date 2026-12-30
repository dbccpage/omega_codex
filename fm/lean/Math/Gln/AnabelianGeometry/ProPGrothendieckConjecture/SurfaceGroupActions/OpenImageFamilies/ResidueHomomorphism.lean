import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
section
variable {K k L : Type} [Field K] [Field k] [Field L] [Algebra K L] {O : ValuationSubring K} {R : ValuationSubring L} {x : L}
def residueRingHom {π : K → k} (h : IsResidueMap₂ O π) : O →+* k where
  toFun a := π a
  map_one' := by
    have e := h.mul 1 O.one_mem 1 O.one_mem
    rw [one_mul] at e
    exact (mul_left_cancel₀ (fun z => by simpa using (h.ker 1 O.one_mem).1 z) (e.symm.trans (mul_one _).symm))
  map_mul' a b := h.mul _ a.2 _ b.2
  map_zero' := (h.ker 0 O.zero_mem).2 (by simp)
  map_add' a b := h.add _ a.2 _ b.2
def integralPolyEval (O : ValuationSubring K) (x : L) : O[X] →+* L := eval₂RingHom ((algebraMap K L).comp O.subtype) x
theorem gaussPoint_valuation_algebraMap_lt_one_iff₂ (G : LiesOverGaussPoint O x R) (a : K) : R.valuation (algebraMap K L a) < 1 ↔ O.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, G.1]
  simp
theorem gauss_valuation_gen_eq_one (G : LiesOverGaussPoint O x R) : R.valuation x = 1 := by simpa using G.2 0 O.zero_mem
theorem integralPolyEval_mem_subring (T : Subring L) (h1 : ∀ a ∈ O, algebraMap K L a ∈ T) (hx : x ∈ T) (A : O[X]) : integralPolyEval O x A ∈ T := by
  rw [integralPolyEval, coe_eval₂RingHom, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (h1 _ (A.coeff i).2) (pow_mem hx _)
theorem valuation_integralPolyEval_le_one (G : LiesOverGaussPoint O x R) (A : O[X]) : R.valuation (integralPolyEval O x A) ≤ 1 :=
  (R.valuation_le_one_iff _).2 (integralPolyEval_mem_subring R.toSubring (fun a h => (G.1 a).2 h) ((R.valuation_le_one_iff _).1 (gauss_valuation_gen_eq_one G).le) A)
theorem valuation_integralPolyEval_lt_one_of_map_eq_zero {π : K → k} (h : IsResidueMap₂ O π) (G : LiesOverGaussPoint O x R) {A : O[X]} (hA : A.map (residueRingHom h) = 0) : R.valuation (integralPolyEval O x A) < 1 := by
  rw [integralPolyEval, coe_eval₂RingHom, eval₂_eq_sum_range]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow, gauss_valuation_gen_eq_one G, one_pow, mul_one]
  refine (gaussPoint_valuation_algebraMap_lt_one_iff₂ G _).2 ((h.ker _ (A.coeff i).2).1 ?_)
  have := congrArg (·.coeff i) hA
  rw [coeff_map] at this
  exact this
theorem valuation_integralPolyEval_eq_one [IsAlgClosed k] {π : K → k} (h : IsResidueMap₂ O π) (G : LiesOverGaussPoint O x R) {A : O[X]} (hA : A.map (residueRingHom h) ≠ 0) : R.valuation (integralPolyEval O x A) = 1 := by
  have key : ∀ p : k[X], p.Splits → p ≠ 0 → ∃ P : O[X], P.map (residueRingHom h) = p ∧ R.valuation (integralPolyEval O x P) = 1 := by
    intro p hp
    induction hp using Submonoid.closure_induction with
    | mem p hp =>
      intro p0
      rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := h.sur a
        refine ⟨C ⟨b, hb⟩, map_C _, le_antisymm (valuation_integralPolyEval_le_one G _) (not_lt.1 fun l => p0 ?_)⟩
        rw [integralPolyEval, coe_eval₂RingHom, eval₂_C] at l
        rw [(h.ker b hb).2 ((gaussPoint_valuation_algebraMap_lt_one_iff₂ G b).1 l), C_0]
      · obtain ⟨b, hb, rfl⟩ := h.sur a
        refine ⟨X + C ⟨b, hb⟩, by rw [Polynomial.map_add, map_X, map_C]; rfl, ?_⟩
        simpa [integralPolyEval] using G.2 _ (O.neg_mem _ hb)
    | one => exact fun _ => ⟨1, Polynomial.map_one _, by simp⟩
    | mul p q _ _ a b =>
      intro e
      obtain ⟨P, a1, a2⟩ := a (left_ne_zero_of_mul e)
      obtain ⟨Q, b1, b2⟩ := b (right_ne_zero_of_mul e)
      exact ⟨P * Q, by rw [Polynomial.map_mul, a1, b1], by rw [map_mul, map_mul, a2, b2, one_mul]⟩
  obtain ⟨P, a, b⟩ := key _ (IsAlgClosed.splits _) hA
  have l := valuation_integralPolyEval_lt_one_of_map_eq_zero h G (A := A - P) (by rw [Polynomial.map_sub, a, sub_self])
  have := Valuation.map_add_eq_of_lt_right R.valuation (b ▸ l : _ < R.valuation (integralPolyEval O x P))
  rwa [← map_add, sub_add_cancel, b] at this
theorem exists_aeval_eq_mul_integralPolyEval [IsAlgClosed K] (ρ : O →+* k) (x : L) (p : K[X]) : ∃ (c : K) (A : O[X]), aeval x p = algebraMap K L c * integralPolyEval O x A ∧ A.map ρ ≠ 0 := by
  have hp : p.Splits := IsAlgClosed.splits _
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨a, 1, by simp, by simp⟩
    · by_cases ha : a ∈ O
      · exact ⟨1, X + C ⟨a, ha⟩, by simp [integralPolyEval], by rw [Polynomial.map_add, map_X, map_C]; exact X_add_C_ne_zero _⟩
      · have a0 : algebraMap K L a ≠ 0 := fun e => ha (by rw [(map_eq_zero _).1 e]; exact O.zero_mem)
        refine ⟨a, C ⟨a⁻¹, (O.mem_or_inv_mem a).resolve_left ha⟩ * X + 1, by simp [integralPolyEval, mul_add, a0], fun e => ?_⟩
        simpa using congrArg (·.coeff 0) e
  | one => exact ⟨1, 1, by simp, by simp⟩
  | mul p q _ _ a b =>
    obtain ⟨c, P, a1, a2⟩ := a
    obtain ⟨d, Q, b1, b2⟩ := b
    exact ⟨c * d, P * Q, by rw [map_mul, map_mul, map_mul, a1, b1]; ring, by rw [Polynomial.map_mul]; exact mul_ne_zero a2 b2⟩
theorem valuation_integralPolyEval_add_mul_eq_one [IsAlgClosed k] {π : K → k} (h : IsResidueMap₂ O π) (G : LiesOverGaussPoint O x R) {y : L} {F A B : O[X]} (hy : y ^ 2 = integralPolyEval O x F) (hF : ¬ IsSquare (F.map (residueRingHom h)))
    (hA : A.map (residueRingHom h) ≠ 0 ∨ B.map (residueRingHom h) ≠ 0) : R.valuation (integralPolyEval O x A + integralPolyEval O x B * y) = 1 := by
  have vy : R.valuation y ≤ 1 := (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 (by rw [← map_pow, hy]; exact valuation_integralPolyEval_le_one G F)
  have vb : R.valuation (integralPolyEval O x B * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' (valuation_integralPolyEval_le_one G B) vy
  have n : (A ^ 2 - B ^ 2 * F).map (residueRingHom h) ≠ 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, sub_ne_zero]
    intro e
    obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨_, e⟩
    have b0 : B.map (residueRingHom h) ≠ 0 := hA.elim (fun a b => a (by rw [hc, b, zero_mul])) id
    rw [hc, mul_pow] at e
    exact hF ⟨c, by rw [← mul_left_cancel₀ (pow_ne_zero 2 b0) e, sq]⟩
  have e := valuation_integralPolyEval_eq_one h G n
  have : integralPolyEval O x (A ^ 2 - B ^ 2 * F) = (integralPolyEval O x A + integralPolyEval O x B * y) * (integralPolyEval O x A - integralPolyEval O x B * y) := by
    rw [map_sub, map_mul, map_pow, map_pow, ← hy]; ring
  rw [this, map_mul] at e
  refine le_antisymm (R.valuation.map_add_le (valuation_integralPolyEval_le_one G A) vb) ?_
  rw [← e]
  exact mul_le_of_le_one_right' (R.valuation.map_sub_le (valuation_integralPolyEval_le_one G A) vb)
def residueFixedSubring (R : ValuationSubring L) (τ : RingAut L) : Subring L where
  carrier := {w | R.valuation w ≤ 1 ∧ R.valuation (τ w - w) < 1}
  one_mem' := by simp
  zero_mem' := by simp
  neg_mem' {a} h := ⟨by simpa using h.1, by rw [map_neg, ← neg_sub', Valuation.map_neg]; exact h.2⟩
  add_mem' {a b} h l := ⟨R.valuation.map_add_le h.1 l.1, by rw [map_add, add_sub_add_comm]; exact R.valuation.map_add_lt h.2 l.2⟩
  mul_mem' {a b} h l := by
    refine ⟨by rw [map_mul]; exact mul_le_one' h.1 l.1, ?_⟩
    have : τ (a * b) - a * b = (τ a - a) * (τ b - b) + ((τ a - a) * b + a * (τ b - b)) := by rw [map_mul]; ring
    rw [this]
    refine R.valuation.map_add_lt ?_ (R.valuation.map_add_lt ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_of_le_one_right' l.2.le).trans_lt h.2
    · exact (mul_le_of_le_one_right' l.1).trans_lt h.2
    · exact (mul_le_of_le_one_left' h.1).trans_lt l.2
theorem inv_mem_residueFixedSubring {τ : RingAut L} {u : L} (h : u ∈ residueFixedSubring R τ) (hu : R.valuation u = 1) : u⁻¹ ∈ residueFixedSubring R τ := by
  have u0 : u ≠ 0 := fun e => by simp [e] at hu
  have t0 : τ u ≠ 0 := by simpa using u0
  have e := Valuation.map_add_eq_of_lt_right R.valuation (hu ▸ h.2 : _ < R.valuation u)
  rw [sub_add_cancel, hu] at e
  refine ⟨by rw [map_inv₀, hu, inv_one], ?_⟩
  have : τ u⁻¹ - u⁻¹ = -(τ u - u) * (τ u)⁻¹ * u⁻¹ := by rw [map_inv₀]; field_simp; ring
  rw [this, map_mul, map_mul, map_inv₀, map_inv₀, hu, e, Valuation.map_neg]
  simpa using h.2
end
theorem doubleCoverResidueField_holds : DoubleCoverResidueField := by
  intro K _ _ _ k _ _ _ O π h L _ _ x y R f f₀ σ τ G hy hf hs hτ hσ tx ty z hz zR
  obtain ⟨F, hF⟩ : ∃ F : O[X], F.map O.subtype = f := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (hf i).1⟩, rfl⟩)
  have F0 : F.map (residueRingHom h) = f₀ := by
    ext i; rw [(hf i).2, ← hF, coeff_map, coeff_map]; rfl
  have hy' : y ^ 2 = integralPolyEval O x F := by rw [hy, ← hF, aeval_def, eval₂_map]; rfl
  have cT : ∀ a ∈ O, algebraMap K L a ∈ residueFixedSubring R τ := fun a ha =>
    ⟨(R.valuation_le_one_iff _).2 ((G.1 a).2 ha), by rw [hτ, ← map_sub]; exact (gaussPoint_valuation_algebraMap_lt_one_iff₂ G _).2 (hσ a ha)⟩
  have xT : x ∈ residueFixedSubring R τ := ⟨(gauss_valuation_gen_eq_one G).le, by simp [tx]⟩
  have yT : y ∈ residueFixedSubring R τ := ⟨(pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 (by rw [← map_pow, hy']; exact valuation_integralPolyEval_le_one G F), by simp [ty]⟩
  have nf : ∀ w ∈ Algebra.adjoin K {x, y}, ∃ c, ∃ u ∈ residueFixedSubring R τ, R.valuation u = 1 ∧ w = algebraMap K L c * u := by
    intro w hw
    obtain ⟨p, q, rfl⟩ : ∃ p q : K[X], w = aeval x p + aeval x q * y := by
      induction hw using Algebra.adjoin_induction with
      | mem w hw =>
        rcases hw with rfl | rfl
        · exact ⟨X, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      | algebraMap r => exact ⟨C r, 0, by simp⟩
      | add _ _ _ _ a b =>
        obtain ⟨p, q, rfl⟩ := a
        obtain ⟨r, s, rfl⟩ := b
        exact ⟨p + r, q + s, by simp only [map_add]; ring⟩
      | mul _ _ _ _ a b =>
        obtain ⟨p, q, rfl⟩ := a
        obtain ⟨r, s, rfl⟩ := b
        exact ⟨p * r + q * s * f, p * s + q * r, by simp only [map_add, map_mul, ← hy]; ring⟩
    obtain ⟨c, A, a1, a2⟩ := exists_aeval_eq_mul_integralPolyEval (residueRingHom h) x p
    obtain ⟨d, B, b1, b2⟩ := exists_aeval_eq_mul_integralPolyEval (residueRingHom h) x q
    have m : ∀ A B : O[X], integralPolyEval O x A + integralPolyEval O x B * y ∈ residueFixedSubring R τ := fun A B => add_mem (integralPolyEval_mem_subring _ cT xT A) (mul_mem (integralPolyEval_mem_subring _ cT xT B) yT)
    have eC : ∀ t : O, integralPolyEval O x (C t) = algebraMap K L t := fun t => eval₂_C _ _
    rcases le_total (O.valuation c) (O.valuation d) with l | l <;> obtain ⟨t, rfl⟩ := (O.valuation_le_iff _ _).1 l
    · exact ⟨d, _, m (C t * A) B, valuation_integralPolyEval_add_mul_eq_one h G hy' (F0 ▸ hs) (Or.inr b2), by rw [a1, b1, map_mul, map_mul, eC]; ring⟩
    · exact ⟨c, _, m A (C t * B), valuation_integralPolyEval_add_mul_eq_one h G hy' (F0 ▸ hs) (Or.inl a2), by rw [a1, b1, map_mul, map_mul, eC]; ring⟩
  obtain ⟨r, hr, s, hs', rfl⟩ := mem_adjoin_iff_div.1 hz
  obtain ⟨c, u, u1, u2, rfl⟩ := nf r hr
  obtain ⟨d, w, w1, w2, rfl⟩ := nf s hs'
  rw [mul_div_mul_comm, ← map_div₀, div_eq_mul_inv u] at zR ⊢
  have : c / d ∈ O := by
    rw [← G.1, ← R.valuation_le_one_iff]
    simpa only [map_mul, map_inv₀, u2, w2, inv_one, mul_one] using (R.valuation_le_one_iff _).2 zR
  exact (mul_mem (cT _ this) (mul_mem u1 (inv_mem_residueFixedSubring w1 w2))).2
end ProPGrothendieck.SurfaceActionWeightCriterion
