import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part08
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField PowerSeries ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v w : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F}
theorem exists_disc_powerSeries_expansion {σ : F} (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ W.A) (H : IsDiscParameter₂ v D L W σ) : ∃ (hs : σ ∈ W.A) (φ : W.A →+* (Qb p)⟦X⟧), φ ⟨σ, hs⟩ = X ∧
    (∀ (a : W.A) c, a.1 = algebraMap _ _ c → φ a = C c) ∧ (∀ (a : W.A) n, ‖coeff n (φ a)‖ ≤ 1) ∧ (∀ a : W.A, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => coeff n (φ a)))) ∧
    (∀ a : W.A, ∃ a' : W.A, a'.1 * D σ = D a.1 ∧ φ a' = CompatibilityTheory.PowerSeries.derivative (Qb p) (φ a)) ∧
    (∀ a : W.A, ∃ (c : W.A) (b : W.A), c.1 = algebraMap _ F (coeff 0 (φ a)) ∧ a = c + ⟨σ, hs⟩ * b) := by
  obtain ⟨-, -, mA, -, -, hs, φ, hX, f, ex, ev⟩ := H
  have bd : ∀ (a : W.A) n, ‖coeff n (φ a)‖ ≤ 1 := fun a n => ((f a).2.1.2 ⟨n, rfl⟩).trans ((mA _).1 a.2).2.1
  have σ0 : σ ≠ 0 := fun o => X_ne_zero (R := Qb p) (by rw [← hX, show (⟨σ, hs⟩ : W.A) = 0 from Subtype.ext o, map_zero])
  refine ⟨hs, φ, hX, fun a => (f a).1, bd, fun a => (f a).2.2.1, fun a => (f a).2.2.2, fun a => ?_⟩
  obtain ⟨V, sz, hv⟩ := ex 0 (by simp)
  obtain ⟨b, hb, -, m⟩ := (ev V 0 sz hv).2 a
  obtain rfl : b = coeff 0 (φ a) := hb.unique (by simpa using hasSum_single (f := fun n => coeff n (φ a) * (0 : Qb p) ^ n) 0 fun n hn => by simp [hn])
  refine ⟨⟨_, hc _ (bd a 0)⟩, ⟨_, m⟩, rfl, Subtype.ext ?_⟩
  simp only [Subring.coe_add, Subring.coe_mul, map_zero, sub_zero]
  rw [mul_div_cancel₀ _ σ0, add_sub_cancel]
theorem place_valuation_const_eq_one₂ {V : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) {β : Qb p} (h : β ≠ 0) : V.valuation (algebraMap _ F β) = 1 :=
  valuation_eq_one_of_inv_mem₅ (pl.2 _ (isAlgebraic_algebraMap β)) (by rw [← map_inv₀]; exact pl.2 _ (isAlgebraic_algebraMap _)) (by simpa using h)
theorem c1_or {A : Subring F} {τ : F} {V V' : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) (pl' : IsPlaceTrivialOnConstants (Qb p) V') (le1 : ∀ a ∈ A, w a ≤ 1) (t1 : w τ < 1) (τ0 : τ ≠ 0)
    (E : ∀ a : A, ∃ β : Qb p, V.valuation (a.1 - algebraMap _ F β) < 1 ∧ V'.valuation (a.1 - algebraMap _ F β) < 1 ∧ (a.1 - algebraMap _ F β) / τ ∈ A) (a : A) (a0 : a.1 ≠ 0) :
    ∃ (k : ℕ) (u : F), a.1 = τ ^ k * u ∧ V.valuation u = 1 ∧ V'.valuation u = 1 := by
  by_contra no
  have al : ∀ k : ℕ, ∃ u : A, a.1 = τ ^ k * u.1 := fun k => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨u, e⟩ := ih
      obtain ⟨β, b1, b2, b3⟩ := E u
      by_cases z : β = 0
      · rw [z, map_zero, sub_zero] at b3
        exact ⟨⟨_, b3⟩, by rw [e, pow_succ, mul_assoc, mul_div_cancel₀ _ τ0]⟩
      · exact (no ⟨k, u, e, (place_valuation_const_eq_one₂ pl z) ▸ V.valuation.map_eq_of_sub_lt ((place_valuation_const_eq_one₂ pl z).symm ▸ b1), (place_valuation_const_eq_one₂ pl' z) ▸ V'.valuation.map_eq_of_sub_lt ((place_valuation_const_eq_one₂ pl' z).symm ▸ b2)⟩).elim
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (w.pos a0) t1
  obtain ⟨u, e⟩ := al k
  refine hk.not_ge ?_
  rw [e, map_mul, map_pow]
  exact mul_le_of_le_one_right (pow_nonneg (w.nonneg _) _) (le1 _ u.2)
theorem valuation_lt_one_of_places_over_same_point {A : Subring F} {τ : F} {V V' : ValuationSubring F} (pl : IsPlaceTrivialOnConstants (Qb p) V) (pl' : IsPlaceTrivialOnConstants (Qb p) V') (le1 : ∀ a ∈ A, w a ≤ 1) (t1 : w τ < 1) (τ0 : τ ≠ 0)
    (E : ∀ a : A, ∃ β : Qb p, V.valuation (a.1 - algebraMap _ F β) < 1 ∧ V'.valuation (a.1 - algebraMap _ F β) < 1 ∧ (a.1 - algebraMap _ F β) / τ ∈ A)
    (h : V.valuation τ < 1) (h' : V'.valuation τ < 1) {y : F} (fr : ∃ b ∈ A, b ≠ 0 ∧ y * b ∈ A) (l : V'.valuation y < 1) : V.valuation y < 1 := by
  obtain ⟨b, bA, b0, eA⟩ := fr
  by_cases y0 : y = 0
  · simp [y0]
  obtain ⟨k, u, e1, e2, e3⟩ := c1_or pl pl' le1 t1 τ0 E ⟨_, eA⟩ (mul_ne_zero y0 b0)
  obtain ⟨m, u', f1, f2, f3⟩ := c1_or pl pl' le1 t1 τ0 E ⟨b, bA⟩ b0
  have p0 : 0 < V.valuation τ := by simpa [pos_iff_ne_zero] using τ0
  have p0' : 0 < V'.valuation τ := by simpa [pos_iff_ne_zero] using τ0
  replace e1 : y * b = τ ^ k * u := e1
  replace f1 : b = τ ^ m * u' := f1
  have g' : V'.valuation y * V'.valuation τ ^ m = V'.valuation τ ^ k := by
    have := congrArg V'.valuation e1
    rwa [f1, map_mul, map_mul, map_mul, map_pow, map_pow, e3, f3, mul_one, mul_one] at this
  have g : V.valuation y * V.valuation τ ^ m = V.valuation τ ^ k := by
    have := congrArg V.valuation e1
    rwa [f1, map_mul, map_mul, map_mul, map_pow, map_pow, e2, f2, mul_one, mul_one] at this
  have lt : m < k := (pow_lt_pow_iff_right_of_lt_one₀ p0' h').1 (g' ▸ mul_lt_of_lt_one_left (pow_pos p0' m) l)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [show m + j + 1 = (j + 1) + m by ring, pow_add] at g
  rw [mul_right_cancel₀ (pow_pos p0 m).ne' g]
  exact pow_lt_one₀ zero_le h j.succ_ne_zero
end ProPGrothendieck.CurveTowers.W
