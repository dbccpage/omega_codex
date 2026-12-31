import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.CharacterApproximation.PlacesInTiles
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.ShearsAndPermutations
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG E.Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F}
theorem exists_abs_arrow_le (y y' : Lt) (t : LetterRow g δ → LetterRow g δ → ℤ) : ∃ C : ℕ, ∀ (J : ℕ) [NeZero J] (x x' : LetterRow g δ × Fin J), |arr y y' t x x'| ≤ C :=
  (Finite.exists_le fun p : _ × _ => (t p.1 p.2).natAbs).imp fun C h J _ x x' => by
    rw [arr]; split_ifs
    exacts [(Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (h (_, _))), Nat.cast_nonneg _]
theorem exists_abs_nilpotent_le (m : SignedMove) (B : Mx g ℤ) (μ : Fin (g + g) → ℤ) : ∃ C : ℕ, ∀ (J : ℕ) [NeZero J] (x y : LetterRow g δ × Fin J), |m.nil B μ x y| ≤ C := by
  induction m with
  | nil => exact ⟨0, fun _ _ _ _ => le_rfl⟩
  | cons x m i =>
    obtain ⟨C, i⟩ := i
    simp only [nil_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (exists_abs_arrow_le _ _ _).elim fun T h => ⟨x.1.natAbs * T + C, fun J _ y z => ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (h J y z) (abs_nonneg _))) (i J y z))).trans_eq (by simp)⟩
theorem shear_unimodular_of_eventually_le {m : SignedMove} (o : m.IsAdmissibleMove δ) (w : Fin (g + g) → ℤ) {μ : ℕ → ℕ} (h : ∀ᶠ j in c.UU, μ j ≤ c.Q j ^ c.lam) : IntegralMapPairCondition (c := c) (shE m fun j => (μ j : ℤ) • w) := by
  obtain ⟨C, p⟩ := exists_abs_nilpotent_le (δ := δ) m Φ.E w
  filter_upwards [h, mv_in (c := c) o, c.ν_eq, c.Q_top.eventually_ge_atTop (C + 1)] with j h i e q _
  refine ⟨.of_mul_eq_one (1 - m.nil Φ.E (μ j • w)) (by
    rw [add_mul, mul_sub, mul_sub, nil_mul i i fun x a => (o.2.2 x a).2.2.2.1]; simp), fun x y => ?_⟩
  have a : 1 + μ j * C ≤ l ^ (2 * c.ν j) := by
    have := c.lam_ge
    have u : 1 ≤ c.Q j ^ c.lam := Nat.one_le_pow _ _ (by omega)
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (show c.lam + 1 ≤ 5 * c.lam by omega)).trans e.1)
    rw [pow_succ]; nlinarith
  rw [shE, nil_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (show (1 : ℤ) + μ j * C ≤ _ by exact_mod_cast a))
  · rw [one_apply]; split_ifs <;> simp
  · rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (p _ x y) (Nat.cast_nonneg _)
theorem both_mul_eventually (R : Type) [CommRing R] {h h' : c.IntegralMapPair} (u : IntegralMapPairCondition h) (u' : IntegralMapPairCondition h') : ∀ᶠ j in c.UU, both v R (h * h') j = both v R h' j * both v R h j :=
  (u.and u').mono fun j a => by
    have e : ∀ (S C : Type) [CommRing S] [Fintype C] [DecidableEq C] t, (Aff.lin (((h * h') t j).map (↑)) : Aff _ C S) = .lin ((h t j).map (↑)) * .lin ((h' t j).map (↑)) :=
      fun S C _ _ _ t => by rw [← map_mul]; exact congrArg _ ((Int.castRingHom S).mapMatrix.map_mul _ _)
    rw [E.Cx.both, E.Cx.both, E.Cx.both, e, e, affineActionMatrix_mul, ← mul_kronecker_mul, permutationMatrix_mul_of_isUnit]
    exacts [((a.1 true).1.map (Int.castRingHom _).mapMatrix).map Aff.lin, ((a.2 true).1.map (Int.castRingHom _).mapMatrix).map Aff.lin]
theorem both_map_algebraMap (h : c.IntegralMapPair) (j) : (both v K h j).map (algebraMap K ℂ) = both v ℂ h j := by
  have e : Aff.map (algebraMap K ℂ) (.lin ((h false j).map (↑)) : c.LevelAffineMap j K) = .lin ((h false j).map (↑)) :=
    Aff.ext (by ext; exact map_intCast (algebraMap K ℂ) _) (Matrix.map_zero _ (map_zero _))
  rw [E.Cx.both, E.Cx.both, ← e, ← affineActionMatrix_map, ← permutationMatrix_map (algebraMap K ℂ)]; ext; exact map_mul (algebraMap K ℂ) _ _
theorem eventually_one_le_weight (i : c.WindowInRange v) : ∀ᶠ j in c.UU, 1 ≤ c.wt (Rc.pw v 1) j := (i.wt.and ((c.sc_top (show 2 < 8 by omega)).eventually_gt_atTop 0)).mono fun j a =>
  a.1.1 ▸ Nat.mul_pos (pow_pos (v j).p.2.pos _) a.2
structure Scl (v : Win c.F) (s D : ℕ → ℕ) where
  t : OrderAndTileCount c.b
  et : ℕ → ℝ
  r : ℕ → ℝ
  ok : Bud c.b et ∧ (∀ j, et j ≤ r j) ∧ Lil c.b et r
  big : Lil c.b (s ·) fun j => (t.ρ j * t.m j : ℕ)
  num : ∀ᶠ j in c.UU, t.m j = D j / c.τ j ^ 6 ∧ et j = D j / c.τ j ^ 3 ∧ r j = D j / c.τ j ^ 2 ∧ D j ≤ c.Q j ^ c.lam ∧ 1 ≤ c.τ j ∧ c.τ j ^ 3 ≤ s j ∧
    c.wt (Rc.pw v 1) j * c.τ j ^ 6 ≤ D j ∧ c.b.H₀ j ^ 2 * c.τ j ^ 4 ≤ D j
theorem scale₃ (i : c.WindowInRange v) (hC : 2 * c.h ≤ c.C) {e s D} (t : Thin v e s) (h : Le' (c := c) (c.C + 12) (c.wt (Rc.pw v 1) ·) (D ·)) (h' : Le' (c := c) 4 (D ·) (s ·)) :
    Nonempty (Scl v s D) := by
  have N : ∀ᶠ j in c.UU, (1 ≤ c.τ j ∧ c.τ j ^ (2 * c.h) * c.τ j ^ 12 ≤ D j ∧ c.wt (Rc.pw v 1) j * c.τ j ^ 6 ≤ D j) ∧ D j ≤ s j ∧ s j * c.τ j ≤ c.Q j ^ (2 * k) := by
    filter_upwards [h, h', t.2.2, eventually_one_le_weight i, c.τ_pos] with j h h' t w p
    norm_cast at h h' t
    exact ⟨⟨p, ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right p (by omega))).trans ((Nat.le_mul_of_pos_left _ w).trans h),
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by omega))).trans h⟩, (Nat.le_mul_of_pos_right _ (pow_pos p _)).trans h',
      (Nat.mul_le_mul_left _ (Nat.le_self_pow c.C_pos.ne' _)).trans t⟩
  have τ : Tendsto (fun j => (c.τ j : ℝ)⁻¹) c.UU (𝓝 0) := (tendsto_natCast_atTop_atTop.comp c.τ_top).inv_tendsto_atTop
  have M : ∀ᶠ j in c.UU, c.τ j ^ 12 ≤ D j ∧ c.b.H₀ j ^ 2 * c.τ j ^ 4 ≤ D j ∧ max (c.b.H₀ j ^ 2) (D j / c.τ j ^ 3) = D j / c.τ j ^ 3 ∧ (D j / c.τ j ^ 3 : ℝ) ≤ D j / c.τ j ^ 2 := by
    filter_upwards [N, c.H₀_sq] with j ⟨⟨p, a, _⟩, _⟩ e
    have q : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 p
    have u : ∀ i ≤ 12, c.b.H₀ j ^ 2 * c.τ j ^ i ≤ D j := fun i l => by rw [e]; exact_mod_cast (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p l)).trans a
    exact ⟨(Nat.le_mul_of_pos_left _ (pow_pos p _)).trans a, u 4 (by omega), max_eq_right ((le_div_iff₀ (by positivity)).2 (u 3 (by omega))),
      by gcongr; omega⟩
  refine ⟨⟨⟨fun j => max 1 (D j / c.τ j ^ 6), fun j => max 1 (s j * c.τ j), fun j => by positivity, 8 * k, ?_⟩, fun j => max (c.b.H₀ j ^ 2) (D j / c.τ j ^ 3),
    fun j => max (max (c.b.H₀ j ^ 2) (D j / c.τ j ^ 3)) (D j / c.τ j ^ 2), ⟨fun _ => le_max_left _ _, fun _ => le_max_left _ _, τ.congr' ?_⟩,
    squeeze_zero' (.of_forall fun j => by positivity) ?_ τ, ?_⟩⟩
  · filter_upwards [N, c.eventually_logScale_le₂, c.H₀_ge, c.Q_top.eventually_gt_atTop 0] with j ⟨⟨p, _⟩, a, a'⟩ u w q
    have o : 1 ≤ c.Q j ^ (2 * k) := Nat.one_le_pow _ _ q
    have := Nat.mul_le_mul (max_le o a') (max_le o ((Nat.div_le_self (D j) (c.τ j ^ 6)).trans (a.trans ((Nat.le_mul_of_pos_right _ p).trans a'))))
    refine (Real.log_le_log (by positivity) (Nat.cast_le.2 this)).trans ?_
    have q : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 p
    have : c.lg j ≤ 2 * c.b.H₀ j := by nlinarith
    rw [← pow_add, Nat.cast_pow, Real.log_pow]; push_cast
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
  · filter_upwards [M, c.τ_pos] with j a p
    have : (0 : ℝ) < D j := Nat.cast_pos.2 ((pow_pos p _).trans_le a.1)
    rw [a.2.2.1, max_eq_right a.2.2.2]; field_simp
  · filter_upwards [c.τ_pos] with j p
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.2 p)]
    exact_mod_cast (le_max_right 1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · filter_upwards [N, M, c.Q_top.eventually_gt_atTop 0] with j ⟨⟨p, _, w⟩, a, a'⟩ u q
    have := c.lam_ge
    exact ⟨max_eq_right ((Nat.le_div_iff_mul_le (pow_pos p _)).2 ((one_mul _).trans_le ((Nat.pow_le_pow_right p (by omega)).trans u.1))), u.2.2.1,
      by rw [u.2.2.1, max_eq_right u.2.2.2], (a.trans ((Nat.le_mul_of_pos_right _ p).trans a')).trans (Nat.pow_le_pow_right q (by omega)), p,
      ((Nat.pow_le_pow_right p (by omega)).trans u.1).trans a, w, u.2.1⟩

end TranscendenceDegreeOne.E
