import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Gluing.ConnectedLine

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.U.V
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]
theorem transcendental_of_derivation_ne_zero {D : Derivation (Qb p) F F} {x : F} (h : D x ≠ 0) : Transcendental (Qb p) x := fun a => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  exact h (D.map_algebraMap c)

theorem isAlgebraic_adjoin_simple_of_on_cubic {f : Cubic (Qb p)} {x y : F} (o : LiesOnCubicCurve (f.map (algebraMap _ _)) x y) (h : Algebra.IsAlgebraic (adjoin (Qb p) {x, y}) F) : Algebra.IsAlgebraic (Qb p)⟮x⟯ F := by
  have m : y ^ 2 ∈ (Qb p)⟮x⟯ := by
    rw [o.2.2, Cubic.map_toPoly, Polynomial.eval_map_algebraMap]
    exact algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
  have i : IsIntegral (Qb p)⟮x⟯ y := .of_pow two_pos (isIntegral_algebraMap (x := (⟨_, m⟩ : (Qb p)⟮x⟯)))
  have := isAlgebraic_adjoin_simple i
  have : Algebra.IsAlgebraic (Qb p)⟮x⟯⟮y⟯ F := by
    rw [← adjoin_simple_adjoin_simple] at h
    exact h
  exact .trans _ (Qb p)⟮x⟯⟮y⟯ _

theorem exists_intermediate_radius_sq {b c ϱ : Qb p} (hb : ‖b‖ < ‖ϱ‖) (hc : ‖c‖ < ‖ϱ‖ ^ 2) : ∃ l : Qb p, ‖b‖ < ‖l‖ ^ 2 ∧ ‖c‖ < ‖l‖ ^ 4 ∧ ‖l‖ ^ 2 < ‖ϱ‖ := by
  obtain ⟨g, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  rw [norm_pow] at hc ⊢
  replace hc := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hc
  obtain ⟨u, u1, u2, u3⟩ : ∃ u : Qb p, ‖b‖ ≤ ‖u‖ ∧ ‖g‖ ≤ ‖u‖ ∧ ‖u‖ < ‖ϱ‖ := (le_total ‖b‖ ‖g‖).elim (fun h => ⟨g, h, le_rfl, hc⟩) fun h => ⟨b, le_rfl, h, hb⟩
  obtain ⟨w, w1, w2⟩ := SenTheoryCharts.exists_norm_between₂ u3
  obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  rw [norm_pow] at w1 w2
  exact ⟨l, u1.trans_lt w1, (pow_lt_pow_left₀ (u2.trans_lt w1) (norm_nonneg _) two_ne_zero).trans_eq (by ring), w2⟩
end

theorem dy_of_h0_db_dr_ex (_ : T.B.H0) (db : EllipticAuxiliaryLemma) (dr : EllipticTowerStatement) (ex : CirclesExist) : UnramifiedRootsLemma := by
  intro p hp F _ _ v D₁ L odd hv hc f x y X ϖ ρ on hL al d1 dp ϱ k g hg rfl pρ k0 H l
  obtain ⟨D, dx, l⟩ : ∃ D : Derivation (Qb p) F F, D x = 1 ∧ v (D g / g / D X - algebraMap _ _ ϱ) < ‖ϱ‖ := by
    refine ⟨(D₁ x)⁻¹ • D₁, inv_mul_cancel₀ d1, ?_⟩
    rwa [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc, mul_div_mul_left _ _ (inv_ne_zero d1)]
  have d0 : D x ≠ 0 := dx ▸ one_ne_zero
  have dL : D x ∈ L := dx ▸ one_mem L
  obtain ⟨-, -, -, dX, sm⟩ := (db p F v D L odd hv hc f x y X ϖ _ on hL al d0 dp).1 dL
  obtain ⟨W, dk, sz⟩ := dr p F v D L odd hv hc f x y X ϖ _ on hL al d0 dp dL 0 (by simp)
  obtain ⟨e, gs, vx, ρ1, fb, fc, fd⟩ := dp
  have ϖ0 : ϖ ≠ 0 := fun o => by simp [o] at vx
  obtain ⟨κ, k1, k2, k3⟩ := exists_intermediate_radius_sq (b := f.b * ϖ ^ 2) (c := f.c * ϖ ^ 4) (by simpa using fb) (by simpa using fc)
  have κ0 : κ ≠ 0 := fun o => by simpa [o] using (norm_nonneg _).trans_lt k1
  have κp := norm_pos_iff.2 κ0
  have κ1 : ‖κ‖ < 1 := (pow_lt_one_iff_of_nonneg κp.le two_ne_zero).1 (k3.trans_le ρ1)
  obtain ⟨Ω, _, _, _, w, hw, wc, ex⟩ := ex p F
  obtain ⟨ι, dp⟩ := ex f x y (ϖ / κ) 1 on (transcendental_of_derivation_ne_zero d0) (isAlgebraic_adjoin_simple_of_on_cubic on (hL ▸ al)) (div_ne_zero ϖ0 κ0) le_rfl
    (by rw [norm_div, div_pow, ← mul_div_assoc, div_lt_one (by positivity)]; simpa using k1)
    (by rw [norm_div, div_pow, ← mul_div_assoc, one_pow, div_lt_one (by positivity)]; simpa using k2) fd
  rw [← e, smul_smul, inv_div, div_mul_cancel₀ _ ϖ0, Algebra.smul_def] at dp
  have hc₀ : ∀ c : Qb p, w.comp ι.injective (algebraMap _ F c) = ‖c‖ := fun c => (congrArg w (ι.commutes c)).trans (wc c)
  obtain ⟨W₀, dk₀, sz₀⟩ := dr p F _ D L odd (fun a b => (congrArg w (map_add ι a b)).trans_le (hw _ _)) hc₀ f x y _ _ _ on hL al d0 dp dL 0 (by simp)
  rw [map_zero, sub_zero] at dk dk₀
  obtain ⟨φ, K⟩ := gs_absoluteValue_property hc gs dk
  obtain ⟨φ₀, K₀⟩ := gs_absoluteValue_property hc₀ dp.2.1 dk₀
  have le := abv_le_one_of_larger_disc K₀ K (fun V hV => by
    obtain ⟨pl, c, c', c1, c2, c3, c4⟩ := (sz V).1 hV
    rw [sub_zero] at c1
    refine (sz₀ V).2 ⟨pl, κ * c, c', by rw [sub_zero, norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left κp.le κ1 c1.le, by rwa [← mul_assoc, div_mul_cancel₀ _ κ0], ?_, c4⟩
    rwa [map_mul, ← mul_sub, map_mul, valuation_algebraMap_eq_one_of_Pl pl κ0, one_mul]) κ1.le
  obtain ⟨h, hh, μ, a, μ1, e1⟩ := K₀.unit (pow_ne_zero k hp.out.ne_zero) g hg H
  refine ⟨h, hh, ?_⟩
  have vX : v X = 1 := by simpa using gs 0
  have EL : (algebraMap _ _ κ * X) ^ 2 * a.1 ∈ L := mul_mem (pow_mem K₀.sL 2) ((K₀.mem _).1 a.2).1
  have vE : v ((algebraMap _ _ κ * X) ^ 2 * a.1) < ‖ϱ‖ := by
    rw [map_mul, map_pow, map_mul, hc, vX, mul_one]
    exact (mul_le_of_le_one_right (by positivity) (le a)).trans_lt k3
  rw [← mul_assoc, ← map_mul] at e1
  have ν1 : ‖μ * κ‖ < 1 := by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right μ1 κp.le κ1
  generalize (algebraMap _ _ κ * X) ^ 2 * a.1 = E at EL vE e1
  generalize μ * κ = ν at ν1 e1
  have ad : ∀ {a b : F} {r : ℝ}, v a < r → v b < r → v (a + b) < r := fun h1 h2 => (hv _ _).trans_lt (max_lt h1 h2)
  have ρ0 : 0 < ‖ϱ‖ := (v.nonneg _).trans_lt vE
  have dl : ∀ a ∈ L, v (D a / D X) ≤ v a := fun a ha => by
    rw [map_div₀]; exact (div_le_iff₀ (v.pos dX)).2 (sm a ha).2
  have u1 : v (algebraMap _ _ ν * X + E) < 1 := ad (by rwa [map_mul, hc, vX, mul_one]) (vE.trans_le ρ1)
  have u2 : v (g * h ^ p ^ k) ≤ 1 := by
    rw [e1, add_assoc]; exact (hv _ _).trans (max_le (map_one v).le u1.le)
  have u0 : g * h ^ p ^ k ≠ 0 := fun o => by
    rw [o, add_assoc, eq_comm, add_eq_zero_iff_neg_eq] at e1
    simp [← e1] at u1
  have g0 := left_ne_zero_of_mul u0
  have h0 : h ≠ 0 := fun o => by simp [o, hp.out.ne_zero] at u0
  have vp : v ((p ^ k : ℕ) * (D h / D X / h)) < ‖ϱ‖ := by
    have e : v p = (p : ℝ)⁻¹ := by
      rw [← map_natCast (algebraMap (Qb p) _), hc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
    rw [map_mul, Nat.cast_pow, map_pow, map_div₀]
    exact (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (dl h hh) (v.nonneg _))).trans_lt
      ((pow_le_of_le_one (v.nonneg _) (e ▸ (pρ.le.trans ρ1)) k0).trans_lt (e ▸ pρ))
  have e2 := congrArg D e1
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 (pow_pos hp.out.pos k)
  rw [hq] at e1 e2 u2 vp ⊢
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, D.map_one_eq_zero, D.map_algebraMap, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, add_zero, zero_add] at e2
  have e3 : algebraMap _ F ν - algebraMap _ F ϱ = g * h ^ (q + 1) * (D g / g / D X - algebraMap _ _ ϱ + (q + 1 : ℕ) * (D h / D X / h)) +
      algebraMap _ _ ϱ * (algebraMap _ _ ν * X + E) + -(D E / D X) := by
    rw [show algebraMap _ _ ν * X + E = g * h ^ (q + 1) - 1 by rw [e1]; ring, show D E = _ from (sub_eq_of_eq_add' e2).symm]
    field_simp
    ring
  have v3 : v (algebraMap _ F ν - algebraMap _ F ϱ) < ‖ϱ‖ := by
    rw [e3]
    refine ad (ad ?_ ?_) (by rw [v.map_neg]; exact (dl E EL).trans_lt vE)
    · rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) u2).trans_lt (ad l vp)
    · rw [map_mul, hc]; exact mul_lt_of_lt_one_right ρ0 u1
  rw [e1, Algebra.smul_def, show ∀ n r : F, 1 + n * X + E - 1 - r * X = (n - r) * X + E from fun _ _ => by ring]
  exact ad (by rwa [map_mul, vX, mul_one]) vE
end ProPGrothendieck.CurveTowers.U.M
