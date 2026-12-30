import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.GateReduction
import Gln.GaussianModel.FiniteCovers.GenericPrime.CellTests.TwistedTest
import Gln.GaussianModel.FiniteCovers.Probes.Crossing

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives Isolation Probes MeasureTheory Set Real
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {c : Comb} {m m' : Mark P} {R ε' : ℝ}

theorem bar_lawSupportedIn_grid (b : ℕ) (y : L.SubspaceFlag) : (bar b y).LawSupportedIn ((fun k : ℕ => toleranceBound b * k - b) '' Iic (2 * b ^ 9)) :=
  lawSupportedIn_comp _ _ ((finite_Iic _).image _).measurableSet fun x =>
    ⟨(Finset.univ.filter (threshold b · ≤ x)).card, (Finset.card_le_univ _).trans (by simp), by simp [barFun]⟩

theorem IsMark.hasFiniteBoundedLaw_of_isMark (h : IsMark c R ε' m) (z) : (m.y z).HasFiniteBoundedLaw c.b :=
  h.bar z ▸ ⟨c.b_pos.le, ⟨_, (finite_Iic _).image _, bar_lawSupportedIn_grid ..⟩, bar_lawSupportedIn_Icc _⟩

theorem mean_jet {w : ℕ} {ψ : Z → ℝ} (F : Fibred (P.K w) ψ w P.IsSubspaceOfW) (p : 0 < mass ψ) {y : L.SubspaceFlag} (h : y.In P.IsSubspaceOfW) : (y.map (jet (P.K w ψ))).mean = y.mean := by
  rw [← F.cellFlag_const, F.mean_cellFlag (.const h), meanOver_const p]

theorem exists_place {S : ℝ} {H} (h : P.Mostly S H) {p} (g : p ∈ P.good) {A : Set L.Place} (l : S < log p * (placesOver P.D p).real A) :
    ∃ᵐ v ∂placesOver P.D p, v ∈ A ∧ H p v := fun n => by
  have := h {p} (by simpa)
  rw [Finset.sum_singleton] at this
  exact (this.trans_lt l).not_ge (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (n.mono fun v k a b => k ⟨a, b⟩))) (log_natCast_nonneg _))

variable (P) in
theorem pair_onFibre_le_pair_marking_add : ∃ C : ℕ, ∀ ⦃c : Comb⦄ ⦃k : Fin c.J → Mark P⦄ ⦃t Q R i p T A h ε x y⦄ ⦃m m' : Mark P⦄ ⦃τ⦄, IsTest c i p T A h (c.b * toleranceBound c.b) ε x y m m' τ →
    c.IsBoundedMarkedComb k t Q R h (c.ξ i + log p) → ThinStripHypotheses c.w (c.h i) h (c.ξ i) c.ℓ (toleranceBound c.b) Q → k i = c.free → IsMark c R (Q⁻¹ ^ 10) m → IsMark c R (Q⁻¹ ^ 10) m' →
    p ∈ P.good → 6 * (R * Q ^ C) < log p * (placesOver P.D p).real {v | P.θ (p, v) ∈ A} → ε ≤ toleranceBound c.b * (c.h i * c.ℓ) →
    pair ((c.marking k t).on c.w (c.tooth i)) (cellFlag _ _ m.y) +
      pair ((c.marking k t).on c.w (strip h (c.ξ i + log p) c.ℓ)) (cellFlag (P.K c.w) _ fun z => onFibre P c.w (τ z)) ≤
        pair ((c.marking k t).on c.w (c.tooth i)) (cellFlag _ _ m'.y) + C / c.b := by
  obtain ⟨C₁, crossing⟩ := P.crossing_pair
  obtain ⟨C₂, layers⟩ := P.layers_pair
  refine ⟨30 * C₁ + 16 * C₂ + 82, fun c k t Q R i p E A h ε x y m m' τ I T thin free M M' good large small => ?_⟩
  have b := c.b_pos
  have b1 : (1 : ℝ) ≤ c.b := by exact_mod_cast b
  have δ := tolerance_pos₂ (b := c.b) (by exact_mod_cast b)
  have q := T.bounded.pos
  have R1 := T.one_le
  have pw {n} (l : n ≤ 30 * C₁ + 16 * C₂ + 82) : R * Q ^ n ≤ R * Q ^ (30 * C₁ + 16 * C₂ + 82) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [T.bounded.large]) l) (by linarith)
  obtain ⟨colour, gates⟩ := I.gates
  let X := {u : Z × Z // Z.pos u.1 ∈ c.interval i ∧ u.2 ∈ A}
  have : Nonempty X := by
    obtain ⟨v, a⟩ : {v | P.θ (p, v) ∈ A}.Nonempty := nonempty_iff_ne_empty.2 fun e => large.not_ge (by simp only [e, measureReal_empty, mul_zero]; positivity)
    exact ⟨⟨(Z.real (c.ξ i + c.ℓ / 2), _), by simp [c.ℓ_pos], a⟩⟩
  let r := Function.invFun fun u : X => colour u.1.1 u.1.2
  have first {m : Mark P} (M : IsMark c R (Q⁻¹ ^ 10) m) := crossing (b := c.b ^ 3) (σ := 2 ^ 2) thin R1
    (c.w_le.trans (by have : (2 : ℝ) ≤ c.b := mod_cast c.two_le; nlinarith [mul_le_mul this this zero_le_two b.le])) (c.free_tooth free le_rfl) T.cost m.cellIn
    (fun z => pow_le_pow_left₀ (by simp) (M.norm z) 2) (M.cheap i)
  have few (z) := few_onFibre_of_few (P := P) (w := c.w) (I.light z).few
  have second (j) := layers (y := ![m.y (r j).1.1, onFibre P c.w (τ ((r j).1.1 * (r j).1.2))]) thin R1 b1
    (Fin.forall_fin_two.2 ⟨(M.hasFiniteBoundedLaw_of_isMark _).lawSupportedInIcc, (few _).lawSupportedInIcc⟩) fun n => ⟨_, (dist_self _).trans_le (by positivity), by
      revert n
      refine Fin.forall_fin_two.2 ⟨fun t => (M.bdl _ t).imp_right (·.trans R1), fun t => ?_⟩
      have := P.neutral_of_const (P.const_Γ c.w (τ ((r j).1.1 * (r j).1.2) t))
      rw [← onFibre_apply (I.light _).few] at this
      exact ⟨this.1, this.2.trans_le (by linarith)⟩⟩
  obtain ⟨v, ⟨mem, ⟨one, two⟩, fixed⟩, at', fibred⟩ := ((exists_place (((first M).and (first M')).and (.forall (s := .univ) fun j _ => second j)) good
    (lt_of_le_of_lt (by simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_prop]; push_cast; linarith [pw (n := C₁) (by omega), pw (n := C₂) (by omega)])
      large)).and_eventually ((P.ae_at good).and (P.ae_fibred good))).exists
  replace one := one 1 one_pos
  replace two := two 1 one_pos
  replace fixed (j) := fixed j (Finset.mem_univ _) 1 one_pos
  rw [Nat.cast_one, one_mul] at one two fixed
  rw [pow_one] at one two
  have half : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast p.2.two_le))
  have W := I.below T.mem
  have pos {z : Z} {ξ} (k : strip h ξ c.ℓ z ≠ 0) : Z.pos z ∈ Ioo ξ (ξ + c.ℓ) := mem_of_indicator_ne_zero (s := Z.pos ⁻¹' _) k
  have back {z : Z} (k : strip h (c.ξ i + log p) c.ℓ z ≠ 0) : Z.pos (z * (P.θ (p, v))⁻¹) ∈ c.interval i := by
    rw [Z.pos_mul, Z.pos_inv, P.pos_θ]; exact ⟨by linarith [(pos k).1], by linarith [(pos k).2]⟩
  have F := fibred (w := c.w) (c.ξ i + log p) W.profile (by linarith [W.width]) (fun z k => ⟨(pos k).1, by linarith [(pos k).2, c.ℓ_le_half]⟩)
    ((c.h i - h) * exp (c.ξ i) * log p * P.D.ord p v) (by
      have := at'.ord_pos
      have : 0 < c.h i - h := by nlinarith [thin.thin.2, c.h_pos i, pow_le_pow_left₀ δ.le thin.η_le 2]
      positivity)
  replace mem : P.θ (p, v) ∈ A := mem
  clear at' fibred first second crossing layers
  generalize (c.h i - h) * exp (c.ξ i) * log p * P.D.ord p v = a at one two fixed F
  generalize P.θ (p, v) = θ at one two mem back
  generalize (strip h (c.ξ i + log p) c.ℓ : Z → ℝ) = β at one two fixed F W back ⊢
  have sp := isSpec_redJets v a (P.K c.w β)
  have W' : Below P c.w (c.tooth i) c.b τ :=
    ⟨c.isOpenProfile_tooth i, c.mass_tooth_pos i, by rw [c.mass_tooth]; push_cast; linarith [c.mass_le_one i], I.stepwise, I.light⟩
  have third := W.pair_reduced_le F (m.cellIn.mul_right θ⁻¹) (fun _ => M.hasFiniteBoundedLaw_of_isMark _) (fun j => m.y (r j).1.1) (fun j => (r j).1.1 * (r j).1.2) (fun _ => ⟨m.inW _, M.hasFiniteBoundedLaw_of_isMark _⟩)
    (κ := c.b * toleranceBound c.b - y) (e := C₂ * c.b * (c.b * toleranceBound c.b) + toleranceBound c.b) (ε := ε) (fun j => by
      obtain ⟨κ, l, meets⟩ := I.audible (r j).2.1 _ (r j).2.2
      have := le_of_abs_le (fixed j (fun n => reduced P c.w β v a (![m.y (r j).1.1, onFibre P c.w (τ ((r j).1.1 * (r j).1.2))] n)) 0 le_rfl
        (Fin.forall_fin_two.2 ⟨(((M.hasFiniteBoundedLaw_of_isMark _).map _).map _).lawSupportedInIcc, (((few _).map _).map _).lawSupportedInIcc⟩) (fun _ _ => (redMap v a).mono le_sup_left)
        (Fin.forall_fin_two.2 ⟨by simp [sp.mean, mean_jet W.fibred W.pos (m.inW _), mean_jet W'.fibred W'.pos (m.inW _)], by simp [sp.mean, W.mean_eq, W'.mean_eq]⟩))
      have up := (meets W'.profile W'.pos W'.width).2
      have : ε / mass (c.tooth i : Z → ℝ) ≤ toleranceBound c.b := by rwa [div_le_iff₀ W'.pos, c.mass_tooth]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
      exact ⟨κ, l, meets, by linarith⟩)
    fun z n => ⟨colour (z * θ⁻¹) θ, by
      simpa only [inv_mul_cancel_right] using gates _ _ (back n) (r _).2.1 θ mem _ (r _).2.2
        (Function.invFun_eq (f := fun u : X => colour u.1.1 u.1.2) ⟨⟨(_, θ), back n, mem⟩, rfl⟩).symm⟩
  have norm {m : Mark P} {x} (l : ∀ {z}, Z.pos z ∈ c.interval i → ‖m.y z‖ ^ 2 ≤ x) := (W.fibred.norm_cellFlag (m.cellIn.mul_right θ⁻¹)).trans_le
    (meanOver_le W.profile W.pos ((m.stepwise.mul_right θ⁻¹).comp (‖·‖ ^ 2)) (.of_forall fun z n => l (back n)))
  have next := (W.le_pair (m'.cellIn.mul_right θ⁻¹) (a := -(c.b * toleranceBound c.b)) (ε := ε) fun z n => by
    simpa only [inv_mul_cancel_right] using I.next (back n) θ mem).trans (sp.pair_le ..)
  have marks := ((le_meanOver W.profile W.pos ((m.stepwise.mul_right θ⁻¹).map₂ (m'.stepwise.mul_right θ⁻¹) pair) (.of_forall fun z n => (I.marks (back n)).2.2)).trans_eq
    (W.fibred.pair_cellFlag (m.cellIn.mul_right _) (m'.cellIn.mul_right _)).symm).trans (sp.pair_le ..)
  have last := (pair_add_pair_sub_le (((c.marking k t).on c.w β).map (redJets v a _)) ((cellFlag (P.K c.w) β fun z => m.y (z * θ⁻¹)).map (redJets v a _))
    ((cellFlag (P.K c.w) β fun z => onFibre P c.w (τ z)).map (redJets v a _)) ((cellFlag (P.K c.w) β fun z => m'.y (z * θ⁻¹)).map (redJets v a _))).trans
    (mul_le_mul (b := 2 * (c.b : ℝ)) (d := (8 * C₂ + 41) / c.b ^ 2) (by rw [sp.norm]; exact (Marking.norm_on_le ..).trans_eq c.mass_profile) (sqrt_le_iff.2 ⟨by positivity, by
      refine le_trans (b := (8 * C₂ + 41) * (c.b ^ 2 * toleranceBound c.b)) ?_ ?_
      · simp only [defect, sp.norm]
        have u : toleranceBound c.b ≤ c.b * toleranceBound c.b := le_mul_of_one_le_left δ.le b1
        linarith [norm fun h => (I.marks h).1, norm fun h => (I.marks h).2.1, W.norm_le I.norm, mul_le_mul_of_nonneg_left u b.le,
          mul_le_mul_of_nonneg_left (small.trans (mul_le_of_le_one_right δ.le (c.mass_le_one i))) (sq_nonneg (c.b : ℝ)),
          show ((Fintype.card (Prop × Prop) : ℕ) : ℝ) * (C₂ * c.b * (c.b * toleranceBound c.b) + toleranceBound c.b) = 4 * (C₂ * c.b * (c.b * toleranceBound c.b) + toleranceBound c.b) by norm_num]
      · rw [div_pow, ← pow_mul, div_eq_mul_inv]
        exact mul_le_mul (le_self_pow₀ (by linarith [C₂.cast_nonneg (α := ℝ)]) two_ne_zero) (c.pow_mul_tol_le (by simp)) (by positivity) (by positivity)⟩)
      (sqrt_nonneg _) (by positivity))
  have error : (c.w * 2 ^ 2 / c.b ^ 3 + c.b ^ 3 * (c.b ^ 3 * toleranceBound c.b + c.h i * c.ℓ) : ℝ) ≤ 15 / c.b := by
    have u : (c.w * 2 ^ 2 / c.b ^ 3 : ℝ) ≤ 12 / c.b := by field_simp; nlinarith [c.w_le]
    linear_combination u + c.pow_mul_tol_le (i := 6) (j := 1) (by simp) + 2 * c.pow_mul_tol_le (i := 4) (j := 1) (by simp) +
      mul_le_mul_of_nonneg_left (c.mass_le i) (pow_pos b 3).le
  rw [show 2 * (c.b : ℝ) * ((8 * C₂ + 41) / c.b ^ 2) = (16 * C₂ + 82) / c.b by field_simp; ring] at last
  push_cast
  linear_combination last + neg_le_of_abs_le one + le_of_abs_le two + 2 * mul_le_mul_of_nonneg_left error C₁.cast_nonneg +
    sp.pair_le ((c.marking k t).on c.w β) (cellFlag _ _ fun z => onFibre P c.w (τ z))

end FiniteCoverTheory.Generic
