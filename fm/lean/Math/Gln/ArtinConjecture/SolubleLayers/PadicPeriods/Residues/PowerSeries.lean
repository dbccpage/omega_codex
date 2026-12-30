import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.ShnirelmanIntegral
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase
set_option linter.unusedSectionVars false
variable {C σ : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [Fintype σ] [DecidableEq σ]
  {r r' : ℝ} {a b : MvPowerSeries σ C} {z w : σ → C}

def mo (z : σ → C) (m : σ →₀ ℕ) : C := ∏ i, z i ^ m i

theorem sumAt_eq : sumAt a z = ∑' m, a.coeff m * mo z m := by simp [sumAt, mo]

theorem norm_monomial_le_pow_degree₂ (h : ‖z‖ ≤ r) (m) : ‖mo z m‖ ≤ r ^ m.degree := by
  rw [mo, norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [norm_pow]; gcongr with i; exact (norm_le_pi_norm z i).trans h

theorem norm_term (h : ‖z‖ ≤ r) (c : C) (m) : ‖c * mo z m‖ ≤ ‖c‖ * r ^ m.degree := by
  rw [norm_mul]; gcongr; exact norm_monomial_le_pow_degree₂ h m

theorem monomial_smul_eq_pow_degree_mul (t : C) (m) : mo (t • z) m = t ^ m.degree * mo z m := by
  simp [mo, mul_pow, Finset.prod_mul_distrib, Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]

theorem hasSum_at (h : ConvOn r a) (hz : ‖z‖ ≤ r) : HasSum (fun m => a.coeff m * mo z m) (sumAt a z) := by
  rw [sumAt_eq]; exact (summable_of_le h fun m => norm_term hz _ m).hasSum

theorem conv_mono (h : ConvOn r a) (h0 : 0 ≤ r') (k : r' ≤ r) : ConvOn r' a :=
  squeeze_zero (fun _ => by positivity) (fun _ => by gcongr) h

theorem conv_add (h0 : 0 ≤ r) (c : C) (ha : ConvOn r a) (hb : ConvOn r b) : ConvOn r (c • a + b) := by
  refine squeeze_zero (fun _ => by positivity) (fun m => ?_) (by simpa using (Tendsto.const_mul ‖c‖ ha).add hb)
  rw [← mul_assoc, ← add_mul, ← norm_mul]; gcongr; exact norm_add_le _ _

theorem sumAt_add (c : C) (ha : ConvOn r a) (hb : ConvOn r b) (hz : ‖z‖ ≤ r) :
    sumAt (c • a + b) z = c * sumAt a z + sumAt b z := by
  rw [← (((hasSum_at ha hz).mul_left c).add (hasSum_at hb hz)).tsum_eq, sumAt_eq]; simp [add_mul, mul_assoc]

theorem conv_zero : ConvOn r (0 : MvPowerSeries σ C) := by simp [ConvOn, tendsto_const_nhds]
@[simp] theorem sumAt_zero : sumAt 0 z = 0 := by simp [sumAt]

theorem conv_bdd (h : ConvOn r a) : ∃ M, 0 ≤ M ∧ ∀ m, ‖a.coeff m‖ * r ^ m.degree ≤ M := by
  obtain ⟨M, hM⟩ := Tendsto.bddAbove_range_of_cofinite h
  exact ⟨max M 0, by simp, fun m => le_max_of_le_left (hM ⟨m, rfl⟩)⟩

theorem conv_of_bdd {M} (h : ∀ m, ‖a.coeff m‖ * r ^ m.degree ≤ M) (h0 : 0 ≤ r) : ConvOn (r * 2⁻¹) a := by
  have : Tendsto (fun m : σ →₀ ℕ => m.degree) cofinite atTop := tendsto_atTop.2 fun N =>
    (Finsupp.finite_of_degree_le N).subset fun m (h : ¬ N ≤ m.degree) => (not_le.1 h).le
  refine squeeze_zero (g := fun m => M * 2⁻¹ ^ m.degree) (fun _ => by positivity) (fun m => ?_) ?_
  · rw [mul_pow, ← mul_assoc]; gcongr; exact h m
  · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp this).const_mul M

theorem prod_ind {A : Type} [CommMonoid A] (Q : A → ℕ → Prop) {x : σ → A} (h1 : Q 1 0)
    (h : ∀ y n i, Q y n → Q (x i * y) (n + 1)) (m : σ →₀ ℕ) : Q (∏ i, x i ^ m i) m.degree := by
  rw [Finsupp.degree_eq_sum]
  induction (Finset.univ : Finset σ) using Finset.induction with
  | empty => exact h1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    induction m i with
    | zero => simpa
    | succ k ih => rw [pow_succ', mul_assoc, add_right_comm]; exact h _ _ _ ih

theorem conv_lip (h : ConvOn r a) (h0 : 0 < r) :
    ∃ M, 0 ≤ M ∧ ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r → ‖sumAt a z - sumAt a w‖ ≤ M * ‖z - w‖ := by
  obtain ⟨M, M0, hM⟩ := conv_bdd h
  refine ⟨M / r, by positivity, fun z w hz hw => ?_⟩
  rw [← ((hasSum_at h hz).sub (hasSum_at h hw)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun m => ?_
  have := (prod_ind (x := fun i => (z i, w i)) (fun y n => ‖y.1‖ ≤ r ^ n ∧ ‖y.1 - y.2‖ ≤ r ^ n * (‖z - w‖ / r))
    (by simp; positivity) (fun y n i ⟨k, k'⟩ => by
      have hz := (norm_le_pi_norm z i).trans hz
      have hw := (norm_le_pi_norm w i).trans hw
      refine ⟨by rw [Prod.fst_mul, norm_mul, pow_succ']; gcongr, norm_sub_le_trans_ultrametric₂ (b := w i * y.1) ?_ ?_⟩
      · calc _ = ‖(z - w) i‖ * ‖y.1‖ := by simp [← sub_mul]
          _ ≤ ‖z - w‖ * r ^ n := by gcongr; exact norm_le_pi_norm _ i
          _ = _ := by field_simp; ring
      · rw [Prod.snd_mul, ← mul_sub, norm_mul, pow_succ', mul_assoc]; gcongr) m).2
  simp only [Prod.fst_prod, Prod.snd_prod, Prod.pow_mk] at this
  calc _ ≤ ‖a.coeff m‖ * r ^ m.degree * (‖z - w‖ / r) := by rw [← mul_sub, norm_mul, mul_assoc]; gcongr; exact this
    _ ≤ M * (‖z - w‖ / r) := by gcongr; exact hM m
    _ = _ := by ring

def affPow (g : Matrix σ σ C) (w : σ → C) (m : σ →₀ ℕ) : MvPolynomial σ C :=
  ∏ i, (∑ j, .C (g i j) * .X j + .C (w i)) ^ m i

theorem exists_subst (h : ConvOn r a) (h0 : 0 < r) {g : Matrix σ σ C} (hg : ∀ i j, ‖g i j‖ ≤ 1) (hw : ‖w‖ ≤ r) :
    ∃ b, ConvOn r b ∧ (∀ z, ‖z‖ ≤ r → sumAt a (g *ᵥ z + w) = sumAt b z) ∧
      ∀ k, b.coeff k = ∑' m, a.coeff m * (affPow g w m).coeff k := by
  have G m : ∀ k, ‖(affPow g w m).coeff k‖ ≤ r ^ m.degree / r ^ k.degree := by
    refine prod_ind (fun (P : MvPolynomial σ C) n => ∀ k, ‖P.coeff k‖ ≤ r ^ n / r ^ k.degree) (fun k => ?_) (fun P n i ih k => ?_) m
    · refine (congrArg norm (MvPolynomial.coeff_one k)).trans_le ?_; split
      · subst k; simp
      · rw [norm_zero]; positivity
    · simp only [add_mul, Finset.sum_mul, mul_assoc, MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      refine norm_add_le_of_le_ultrametric₄ (norm_sum_le_of_le_ultrametric (by positivity) fun j _ => nmul (hg i j) ?_) ?_
      · rw [MvPolynomial.coeff_X_mul']; split
        · next hj =>
          refine (ih _).trans_eq ?_
          conv_rhs => rw [← Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hj), map_add, Finsupp.degree_single,
            pow_succ, pow_succ, mul_div_mul_right _ _ h0.ne']
        · rw [norm_zero]; positivity
      · rw [norm_mul, pow_succ', mul_div_assoc]; gcongr; exacts [(norm_le_pi_norm w i).trans hw, ih k]
  let c (x : (σ →₀ ℕ) × (σ →₀ ℕ)) := a.coeff x.1 * (affPow g w x.1).coeff x.2
  have N : ∀ δ > 0, ∀ᶠ x in cofinite, ‖c x‖ * r ^ x.2.degree ≤ δ := fun δ hδ => by
    refine ((eventually_cofinite.1 (Tendsto.eventually_le_const hδ h)).biUnion fun m _ =>
      (affPow g w m).support.finite_toSet.image (m, ·)).subset fun x (hx : ¬ _ ≤ _) => Set.mem_biUnion (x := x.1)
        (fun k => hx (le_trans ?_ k)) ⟨x.2, MvPolynomial.mem_support_iff.2 fun e => hx (by simp [c, e, hδ.le]), rfl⟩
    rw [norm_mul, mul_assoc]; gcongr; exact (le_div_iff₀ (by positivity)).1 (G _ _)
  obtain ⟨b, hb⟩ : ∃ b : MvPowerSeries σ C, ∀ k, b.coeff k = ∑' m, c (m, k) := ⟨fun k => ∑' m, c (m, k), fun _ => rfl⟩
  refine ⟨b, (null_iff fun _ => by positivity).2 fun δ hδ => ?_, fun z hz => ?_, hb⟩
  · filter_upwards [((eventually_cofinite.1 (N δ hδ)).image Prod.snd).eventually_cofinite_notMem] with k hk
    rw [hb, ← le_div_iff₀ (by positivity)]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun m =>
      (le_div_iff₀ (by positivity)).2 (by_contra fun e => hk ⟨(m, k), e, rfl⟩)
  · have S : Summable (Function.uncurry fun m k => c (m, k) * mo z k) :=
      summable_of_le ((null_iff fun _ => by positivity).2 N) fun x => norm_term hz _ _
    simp only [sumAt_eq, hb, ← tsum_mul_right]
    rw [S.tsum_comm]
    refine tsum_congr fun m => ?_
    simp only [c, mul_assoc, tsum_mul_left]
    rw [tsum_eq_sum (s := (affPow g w m).support) (by simp +contextual)]
    simp only [mo, ← MvPolynomial.eval_eq']
    simp [affPow, Matrix.mulVec, dotProduct]

theorem norm_mulVec {g : Matrix σ σ C} (hg : ∀ i j, ‖g i j‖ ≤ 1) (z) : ‖g *ᵥ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_sum_le_of_le_ultrametric (norm_nonneg _) fun j _ => nmul (hg i j) (norm_le_pi_norm z j)

theorem poly_eq_zero [CharZero C] {A : Type} [AddCommGroup A] (e : A →+ σ → C) (he : Submodule.span C (.range e) = ⊤)
    {P : MvPolynomial σ C} (h : ∀ x, P.eval (e x) = 0) : P = 0 := by
  suffices ∀ (c : A →₀ C) x, P.eval (Finsupp.linearCombination C e c + e x) = 0 from MvPolynomial.funext fun z => by
    obtain ⟨c, rfl⟩ := (span_range_eq_top_iff_surjective_finsuppLinearCombination C).1 he z
    simpa using this c 0
  intro c
  induction c using Finsupp.induction with
  | zero => simpa
  | single_add y t c _ _ ih =>
    intro x
    rw [map_add, Finsupp.linearCombination_single]
    generalize Finsupp.linearCombination C e c = w at *
    obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial C, ∀ t, Q.eval t = P.eval (t • e y + w + e x) := by
      refine ⟨P.aeval fun i => .X * .C (e y i) + .C (w i) + .C (e x i), fun t => ?_⟩
      rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
      simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
    rw [← hQ, Q.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem Nat.cast_injective fun k : ℕ =>
      (hQ k).trans (by rw [← ih (k • y + x), map_add e, map_nsmul, Nat.cast_smul_eq_nsmul]; congr 2; abel)), Polynomial.eval_zero]

theorem mem_mon {D : ℕ} {m : σ →₀ ℕ} : m ∈ Finset.univ.finsuppAntidiag D ↔ m.degree = D := by simp [Finsupp.degree_eq_sum]

theorem series_eq [CharZero C] {A : Type} [AddCommGroup A] (e : A →+ σ → C) (he : Submodule.span C (.range e) = ⊤)
    {π : C} (π0 : π ≠ 0) (π1 : ‖π‖ < 1) (h0 : 0 < r) (ha : ConvOn r a) (hb : ConvOn r b)
    (h : ∀ x (j : ℕ), ‖π ^ j • e x‖ ≤ r → sumAt a (π ^ j • e x) = sumAt b (π ^ j • e x)) : a = b := by
  suffices (-1 : C) • a + b = 0 by simpa [neg_add_eq_zero] using this
  have hc := conv_add h0.le (-1) ha hb
  replace h x (j : ℕ) (k : ‖π ^ j • e x‖ ≤ r) : sumAt ((-1 : C) • a + b) (π ^ j • e x) = 0 := by
    rw [sumAt_add _ ha hb k, h x j k]; ring
  generalize (-1 : C) • a + b = c at *
  obtain ⟨M, M0, hM⟩ := conv_bdd hc
  suffices ∀ D, ∀ m : σ →₀ ℕ, m.degree = D → c.coeff m = 0 by ext m; exact this _ m rfl
  intro D
  induction D using Nat.strong_induction_on with | _ D ih => ?_
  let s := (Finset.univ : Finset σ).finsuppAntidiag D
  suffices ∑ m ∈ s, MvPolynomial.monomial m (c.coeff m) = 0 from fun m hm => by
    simpa [CompatibilityTheory.MvPolynomial.coeff_sum, show m ∈ s from mem_mon.2 hm] using congrArg (MvPolynomial.coeff m) this
  refine poly_eq_zero e he fun x => ?_
  suffices ‖∑ m ∈ s, c.coeff m * mo (e x) m‖ ≤ 0 by simpa [MvPolynomial.eval_monomial, mo] using this
  have T (t : ℝ) : Tendsto (fun j : ℕ => ‖π ^ j‖ * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) π1).mul_const t
  refine ge_of_tendsto (T (M * (‖e x‖ / r) ^ (D + 1))) (((T ‖e x‖).eventually_le_const h0).mono fun j hj => ?_)
  rw [← norm_smul] at hj
  have H := hasSum_at hc hj
  rw [h x j hj, s.hasSum_iff_compl] at H
  have t0 := norm_pos_iff.2 (pow_ne_zero j π0)
  generalize π ^ j = t at *
  have : ‖0 - ∑ m ∈ s, c.coeff m * mo (t • e x) m‖ ≤ M * (‖t • e x‖ / r) ^ (D + 1) := by
    rw [← H.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun ⟨m, hm⟩ => ?_
    rcases lt_or_gt_of_ne (mt mem_mon.2 hm) with k | k
    · rw [ih _ k m rfl, zero_mul, norm_zero]; positivity
    · refine (norm_term (mul_div_cancel₀ _ h0.ne').ge _ _).trans ?_
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul (hM m) (pow_le_pow_of_le_one (by positivity) ((div_le_one h0).2 hj) k) (by positivity) M0
  rw [Finset.sum_congr rfl (g := fun m => t ^ D * (c.coeff m * mo (e x) m)) fun m hm => by rw [monomial_smul_eq_pow_degree_mul, mem_mon.1 hm]; ring,
    ← Finset.mul_sum, zero_sub, norm_neg, norm_mul, norm_pow, norm_smul] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (pow_pos t0 D)

theorem tsum_monomial_eq_prod_inv (h : ‖z‖ ≤ 2⁻¹) : ∑' m, mo z m = ∏ i, (1 - z i)⁻¹ := by
  obtain ⟨a, ha⟩ : ∃ a : MvPowerSeries σ C, ∀ m, a.coeff m = 1 := ⟨fun _ => 1, fun _ => rfl⟩
  have H := hasSum_at (z := z) (conv_of_bdd (a := a) (M := 1) (by simp [ha]) zero_le_one) (by simpa)
  simp only [sumAt_eq, ha, one_mul] at H
  have T : Tendsto (fun N => Fintype.piFinset fun _ : σ => Finset.range N) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h => Fintype.piFinset_subset _ _ fun _ => Finset.range_mono h)
      fun m => by simpa using (eventually_all.2 fun i => eventually_gt_atTop (m i)).exists
  refine tendsto_nhds_unique (Tendsto.comp (Finsupp.equivFunOnFinite.symm.hasSum_iff.2 H) T) ?_
  refine (tendsto_finsetProd _ fun i _ => (hasSum_geometric_of_norm_lt_one
    (((norm_le_pi_norm z i).trans h).trans_lt (by norm_num))).tendsto_sum_nat).congr fun N => ?_
  rw [Finset.prod_univ_sum]; rfl

end ArtinSoluble.P.LubinTateResidues
