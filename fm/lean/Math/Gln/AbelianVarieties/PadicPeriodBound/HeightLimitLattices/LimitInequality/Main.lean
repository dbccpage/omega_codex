import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LimitInequality.Tower
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.LeastNormPoint

open Filter Topology Matrix Fintype NumberField
open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone Tower Tower.Sight LC

theorem limit_inequality (hW : LimitConeSystemStatement) (hO : OperatorProperty) : LimitInequalityStatement := by
  intro A dg n m Ψ ι κ _ _ J I w C₀ C γ θ e gap ν r N lam N₀ ϱ R hJ hγ St D h3 hN hν hr hϱ hgap hθ
  haveI : ∀ j, NeZero (N₀ j) := fun j => ⟨by have := h3 j; omega⟩
  obtain ⟨W, hV⟩ := hW A dg (tower St D h3)
  have t1 := t_ge h3
  have t0 : ∀ j, 0 < Real.log (N₀ j) := fun j => one_pos.trans_le (t1 j)
  have hsc := tendsto_sc (tendsto_t hN)
  have hδ : Tendsto (fun j => (sc (Real.log (N₀ j)) : ℝ) * C₀) (hyperfilter ℕ) (𝓝 0) := by
    simpa using hsc.mul_const C₀
  have hν' : Tendsto ν (hyperfilter ℕ) (𝓝 0) := hν.mono_left Nat.hyperfilter_le_atTop
  have hprm := (hO W (n := 0) (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (fun _ _ => 1) fun j =>
    ⟨IsPrimitiveRoot.one, by simp, fun _ _ _ => Subsingleton.elim _ _, by simp⟩).prm
  have ops := fun (i : ι) (a : Fin n) => hO W N₀ (fun j => (D j).ζ) (fun j => (St j).s i)
    (fun j x => (D j).Q₁ a x / (D j).Q₂ a x) fun j => ⟨(D j).prim, (St j).s_add i, (St j).s_inj i,
      fun x => div_ne_zero ((D j).Q_ne a x).1 ((D j).Q_ne a x).2⟩
  let φ : ι × Fin n ⊕ κ → W.X → W.X := Sum.elim
    (fun x => W.op fun j => fourierOperator₂ (D j).ζ ((St j).s x.1) fun y => (D j).Q₁ x.2 y / (D j).Q₂ x.2 y)
    fun k => W.op fun j => rightTranslationMatrix₂ (D j).L ((St j).τ k)
  have pF : (tower St D h3).Par _ := par_sc t0 (fun j => (St j).par.1) fun j => (St j).nrm_le.1
  have pb : (tower St D h3).Par _ := par_sc t0 (fun j => (St j).par.2.1) fun j => (St j).nrm_le.2.1
  have pP : ∀ i, (tower St D h3).Par fun j => sc (Real.log (N₀ j)) • (St j).Pi i := fun i =>
    par_sc t0 (fun j => (St j).par.2.2 i) fun j => (St j).nrm_le.2.2 i
  obtain ⟨u, fix, hip, hull⟩ := leastNormPointOfOrbitHull_holds W.X _ φ (W.par fun j => sc (Real.log (N₀ j)) • (St j).F) (by
    rintro (x | k)
    exacts [W.op_iso _ (ops x.1 x.2).inv, W.op_iso _ (hprm fun j => (St j).τ k).1])
  have hC : ∀ j, C * Real.log (N₀ j) ^ 4 ≤ (|C| + 1) * Real.log (N₀ j) ^ 4 ∧
      Real.log (N₀ j) ≤ (|C| + 1) * Real.log (N₀ j) ^ 4 := fun j => by
    have a : Real.log (N₀ j) ≤ Real.log (N₀ j) ^ 4 := t_le h3 j 3
    have b : 0 ≤ Real.log (N₀ j) ^ 4 := by positivity
    constructor <;> linarith [mul_le_mul_of_nonneg_right (le_abs_self C) b, mul_nonneg (abs_nonneg C) b]
  have hK : ∀ i, ∀ x ∈ W.K, φ i x ∈ W.K := by
    rintro (x | k)
    · exact (ops x.1 x.2).mem (fun j => (D j).Q₁ x.2) (fun j => (D j).Q₂ x.2) (|C| + 1) fun j => ⟨(hC j).2, fun y =>
        ⟨rfl, ((D j).Q_int _ y).1, ((D j).Q_int _ y).2, fun τ =>
          ⟨((D j).house _ y τ).1.trans (Real.exp_le_exp.2 (hC j).1),
            ((D j).house _ y τ).2.trans (Real.exp_le_exp.2 (hC j).1)⟩⟩⟩
    · exact (hprm fun j => (St j).τ k).2
  obtain ⟨β, hβ⟩ : ∃ β, Tendsto (fun j => nrm (St j).b ^ 2 / Real.log (N₀ j)) (hyperfilter ℕ) (𝓝 β) :=
    ⟨_, tendsto_ultralimit_of_bounded _ (C := C₀) (.of_forall fun j => by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (t0 j).le), div_le_iff₀ (t0 j)]; exact (St j).nrm_le.2.1)⟩
  have β0 : 0 ≤ β := ge_of_tendsto' hβ fun j => div_nonneg (sq_nonneg _) (t0 j).le
  have hup : nrm u ≤ √(β + γ) := by
    obtain ⟨V⟩ := hV (shallowPre St D h3 hN).sight
    refine upper V (Sum.elim (fun x j p => (St j).s x.1 (((D j).g p).1 *ᵥ Pi.single x.2 1)) fun k j _ => (St j).τ k)
      u _ pF ?_ w hJ (d := fun j => √(nrm (St j).b ^ 2 / Real.log (N₀ j) + γ) + sc (Real.log (N₀ j)) * C₀)
      (by simpa using (hβ.add_const γ).sqrt.add hδ) (fun j p => ?_) hip
    · rintro (x | k)
      · exact ((ops x.1 x.2).shallow _ V _ (fun j p => (D j).Bad x.2 p) ν hν' (fun j => ⟨le_rfl, fun p =>
          ⟨(D j).bad _ p, (D j).near _ p⟩⟩) u).trans (congrArg V.red (fix (.inl x)))
      · exact (act_translationMatrix_reduction V _ (hprm fun j => (St j).τ k).1 u).trans (congrArg V.red (fix (.inr k)))
    · have e₁ : ∀ (k' : ι × Fin n ⊕ κ → (St j).G), (∀ x, (St j).Θ ((D j).g p) *
          Sum.elim (fun x => (St j).s x.1 (Pi.single x.2 1)) (St j).τ x = k' x * (St j).Θ ((D j).g p)) →
          nrm (boxSum (fun i => A.mv ((St j).π (FreeGroup.lift k' (w i))) (sc (Real.log (N₀ j)) • (St j).F)) J) ≤
          sc (Real.log (N₀ j)) * (J * (√(nrm (St j).b ^ 2 + gap j) + C₀)) := fun k' hk => by
        conv_lhs => rw [← (St j).Θ_F ((D j).g p)]
        simp only [A.mv_smul, ← A.mv_mul, ← map_mul, ← lift_conj _ _ _ hk]
        simp only [map_mul, A.mv_mul]
        rw [smul_boxSum, mv_boxSum, nrm_smul, nrm_mv]
        exact mul_le_mul_of_nonneg_left (St j).upper (sc _).2
      refine (e₁ _ ?_).trans ?_
      · rintro (x | k)
        exacts [(St j).Θ_s _ _ _, (St j).Θ_τ _ _]
      · rw [mul_left_comm, mul_add, sc_sqrt (t0 j), add_div]
        gcongr
        rw [div_le_iff₀ (t0 j)]; exact hgap j
  have hup' : nrm u ^ 2 ≤ β + γ := by
    have := pow_le_pow_left₀ (nrm_nonneg u) hup 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have key : ∀ (P' : ∀ j, Finset (D j).P) (hP : ∀ j, card (D j).P ≤ 2 * lam j ^ n ^ m * (P' j).card),
      ∃ (V : View W (deepPre St D h3 hN hr P' hP).sight) (y z : _), V.Low y ∧ V.Low z ∧
      |dist (u ⊞₂ boxSum (fun i => W.par fun j => sc (Real.log (N₀ j)) • (St j).Pi i) I)
        (W.op (fun j => rightTranslationMatrix₂ (D j).L (St j).ς) u ⊞₂
          boxSum (fun i => W.par fun j => sc (Real.log (N₀ j)) • (St j).Pi i) I) - dist (V.fam y) (V.fam z)| ≤ 2 * √γ ∧
      ∀ j (p : P' j), dist (y j p) (z j p) = sc (Real.log (N₀ j)) *
        dist (A.mv ((St j).π ((St j).Θ ((D j).g p))) (St j).b ⊞₂ boxSum (St j).Pi I)
          (A.mv ((St j).π ((St j).ς * (St j).Θ ((D j).g p))) (St j).b ⊞₂ boxSum (St j).Pi I) := by
    intro P' hP
    obtain ⟨V⟩ := hV (deepPre St D h3 hN hr P' hP).sight
    have iso := V.red_iso ((deepPre St D h3 hN hr P' hP).to0 (c := 1) (fun j => by positivity) fun j => (one_mul _).ge)
    have hy := (V.act_perm₂ (fun j (p : P' j) => (St j).Θ ((D j).g p)) _ (low_const V pb)).1
    have mvd : ∀ j (p : P' j) (k k' : (St j).G), (St j).Θ ((D j).g p) * k = k' * (St j).Θ ((D j).g p) →
        dist (St j).b (A.mv ((St j).π k) (St j).b) ≤ C₀ →
        dist (A.mv ((St j).π ((St j).Θ ((D j).g p))) (sc (Real.log (N₀ j)) • (St j).b))
          (A.mv ((St j).π k') (A.mv ((St j).π ((St j).Θ ((D j).g p))) (sc (Real.log (N₀ j)) • (St j).b))) ≤
          sc (Real.log (N₀ j)) * C₀ := fun j p k k' hk h => by
      rw [← A.mv_mul, ← map_mul, ← hk, map_mul, A.mv_mul, (A.isometry_mv _).dist_eq, A.mv_smul, HCone.dist_smul]
      exact mul_le_mul_of_nonneg_left h (sc _).2
    have hb := inner_family_eq_norm_sq V (low_const V pF) hy fun j p => by
      change ip _ (A.mv ((St j).π _) _) = nrm (A.mv ((St j).π _) _) ^ 2
      rw [← (St j).Θ_F ((D j).g p.1), ← A.mv_smul, A.inner_move_move₃, nrm_mv, coneInner_smul_smul, (St j).ip_b, nrm_smul]; ring
    rw [V.fam_const _ pF] at hb
    have hn := mean_ge (mean_nrm V hy) hβ fun j p => by
      rw [nrm_mv, nrm_smul, mul_pow, div_le_iff₀ (t0 j), mul_right_comm, sc_sq (t0 j), one_mul]
    obtain ⟨uK, hd⟩ := deep V iso φ _ u (W.par_mem _ pF) hK hull _ hb (by
      rintro (x | k)
      · refine (ops x.1 x.2).deep _ V (fun j (p : P' j) => ((D j).g p).1) (fun j (p : P' j) => (D j).Bad x.2 p)
          (fun j (p : P' j) => (D j).α x.2 p) (fun j (p : P' j) => (D j).β x.2 p) ν _ (|C| + 1) R _ hν' hδ hy
          fun j => ⟨t_le h3 j 3, fun p => ⟨(D j).bad _ _, fun v hv => ?_, ((D j).band _ _).1, ((D j).band _ _).2,
            fun a ha => mvd j p _ _ ((St j).Θ_s _ _ _) ((St j).move_s _ a fun l =>
              (ha l).trans (by exact_mod_cast hϱ j))⟩⟩
        have sz := (D j).size _ _ v hv
        have b0 := (Real.exp_pos _).trans_le sz.1
        refine ⟨(D j).val _ _ v hv, le_trans ?_ (hC j).1, norm_pos_iff.1 b0, le_trans ?_ ((t1 j).trans (hC j).2)⟩
        · rw [abs_le, Real.le_log_iff_exp_le b0, Real.log_le_iff_le_exp b0]; exact sz
        · refine log_near_one ?_ ((t1 j).trans (t_le h3 j 1)) ((D j).near _ _ v hv)
          rw [chr, norm_pow, (((D j).prim.map_of_injective ((D j).σ p.1).injective).norm'_eq_one (NeZero.ne _)),
            one_pow]
      · have tm := tame_translationMatrix (S := (deepPre St D h3 hN hr P' hP).sight) fun j _ => (St j).τ k
        have ha := V.act_perm₂ (fun j _ => (St j).τ k) _ hy
        refine ⟨_, (V.act_iso _ tm).1, act_zero V tm, ?_, act_translationMatrix_reduction V _ (hprm fun j => (St j).τ k).1⟩
        rw [ha.2]
        exact (dist_le_zero.1 (dist_fam_le V hy ha.1 hδ fun j p =>
          mvd j p _ _ ((St j).Θ_τ _ _) ((St j).move_τ k))).symm)
    obtain ⟨l₁, l₂, l₃⟩ := last V iso uK (fun j => (St j).ς) (hprm _).1 ((hprm _).2 u uK) _ pP I hy
    refine ⟨V, _, _, l₁, l₂, l₃.trans ?_, fun j p => ?_⟩
    · exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith)) zero_le_two
    · rw [← HCone.dist_smul, smul_box, smul_box, map_mul, A.mv_mul, ← A.mv_smul, ← A.mv_smul, ← A.mv_smul,
        ← smul_boxSum]
  obtain ⟨V₀, y₀, z₀, a₁, a₂, a₃, a₄⟩ := key (fun j => (D j).P₀) fun j => (D j).share₀.trans (by
    rw [mul_assoc]; omega)
  obtain ⟨V₁, y₁, z₁, b₁, b₂, b₃, b₄⟩ := key (fun j => (D j).P₁) fun j => (D j).share₁.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos (hr j).1 _)))
  have c₀ := dist_fam_le V₀ a₁ a₂ hδ fun j p => (a₄ j p).le.trans (mul_le_mul_of_nonneg_left
    (((St j).last _ _ ((D j).twist p.1)).1 ((D j).on₀ _ p.2)) (sc _).2)
  have c₁ := le_dist_fam V₁ b₁ b₂ (hδ.const_sub √(2 * θ)) fun j p => le_trans (by
    rw [mul_sub, sc_sqrt (t0 j)]
    gcongr
    rw [le_div_iff₀ (t0 j)]; linarith [hθ j]) ((mul_le_mul_of_nonneg_left
    (((St j).last _ _ ((D j).twist p.1)).2 ((D j).on₁ _ p.2)) (sc (Real.log (N₀ j))).coe_nonneg).trans (b₄ j p).ge)
  have c₂ : √(2 * θ) ≤ 4 * √γ := by linarith [(abs_le.1 a₃).2, (abs_le.1 b₃).1]
  have c₃ := (Real.sqrt_le_left (by positivity)).1 c₂
  rw [mul_pow, Real.sq_sqrt hγ] at c₃
  linarith

end HeightLimitLattices
