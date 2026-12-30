import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ReadingsOnGrid
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.CellsResidues

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc Indep finsetBoxSum variableMap₂ FunOf pair FixX IndepF)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
open JetTheory.FiniteVariables U
open JetTheory (rs)
theorem exists_rat_place_over_prime₂ (p : Nat.Primes) : ∃ v : Plc ℚ, v.p = p :=
  have h : Prime (p.1 : 𝓞 ℚ) := (MulEquiv.prime_iff _root_.Rat.ringOfIntegersEquiv).1 (by simpa using Nat.prime_iff_prime_int.1 p.2)
  ⟨⟨p, .span {(p.1 : 𝓞 ℚ)}, ((Ideal.span_singleton_prime h.ne_zero).2 h).isMaximal (by simpa using h.ne_zero), Ideal.mem_span_singleton_self _, by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq]; exact fun d => h.not_unit (h.squarefree _ d)⟩, rfl⟩
def Rc.Sha (c : Rc A 𝕂 k ℛ 𝒞) : Prop := ∀ d ≤ 2 * k, ∀ i, 8 * k + 4 ≤ i → ∃ (x : AtomData c.g.toGlobalLocalConeSystem (c.hb (c.sc 1)) c.lg (c.Q · ^ i)) (p : ℕ → Nat.Primes),
  Shows c.g.toGlobalLocalConeSystem c.𝒮 c.most c.lg (c.a₀ ·) (c.sc 4 ·) d (c.Q · ^ i) x.y ∧ (∀ᶠ j in c.UU, (p j).1 * c.τ j ^ 4 ≤ c.sc 4 j * c.a₀ j ∧ (p j).1 ≤ c.Q j) ∧
  ∀ ε > 0, ∀ᶠ j in c.UU, ∀ V (F : NameSampleSpace → ZMod ((p j).1 ^ d)), U.Adm (c.lg j) (c.Q j ^ i) V → Loc F → JetTheory.pr (fun ω => F ω ≠ rs _ V ω) ≤ (c.lg j)⁻¹ ^ 2 →
    dist (A.reduceFiltration (p j) (x.y j V)) (U.sc (c.lg j) • FZ (A.res (p j)) F) ≤ ε
theorem dist_reduction_atom_le {dg : Degree A} {D d β Q : ℕ} (K : HeightReductionLaws dg D) {p : Nat.Primes} {t ε : ℝ} {y : A.M.F} (l : d ≤ 2 * k) (tq : t = Real.log Q) (P : p.1 ≤ Q) (t4 : 4 * k + 1 ≤ t)
    (e : 0 < ε) (s : t⁻¹ ≤ (ε / 8) ^ 2) (s' : (Real.log t)⁻¹ ≤ (ε / 2) ^ 2) (a : dist (A.reduceFiltration p y) (FZ _ (rs (p.1 ^ d) (iv (coord β 0)))) ^ 2 ≤ t / Real.log t) {V}
    {F : NameSampleSpace → ZMod (p.1 ^ d)} (m : U.Adm t β V) (n : Loc F) (o : JetTheory.pr (fun ω => F ω ≠ rs _ V ω) ≤ t⁻¹ ^ 2) :
    dist (A.reduceFiltration p (U.sc t • gV t β V • y)) (U.sc t • FZ (A.res p) F) ≤ ε := by
  have t1 : 1 ≤ t := le_trans (by simp) t4
  have t0 := one_pos.trans_le t1
  have : NeZero (p.1 ^ d) := ⟨(pow_pos p.2.pos _).ne'⟩
  have lr : Loc (rs (p.1 ^ d) (iv (coord β 0))) := (loc_iv β 0).comp fun x : ℤ => (x : ZMod (p.1 ^ d))
  have f := fz_near (W := A.res p) (lr.variableMap₅ (gV t β V)) n id id (ZMod.card _).le (ZMod.card _).le (m := 2 * t⁻¹ ^ 2) ((parts_lemma121 _ (rs _ V) _).trans
    ((add_le_add ((JetTheory.Vars.prob_mono₄ fun ω => mt fun e => congrArg _ e).trans ((prob_renaming_coord_ne_le m).trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ t1) (by omega))))
      ((prob_congr₂ fun _ => ne_comm).trans_le o)).trans_eq (two_mul _).symm)) (by
    have := mul_le_mul (Nat.cast_le (α := ℝ).2 l) (Real.log_le_log (Nat.cast_pos.2 p.2.pos) (Nat.cast_le.2 P)) (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    rw [Nat.cast_pow, Real.log_pow, inv_pow, mul_right_comm, mul_inv_le_iff₀ (by positivity)]
    rw [← tq] at this; push_cast at this; nlinarith)
  rw [show A.reduceFiltration p (U.sc t • gV t β V • y) = U.sc t • A.reduceFiltration _ (gV t β V • y) from Fil.mapVal_smul _ _ _ _ _, HCone.dist_smul]
  refine (mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans (add_le_add (le_of_eq ?_) f)) (NNReal.coe_nonneg _)).trans ((mul_add _ _ _).trans_le
    ((add_le_add (abs_le_of_sq_le_sq' (((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left a (sq_nonneg _))).trans (le_of_eq_of_le ?_ s')) (by positivity)).2
      (mul_le_mul_of_nonneg_right (abs_le_of_sq_le_sq' ((sc_sq t0.le).trans_le s) (by positivity)).2 zero_le_four)).trans_eq (by ring)))
  · rw [Function.id_comp, ← ((variableFil_laws _ _).nrm _ lr).2.2.2.2, K.red_rn, _root_.dist_smul]
  · rw [sc_sq t0.le, ← mul_div_assoc, inv_mul_cancel₀ t0.ne', one_div]
theorem atoms_at_small_prime : AllR fun c => c.Sha := fun k A dg 𝒮 𝒮₁ => by
  obtain ⟨D, K⟩ := oneLevelLaws_holds dg
  obtain ⟨C₀, h⟩ := shortJetLift_holds dg (2 * k) 𝒮
  filter_upwards [eventually_ge_atTop (C₀ + 3)] with C hC 𝕂 ℛ 𝒞 _ _ _ _ c e₁ e₂ _ e₄ d l i hi
  subst e₁ e₂ e₄
  obtain ⟨e, e0, he⟩ := diag' fun ε e _ => (h (3 * c.C + i + 1) ε e).and (eventually_log_pow_le_rpow ((C₀ + 1) * D + 5) e)
  obtain ⟨C', pq⟩ := c.prQ
  have E := c.E_pos
  choose p pp p₁ p₂ using fun j => Nat.exists_prime_lt_and_le_two_mul (c.sc 4 j * c.τ j ^ (2 * C₀) + 1) (Nat.succ_ne_zero _)
  have P : ∀ᶠ j in c.UU, p j ≤ c.sc 4 j * c.τ j ^ (2 * C₀ + 1) ∧ p j ≤ c.Q j := by
    filter_upwards [c.apart 4, (c.sc_Q (2 * C₀ + 1) (r := 0) (i := 4) (by omega) (by omega)).lt] with j o u
    have z : 0 < c.sc 4 j * c.τ j ^ (2 * C₀) := mul_pos ((pow_pos (by omega) _).trans_le o.2.2) (pow_pos (by omega) _)
    have : p j ≤ c.sc 4 j * c.τ j ^ (2 * C₀ + 1) := by rw [pow_succ, ← mul_assoc]; nlinarith [p₂ j, o.1]
    exact ⟨this, this.trans (by simpa using u.le)⟩
  have := K.ne
  have hy : ∀ᶠ j in c.UU, ∃ y : U.Gd c.g.dg, ((c.𝒬 j).Nonempty ∧ (∀ q ∈ c.𝒬 j, Real.log q.1 ≤ (2 : ℕ) * c.lg j ∧ c.lg j ^ 5 ≤ q.1 ∧ q.1 ^ (2 * k + 1) ≤ c.Q j ^ i) ∧
      U.ReadsInMean c.𝒮 (c.𝒬 j) (c.a₀ j) (c.sc 4 j) d (iv (coord (c.Q j ^ i) 0)) (c.lg j / Real.log (c.lg j)) y.1) ∧
      (∃ I H₁ R, U.Lo c.g.dg I H₁ R y.1 ∧ H₁ ≤ c.hb (c.sc 1) j ∧ 2 ≤ R ∧ 1 ≤ H₁ ∧ R ^ D * H₁ ≤ (c.𝒬 j).card) ∧
      dist (A.reduceFiltration ⟨_, pp j⟩ y.1) (FZ _ (rs (p j ^ d) (iv (coord (c.Q j ^ i) 0)))) ^ 2 ≤ c.lg j / Real.log (c.lg j) := by
    filter_upwards [c.Q_top.eventually he, pq, P, c.rpow_le e0, c.eventually_logScale_le₂, ((c.sc_Q 1 (r := 2) (i := 4) (by omega) (by omega)).const (C' * 2)).lt,
      (c.sc_Q 0 (r := 2) (i := 4) (by omega) (by omega)).lt, (c.sc_sc 0 (r := 1) (i := 4) (i' := 1) (by omega) (by omega)).lt, c.eventually_log_pow_le₂ C₀, c.tau_le_log_and_log_lt_tau_add_one, c.apart (3 * c.C),
      c.tendsto_logScale_atTop₃.eventually_ge_atTop 3, c.Q_top.eventually_ge_atTop 2] with j ⟨e0, e1, h, s⟩ q P r g u u' u'' g' t o t3 Q2
    have t1 : 1 ≤ c.lg j := by linarith
    have Q1 : (1 : ℝ) ≤ c.Q j := by exact_mod_cast one_le_two.trans Q2
    have T1 : (1 : ℝ) ≤ c.sc 4 j := by exact_mod_cast (pow_pos (by omega) _).trans_le o.2.2
    have w : ∀ n ≤ 3 * c.C + i + 1, (c.τ j ^ n : ℕ) ≤ c.lg j ^ (3 * c.C + i + 1) := fun n l =>
      (Nat.cast_pow _ _).trans_le ((pow_le_pow_left₀ (Nat.cast_nonneg _) t.1 _).trans (pow_le_pow_right₀ t1 l))
    have c₁ : (c.sc 4 j : ℝ) * c.Q j ^ (2 * e (c.Q j)) ≤ min (c.Q j) (c.𝒬 j).card := (mul_le_mul_of_nonneg_left r.2 (Nat.cast_nonneg _)).trans (by
      exact_mod_cast le_min (by simpa using u'.le) (Rc.card_ge (i := 2 * c.τ j) q.2.1 (by exact_mod_cast g) (lt_of_eq_of_lt (by ring) u)))
    obtain ⟨y, I, -, a, m, b, b'⟩ := h (c.lg j) (c.a₀ j) _ (c.Q j ^ i) d _ ⟨_, pp j⟩ rfl (g'.1.trans (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega))) (w _ (by omega))
      (Nat.cast_le.2 o.2.2) l (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)) (fun x a => ⟨(q.1 x a).1, (q.1 x a).2.trans (by nlinarith)⟩) c₁
      ((mul_le_mul_of_nonneg_left g'.1 (Nat.cast_nonneg _)).trans (by exact_mod_cast (Nat.le_succ _).trans (p₁ j).le))
      ((Nat.cast_le.2 P.1).trans ((Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left (w _ (by omega)) (Nat.cast_nonneg _)))) 0 ∅
    have h1 := one_le_mul_of_one_le_of_one_le T1 (Real.one_le_rpow Q1 e0.le)
    have cd : (c.lg j ^ (C₀ + 1)) ^ D * (c.sc 4 j * c.Q j ^ e (c.Q j)) ≤ (c.𝒬 j).card := by
      refine le_trans ?_ (c₁.trans (Nat.cast_le.2 (min_le_right _ _)))
      rw [two_mul, Real.rpow_add (by linarith), ← mul_assoc (c.sc 4 j : ℝ), mul_comm, ← pow_mul]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ t1 (Nat.le_add_right _ _)).trans s) (by linarith)
    exact ⟨⟨y, ⟨_, _, _, a⟩, m⟩, ⟨Finset.card_pos.1 (Nat.cast_pos.1 (cd.trans_lt' (by positivity))), q.1.use Q2 le_rfl (.inr ⟨rfl, rfl⟩)
      (Nat.pow_le_pow_right (by omega) (by omega)) (((pow_le_pow_right₀ t1 (by omega)).trans s).trans (Real.rpow_le_self_of_one_le Q1 e1)),
      b.mono (err_le t3 _)⟩, ⟨_, _, _, K.lo_mono _ _ _ _ _ _ _ subset_rfl le_rfl (pow_le_pow_right₀ t1 C₀.le_succ) a,
      (mul_le_mul_of_nonneg_left r.1 (Nat.cast_nonneg _)).trans (le_max_of_le_right (by exact_mod_cast (by simpa using u''.le))),
      le_trans (by linarith) (le_self_pow₀ t1 C₀.succ_ne_zero), h1, cd⟩, b'.trans (err_le t3 _)⟩
  obtain ⟨y, hy⟩ := hy.choice
  have dt : TightnessHypotheses c.b c.𝒮 c.𝒬 c.lg (c.a₀ ·) (c.sc 4 ·) d (c.Q · ^ i) fun j => (y j).1 := ⟨c.tendsto_logScale_atTop₃, _, hy.mono fun _ a => a.1⟩
  obtain ⟨x, ex⟩ := U.exists_atomData atomSumsOnJointHats_holds K dt c.g.hK c.g.r.win (c.heightBound_admissible _) (hy.mono fun _ a => a.2.1)
  refine ⟨x, fun j => ⟨_, pp j⟩, ex ▸ dt.shows atomSumsOnJointHats_holds _ ((pq.and c.eventually_log_logScale_bounds₂).mono fun j a => (mul_comm _ _).trans_le (a.1.2.2.trans_eq (div_mul_cancel₀ _ a.2.1.ne').symm)),
    (P.and c.τ_pos).mono fun j a => ⟨(Nat.mul_le_mul_right _ a.1.1).trans (by
      rw [mul_assoc, ← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.2 (by omega))), a.1.2⟩, fun ε e => ?_⟩
  filter_upwards [hy, P, c.tendsto_logScale_atTop₃.eventually_ge_atTop (4 * k + 1), c.tendsto_logScale_atTop₃.inv_tendsto_atTop.eventually_le_const (show 0 < (ε / 8) ^ 2 by positivity),
    (Real.tendsto_log_atTop.comp c.tendsto_logScale_atTop₃).inv_tendsto_atTop.eventually_le_const (show 0 < (ε / 2) ^ 2 by positivity)] with j a P t s s' V F m n o
  rw [ex]; exact dist_reduction_atom_le K l rfl P.2 t e s s' a.2.2 m n o
section
variable {X Y : Type} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {σ : Type} [Fintype σ]
theorem sum_short {r : X → Y} (h : HadamardCones.Sh r) {y : ℕ × σ → X} (p : ∀ a a', 0 ≤ ip (y a) (y a')) {P : Set (ℕ × σ) → Y} {M : ℕ} {K : ℝ}
    (o : ∀ s s', Disjoint s s' → P (s ∪ s') = P s ⊞₂ P s' ∧ ip (P s) (P s') = 0) (e : ∀ a, a.1 < M → r (y a) = P {a})
    (n : ∀ i, nrm (finsetBoxSum Finset.univ fun α => y (i, α)) ^ 2 ≤ K) : nrm (boxSum (fun i => finsetBoxSum Finset.univ fun α => y (i, α)) M) ^ 2 ≤ K * M := by
  have z : P ∅ = 0 := nrm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((coneInner_self _).symm.trans (o _ _ (by simp)).2))
  let D s x := r x = P s ∧ x ∈ HadamardCones.co (Set.range y)
  have a : ∀ {s s' x x'}, Disjoint s s' → D s x → D s' x' → D (s ∪ s') (x ⊞₂ x') ∧ ip x x' ≤ 0 := fun d a a' =>
    have t : ip (r _) (r _) = 0 := (congrArg₂ _ a.1 a'.1).trans (o _ _ d).2
    ⟨⟨by rw [h.box (t.trans_le (HadamardCones.co_nonneg (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; exact p _ _) _ a.2 _ a'.2)), a.1, a'.1, (o _ _ d).1],
      (HadamardCones.cone_convexHull _).box a.2 a'.2⟩, (h.inner_le_inner_map₂ _ _).trans_eq t⟩
  have d₀ : ∀ s, s = ∅ → D s 0 := fun s e => ⟨by rw [e, z, h.zero], (HadamardCones.cone_convexHull _).zero⟩
  have b : ∀ i < M, ∀ s : Finset σ, D {a | a.1 = i ∧ a.2 ∈ s.toList} (finsetBoxSum s fun α => y (i, α)) := fun i l s => by
    have := s.nodup_toList
    unfold finsetBoxSum
    generalize s.toList = t at this ⊢
    induction t with
    | nil => exact d₀ _ (by simp)
    | cons α t ih =>
      rw [List.nodup_cons] at this
      convert (a (by simp [this.1]) ⟨e (i, α) l, HadamardCones.sub_co _ ⟨_, rfl⟩⟩ (ih this.2)).1 using 1
      exacts [by ext; simp [Prod.ext_iff, and_or_left], rfl]
  have q : ∀ i, Disjoint {a : ℕ × σ | a.1 < i} {a | a.1 = i ∧ a.2 ∈ Finset.univ.toList} := fun i => Set.disjoint_left.2 fun _ x y => x.out.ne y.1
  have f : ∀ i ≤ M, D {a | a.1 < i} (boxSum (fun i => finsetBoxSum Finset.univ fun α => y (i, α)) i) := fun i l => by
    induction i with
    | zero => exact d₀ _ (by simp)
    | succ i ih => convert (a (q i) (ih (by omega)) (b i l _)).1 using 1; exacts [by ext; simp [le_iff_lt_or_eq, Nat.lt_succ_iff_lt_or_eq], rfl]
  exact norm_sq_boxSum_le_of_inner_nonpos M fun i l => ⟨(a (q i).symm (b i l _) (f i l.le)).2, n i⟩
theorem var_le {x : ℕ → X} {z : X} {m K : ℝ} (e : ∀ i, ip z (x i) = ip z (x 0)) (h : ∀ M, nrm (boxSum x M) ^ 2 ≤ M ^ 2 * m + K * M) : nrm (x 0) ^ 2 - m ≤ dist z (x 0) ^ 2 := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨M, l⟩ := exists_nat_gt (|K| / ε)
  have M0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) l
  have a := (Finset.sum_congr rfl fun i _ => e i).ge.trans (sum_ip_le_ip_boxSum₂ z x M)
  have b := sq_nonneg (dist ((M : ℝ≥0) • z) (boxSum x M))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  rw [dist_sq_eq, nrm_smul, coneInner_smul_left, NNReal.coe_natCast] at b
  rw [div_lt_iff₀ p] at l
  rw [dist_sq_eq]
  refine le_of_mul_le_mul_left ?_ (pow_pos M0 2)
  nlinarith [h M, mul_le_mul_of_nonneg_left a M0.le, mul_lt_mul_of_pos_left l M0, mul_le_mul_of_nonneg_right (le_abs_self K) M0.le]
end

end TranscendenceDegreeOne.E
