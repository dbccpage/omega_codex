import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.Atoms


open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open PP PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
theorem variableFamily_boxSum {A : Arith} (t β) (y : ℕ → ℕ → A.M.F) (n : ℕ) :
    (yy t β fun j => JetTheory.boxSum (y j) n) = fun j V => JetTheory.boxSum (fun r => yy t β (y · r) j V) n := by
  ext1 j; ext1 V
  induction n with
  | zero => exact (congrArg _ (A.mv_zero _)).trans (HCone.smul_zero _)
  | succ n ih => exact ((congrArg _ (A.mv_box _ _ _)).trans (smul_box _ _ _)).trans (congrArg (· ⊞₂ _) ih)
theorem registerStatement_holds (hZ : AtomSumsOnJointHats) (hK : OneLevelLawsStatement) (hV : JetWindowLiftStatement) (hG : GhostComponentStatement) : RegisterStatement := fun dg w 𝒮 𝒮₁ => by
  obtain ⟨D, K⟩ := hK dg
  obtain ⟨Cv, hV⟩ := hV dg 𝒮₁
  obtain ⟨Cg, hG⟩ := hG dg w 𝒮 𝒮₁
  refine ⟨Cg + Cv + 1, fun c => ?_⟩
  choose! c' hG using hG (c + Cv + 1 + 1)
  refine (diag' fun ε e _ => (hG ε e).and ((eventually_forall_ge_atTop.2 (hV (c' ε + 1 + (c + 1)) (ε / (c + 1 : ℕ)) (by positivity))).and
    (eventually_log_pow_le_rpow ((Cv + 1) * D + 5) e))).imp fun e he => ⟨he.1, ?_⟩
  intro b F W l v Q L β 𝒬 𝓛 t a T H H' HL ⟨top, B, lf⟩ hs
  have tt := tendsto_atTop_of_eq_log top (hs.mono fun _ a => a.1)
  have := K.ne
  have hy : ∀ᶠ j in (b.U : Filter ℕ), ∃ y : ℕ → Gd dg,
      (∀ r ≤ w, ((𝓛 j).Nonempty ∧ (∀ q ∈ 𝓛 j, Real.log q.1 ≤ c * t j ∧ t j ^ 5 ≤ q.1 ∧ q.1 ^ (1 + 1) ≤ β j) ∧
        ReadsInMean 𝒮₁ (𝓛 j) (Q j ^ r * a j) (Q j ^ r * T j) 1 (iv (coord (β j) 0)) (t j / Real.log (t j)) (y r).1) ∧
        ∃ I H₁ R, Lo dg I H₁ R (y r).1 ∧ H₁ ≤ Q j ^ r * H j ∧ 2 ≤ R ∧ 1 ≤ H₁ ∧ R ^ D * H₁ ≤ (𝓛 j).card) ∧
      ∀ i n, i + n ≤ w → (𝒬 j).Nonempty ∧ (∀ q ∈ 𝒬 j, Real.log q.1 ≤ c * t j ∧ t j ^ 5 ≤ q.1 ∧ q.1 ^ (w + 1) ≤ β j) ∧
        ReadsInMean 𝒮 (𝒬 j) (a j) (T j) n (iv (coord (β j) 0)) (t j / Real.log (t j)) (JetTheory.boxSum (fun r => (y (min (i + r) w)).1) n) := by
    filter_upwards [top.eventually he.2, lf, hs, tt.eventually_ge_atTop 3, top.eventually_ge_atTop 2, tt.eventually_ge_atTop (c ^ Cv),
      (Real.tendsto_log_atTop.comp tt).eventually_ge_atTop c] with j ⟨e0, e1, g, h, p⟩ ⟨i, c₁, c₂, _⟩ ⟨s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, _⟩ t3 Q2 tc lc
    generalize e (Q j) = ε at *
    have t1 : 1 ≤ t j := by linarith
    have Q1 : (1 : ℝ) ≤ Q j := by exact_mod_cast one_le_two.trans Q2
    have QL : Q j ≤ L j := (Nat.le_self_pow (by omega) _).trans s₄
    have Lp : ∀ m ≤ 9, L j ^ m ≤ β j := fun m k => (Nat.pow_le_pow_right (by omega) k).trans s₅
    have LQ : (L j : ℝ) ≤ Q j ^ c := by exact_mod_cast (pow_one (L j) ▸ Lp 1 (by omega)).trans s₆
    have QL' : (Q j : ℝ) ≤ L j := Nat.cast_le.2 QL
    have l₁ : t j ≤ Real.log (L j) := s₀ ▸ Real.log_le_log (by linarith) QL'
    have l₂ : Real.log (L j) ≤ c * t j := by rw [s₀, ← Real.log_pow]; exact Real.log_le_log (by linarith) LQ
    have l₃ : Real.log (L j) ^ Cv ≤ t j ^ (Cv + 1) := (pow_le_pow_left₀ (by linarith) l₂ _).trans (by rw [mul_pow, pow_succ']; gcongr)
    have Le : (L j : ℝ) ^ (ε / (c + 1 : ℕ)) ≤ Q j ^ ε := by
      refine (Real.rpow_le_rpow (by linarith) (LQ.trans (pow_le_pow_right₀ Q1 c.le_succ)) (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_div_cancel₀ _ (by positivity)]
    have a1 : 1 ≤ a j := (one_le_pow₀ t1).trans s₁
    have T1 := a1.trans s₃
    have E1 := Real.one_le_rpow Q1 e0.le
    rw [two_mul, Real.rpow_add (by linarith)] at c₁
    have c₃ : T j * Q j ^ ε ≤ _ := le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) E1) (by linarith)) c₁
    have mQ : ((min (Q j) (𝒬 j).card : ℕ) : ℝ) ≤ Q j := Nat.cast_le.2 (min_le_left _ _)
    have up : ∀ r ≤ w, ∀ x : ℝ, x ≤ Q j → Q j ^ r * x ≤ Q j ^ (w + 1) := fun r k x m =>
      (mul_le_mul_of_nonneg_left m (by positivity)).trans (pow_succ (Q j : ℝ) r ▸ pow_le_pow_right₀ Q1 (by omega))
    have s₈' : (Q j : ℝ) ^ (w + 2) ≤ (𝓛 j).card := by exact_mod_cast s₈
    rw [← s₀] at p
    have p := p.trans (Real.rpow_le_self_of_one_le Q1 e1)
    have p5 : Real.log (Q j) ^ 5 ≤ Q j := by rw [← s₀]; exact (pow_le_pow_right₀ t1 (by omega)).trans p
    have lt := one_log t3
    have key : ∀ r ≤ w, ∃ (y : Gd dg) (I : Finset Name), Lo dg I (Q j ^ r * (T j * Q j ^ ε)) (t j ^ (Cv + 1)) y.1 ∧
        ReadsInMean 𝒮₁ (𝓛 j) (Q j ^ r * a j) (Q j ^ r * T j) 1 (iv (coord (β j) 0)) (t j / Real.log (t j) ^ (c' ε + 1)) y.1 := fun r k => by
      obtain ⟨y, I, -, k, m, r⟩ := h _ QL _ (Q j ^ r * a j) (Q j ^ r * T j) _ _ rfl
        (l₃.trans (((pow_le_pow_right₀ t1 (by omega)).trans s₁).trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ Q1)))) (by gcongr) (Lp _ (by omega))
        (s₆.trans ((Nat.pow_le_pow_left QL _).trans (Nat.pow_le_pow_right (by omega) (by omega)))) s₇ (by
          rw [two_mul, Real.rpow_add (by linarith), mul_assoc]
          exact (up r k _ (le_trans (by gcongr) (c₁.trans mQ))).trans ((pow_le_pow_right₀ Q1 (by omega)).trans s₈')) 0 ∅
      refine ⟨⟨y, ⟨_, _, _, k⟩, m⟩, _, K.lo_mono _ _ _ _ _ _ _ subset_rfl (by rw [mul_assoc]; gcongr) l₃ k, r.mono ?_⟩
      refine (div_le_div₀ (by positivity) l₂ (by positivity) (pow_le_pow_left₀ (by linarith) (Real.log_le_log (by linarith) l₁) _)).trans ?_
      rw [pow_add _ _ (c + 1), mul_comm, ← div_mul_div_comm]
      exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (le_trans lc (le_self_pow₀ lt c.succ_ne_zero)) (by positivity))
    choose! y I k r using key
    refine ⟨y, fun n m => ⟨⟨Finset.card_pos.1 (s₈.trans_lt' (by positivity)), s₀ ▸ s₇.use Q2 QL (.inl s₆) (Lp _ (by omega)) p5, (r n m).mono (err_le t3 _)⟩,
      _, _, _, k n m, by gcongr, le_trans (by linarith) (le_self_pow₀ t1 Cv.succ_ne_zero),
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ Q1) (one_le_mul_of_one_le_of_one_le T1 E1), le_trans ?_ s₈'⟩, fun i₀ n m =>
      ⟨Finset.card_pos.1 (Nat.cast_pos.1 ((c₃.trans (Nat.cast_le.2 (min_le_right _ _))).trans_lt' (by positivity))),
        s₀ ▸ i.use Q2 le_rfl (.inl s₆) (s₄.trans (pow_one (L j) ▸ Lp 1 (by omega))) p5, ReadsInMean.mono (g _ _ _ _ _ 0 i₀ n _ _ (fun r => I (i₀ + r)) _ s₀
          ((pow_le_pow_right₀ t1 (by omega)).trans s₁) (s₂.trans (pow_le_pow_right₀ t1 (by omega))) s₃ m s₄ s₅ (s₆.trans (Nat.pow_le_pow_right (by omega) (by omega)))
          (fun q a => ⟨(i q a).1, (i q a).2.trans (Nat.mul_le_mul_right _ (by omega))⟩) s₇ c₃ s₈ fun x z => ?_) (err_le t3 _)⟩⟩
    · rw [pow_succ' _ (w + 1), ← pow_mul]
      exact mul_le_mul ((pow_le_pow_right₀ t1 (by omega)).trans p) (up n m _ (c₃.trans mQ)) (by positivity) (by linarith)
    · have z : i₀ + x ≤ w := by omega
      simp only [min_eq_left z]
      exact ⟨K.lo_mono _ _ _ _ _ _ _ subset_rfl (up _ z _ (c₃.trans mQ)) (pow_le_pow_right₀ t1 (by omega)) (k _ z),
        (r _ z).mono (div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ lt (by omega)))⟩
  obtain ⟨y, hy⟩ := hy.choice
  have d : ∀ r ≤ w, TightnessHypotheses b 𝒮₁ 𝓛 t (fun j => Q j ^ r * a j) (fun j => Q j ^ r * T j) 1 β fun j => (y j r).1 := fun r k => ⟨tt, _, hy.mono fun _ a => (a.1 r k).1⟩
  have Q1 : ∀ j, (1 : ℝ) ≤ Q j + 1 := fun j => le_add_of_nonneg_left (Nat.cast_nonneg _)
  choose x e using fun r => exists_atomData hZ K (d _ (min_le_right r w)) l v (H := fun j => (Q j + 1) ^ r * H j)
    (fun j => (B j).trans (le_mul_of_one_le_left (GK.H_le B j).2 (one_le_pow₀ (Q1 j)))) (hy.mono fun j a =>
      let ⟨I, H₁, R, k, m, n⟩ := (a.1 _ (min_le_right r w)).2
      ⟨I, H₁, R, k, m.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg _) (lt_add_one _).le _).trans
        (pow_le_pow_right₀ (Q1 j) (min_le_left _ _))) (GK.H_le B j).2), n⟩)
  refine ⟨x, fun r k => ?_, fun i n m => ?_⟩
  · rw [e, min_eq_left k.le]
    exact (d r k.le).shows hZ _ (hs.mono fun j a => a.2.2.2.2.2.2.2.2.2)
  · simp only [e]
    exact variableFamily_boxSum t β (fun j r => (y j (min (i + r) w)).1) n ▸ TightnessHypotheses.shows hZ ⟨tt, _, hy.mono fun _ a => a.2 i n m⟩ _ ((lf.and hs).mono fun j a => a.2.1 ▸ a.1.2.2.2)

end JetModuleSystems.U
