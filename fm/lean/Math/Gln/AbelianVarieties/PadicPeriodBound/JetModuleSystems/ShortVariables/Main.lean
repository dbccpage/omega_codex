import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.InductionStep
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.Core

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables Sh
variable {A : Arith} {dg : Degree A} {w : ℕ} {𝒮 : PrimeJetSystems A w}
theorem norm_residueFil_sq_le_and_mean_eq_zero (hF : JetLimitLawsStatement) (p : Nat.Primes) (j β l : ℕ) : nrm (FZ (A.res p) (JetTheory.rs (p.1 ^ j) (iv (coord β l)))) ^ 2 ≤ j * Real.log p.1 ∧
    (FZ (A.res p) (JetTheory.rs (p.1 ^ j) (iv (coord β l)))).mean = 0 := by
  have a : Loc (JetTheory.rs (p.1 ^ j) (iv (coord β l))) := (loc_iv β l).comp fun x => (x : ZMod (p.1 ^ j))
  exact ⟨((hF _ _).nrm _ a).1.trans_le ((H_card a).trans_eq (by rw [ZMod.card, Nat.cast_pow, Real.log_pow])), ((hF _ _).nrm _ a).2.1⟩
theorem claim0 (hK : OneLevelLawsStatement) (hZ : JetSumStatement) (hF : JetLimitLawsStatement) : Claim dg 𝒮 0 := by
  obtain ⟨C, k⟩ := hK dg
  refine ⟨1, fun c ε ε0 => ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 27, eventually_ge_atTop 1] with Q h Q1
  rintro t a T β 𝒬 p ⟨et, a₁, -, aT, -⟩ l I'
  simp only [Function.comp, ← et, pow_one] at h a₁ ⊢
  obtain ⟨y, y₁, -⟩ := k.lo_F (insert (nm β l) ∅) 3 (fun _ => ()) le_rfl fun _ _ _ => rfl
  replace y₁ := k.lo_smul _ _ _ 0 _ (by norm_num) zero_le_one y₁
  have e : 0 ≤ t / Real.log t ^ c := div_nonneg (by linarith) (pow_nonneg (Real.log_nonneg (by linarith)) _)
  have z : ∀ q (x : (A.res q).M.F), dist (A.reduceFiltration q ((0 : ℝ≥0) • y)) x = nrm x := fun q x => by rw [red_smul, HCone.zero_smul, dist_comm]; rfl
  refine ⟨_, ∅, Finset.disjoint_empty_left _, k.lo_mono _ _ _ _ _ _ _ subset_rfl (one_le_mul_of_one_le_of_one_le (by linarith)
    (Real.one_le_rpow (by exact_mod_cast Q1) ε0.le)) (by push_cast; linarith) y₁, by rw [HCone.zero_smul]; exact Fil.mean_zero,
    ⟨0, fun _ => le_rfl, by simpa using mul_nonneg e (Nat.cast_nonneg _), fun q _ h E u _ => ?_⟩, ?_⟩ <;> rw [z]
  · exact ((hZ.2 _ _ _ (𝒮 q h).1 a T).nrm_le (fun _ : Unit => 0) (fun _ => E) (by convert unif1 u)).1.trans_eq (by simp)
  · exact (norm_residueFil_sq_le_and_mean_eq_zero hF p 0 β l).1.trans (by simpa using e)
theorem Sh.last {F P B Z D d δ s w : ℝ} (δ0 : 0 ≤ δ) (δs : δ ≤ s) (w0 : 0 ≤ w) (P0 : 0 ≤ P) (Z0 : 0 ≤ Z) (d0 : 0 ≤ d) (a : F ^ 2 ≤ Z ^ 2 + δ ^ 2) (b : F ≤ w * s) (c : P ≤ δ + F)
    (e : Z ≤ B + 7 * δ) (f : D ^ 2 ≤ P ^ 2 - B ^ 2) (g : d ≤ 3 * δ + D) : d ^ 2 ≤ 54 * (w + 1) * (δ * s) := by
  have : F ≤ Z + δ := (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
  have h₁ := mul_le_mul (show P - B ≤ 9 * δ by linarith) (show P ≤ (w + 1) * s by linarith) P0 (by linarith)
  nlinarith [pow_le_pow_left₀ d0 g 2, sq_nonneg (3 * δ - D), sq_nonneg (P - B), mul_le_mul_of_nonneg_left δs δ0, mul_nonneg w0 (mul_nonneg δ0 (δ0.trans δs))]
set_option maxHeartbeats 800000 in
theorem claim1 (hK : OneLevelLawsStatement) (hZ : JetSumStatement) (hF : JetLimitLawsStatement) {j : ℕ} (jw : j < w) (st : Step dg 𝒮 j) : Claim dg 𝒮 (j + 1) := by
  obtain ⟨C₁, st⟩ := st
  obtain ⟨C₂, me⟩ := mean_statement_of_oneLevelLaws hK dg
  obtain ⟨C₃, k⟩ := hK dg
  refine ⟨(C₁ + 1) * C₂ + C₁ + 1, fun c ε ε0 => ?_⟩
  obtain ⟨c₁, st⟩ := st ((c + 1) * 2) (ε / 2) (by positivity)
  filter_upwards [st 0, nums ((54 * (w + 1) + (C₁ + 1) * C₂ + c : ℕ)) (c₁ + (c + 1) * 2) ε0, eventually_ge_atTop 7] with Q st nu Q7
  rintro t a T β 𝒬 p ⟨et, a₁, a₂, aT, β₁, β₂, hQ, TQ, p₁, p₂⟩ l I'
  obtain ⟨n, l₀, l₁, -, l₃, nt, G⟩ := nu t et
  have nK : 54 * (w + 1) + (C₁ + 1) * C₂ + c ≤ n := by exact_mod_cast l₀.trans l₃
  have lw : 54 * ((w : ℝ) + 1) ≤ Real.log t := le_trans (by exact_mod_cast (by omega)) l₀
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have l1 : 1 ≤ Real.log t := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  have n' : (n : ℝ) ≤ t := (le_self_pow₀ n1 (by norm_num)).trans nt
  have t1 : 1 ≤ t := by linarith
  have t0 : 0 < t := by linarith
  have tp : ∀ {x y : ℕ}, x ≤ y → t ^ x ≤ t ^ y := fun h => pow_le_pow_right₀ t1 h
  have jw' : (j : ℝ) + 1 ≤ w := by exact_mod_cast jw
  have cn : (c : ℝ) ≤ n := by exact_mod_cast (by omega)
  have a2 : t ≤ a := (le_self_pow₀ t1 (by omega)).trans a₁
  have Q0 : (0 : ℝ) < Q := by positivity
  have n13 : n ≤ n ^ 13 := Nat.le_self_pow (by norm_num) n
  have e₁ : (Q : ℝ) ^ ε = ((Q : ℝ) ^ (ε / 2)) ^ 2 := by rw [← Real.rpow_mul_natCast Q0.le]; congr 1; push_cast; ring
  have TQ' : T * (Q : ℝ) ^ (2 * (ε / 2)) ≤ (min Q 𝒬.card : ℕ) := le_trans (by gcongr; exacts [by linarith, by exact_mod_cast (by omega), by linarith]) TQ
  obtain ⟨J, β', -, -, -, -, st⟩ := st t a T β 𝒬 p ⟨et, (tp (by omega)).trans a₁, a₂.trans (tp (by omega)), aT, β₁, β₂.trans (Nat.pow_le_pow_right (by omega) (by omega)), hQ, TQ',
    le_trans (by gcongr; exacts [by linarith, by omega]) p₁, p₂.trans (by gcongr; exacts [by linarith, by omega])⟩
  obtain ⟨f, x, -, -, -, -, -, st⟩ := st l {nm β l} (fun _ _ => True) (Finset.mem_singleton_self _) fun _ _ => ⟨∅, Finset.disjoint_empty_left _, trivial⟩
  obtain ⟨u, u₁, u₂, -, ⟨φ, φ0, φ1, φ2⟩, u₃⟩ := st Empty (fun _ => Empty.elim) (fun _ _ b => b.elim) (fun b => b.elim) fun b => b.elim
  rw [show 2 * (ε / 2) = ε by ring] at TQ'
  rw [e₁] at TQ' ⊢
  clear TQ e₁ st
  generalize (Q : ℝ) ^ (ε / 2) = y at *
  rw [Nat.cast_min, le_min_iff] at TQ'
  have y2 : t ≤ y := pow_one t ▸ G 1 (by omega)
  have T1 : 1 ≤ T := by linarith
  have Ty : T * y ≤ T * y ^ 2 := by gcongr; exact le_self_pow₀ (by linarith) two_ne_zero
  have H1 : T * 2 ≤ T * y := by gcongr; linarith
  have c0 : (0 : ℝ) < 𝒬.card := by linarith [TQ'.2]
  have p0' : (0 : ℝ) < p.1 := Nat.cast_pos.2 p.2.pos
  have lp : Real.log p.1 ≤ t := et ▸ Real.log_le_log p0' (p₂.trans (le_trans (by gcongr; exact G _ (by omega)) (Ty.trans TQ'.1)))
  have tR : t ≤ t ^ (C₁ + 1) := le_self_pow₀ t1 C₁.succ_ne_zero
  obtain ⟨v, I₂, dI, v₁, v₂, g, v₃, v₄⟩ := me {nm β l} _ I' (T * y) (t ^ (C₁ + 1)) n u (by linarith) (by omega) (by linarith) (by linarith)
    (k.lo_mono _ _ _ _ _ _ _ subset_rfl le_rfl (tp C₁.le_succ) u₁)
  have Ry : (t ^ (C₁ + 1)) ^ (C₂ * n) * (T * y) ≤ T * y ^ 2 := by
    rw [← pow_mul, mul_comm, mul_assoc, sq]; gcongr
    · linarith
    · exact G _ (by rw [← mul_assoc, pow_succ n 12]; gcongr; exact le_trans (by omega) (Nat.le_self_pow (by norm_num) n))
  obtain ⟨s, s0, es⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 t0, Real.sq_sqrt t0.le⟩
  obtain ⟨δ, eδ⟩ : ∃ δ, δ = s / Real.log t ^ (c + 1) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [eδ]; positivity
  have δ2 : t / Real.log t ^ ((c + 1) * 2) = δ ^ 2 := by rw [eδ, div_pow, es, pow_mul]
  have δs : δ ≤ s := eδ ▸ div_le_self s0.le (one_le_pow₀ l1)
  have δt : 54 * (w + 1) * (δ * s) ≤ t / Real.log t ^ c :=
    (mul_le_mul_of_nonneg_right lw (by positivity)).trans_eq (by rw [eδ, div_mul_eq_mul_div, ← sq, es]; field_simp; ring)
  have δn : (n : ℝ) ^ 4 ≤ δ ^ 2 := by
    rw [← δ2, le_div_iff₀ (by positivity)]
    refine le_trans ?_ nt
    rw [show 20 = 4 + 16 from rfl, pow_add]; gcongr
    exact ((pow_le_pow_right₀ l1 (by omega)).trans l₁).trans (le_self_pow₀ n1 (by norm_num))
  have δ1' : 1 ≤ δ ^ 2 := (one_le_pow₀ n1).trans δn
  have δ1 : 1 ≤ δ := (abs_le_of_sq_le_sq' (by rwa [one_pow]) δ0.le).2
  have uδ : nrm u / √n ≤ δ := (abs_le_of_sq_le_sq' (by
    rw [div_pow, Real.sq_sqrt (by linarith), ← δ2, div_le_div_iff₀ (by linarith) (by positivity)]
    refine (mul_le_mul_of_nonneg_right u₂ (by positivity)).trans ?_
    rw [mul_comm _ t, mul_assoc, ← pow_add]; gcongr
    exact (pow_le_pow_right₀ l1 (by omega)).trans l₁) δ0.le).2
  rw [δ2] at φ1 u₃
  have r₁ : ∑ q ∈ 𝒬, (12 * δ ^ 2 + 3 * g q ^ 2 + 3 * φ q) ≤ 21 * δ ^ 2 * 𝒬.card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_c, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [mk_le v₃ 𝒬, TQ'.2, mul_le_mul_of_nonneg_right δ1' c0.le]
  have r₂ : ∀ q ∈ 𝒬, ∀ h E, JetTheory.Unif E → pr (fun ω => E ω ≠ JetTheory.rs _ (iv (coord β l)) ω) ≤ (q.1 : ℝ)⁻¹ → dist (A.reduceFiltration q v) (z1 (𝒮 q h).1 a T (j + 1) E) ^ 2 ≤ 12 * δ ^ 2 + 3 * g q ^ 2 + 3 * φ q := fun q m h E b c => by
    have := φ2 q m h E b c
    refine (pow_le_pow_left₀ dist_nonneg ((dist_triangle _ (projLivesOn {nm β l} (A.reduceFiltration q u)) _).trans (add_le_add_left ((v₄ q).trans (show _ ≤ 2 * δ + g q by linarith)) _)) 2).trans ?_
    generalize dist (projLivesOn {nm β l} (A.reduceFiltration q u)) _ = d at this ⊢
    nlinarith only [this, sq_nonneg (2 * δ - g q), sq_nonneg (2 * δ - d), sq_nonneg (g q - d)]
  have r₃ : ∀ q ∈ 𝒬, ∀ h E, JetTheory.Unif E → _ := fun q m h E b => nrm1 (hZ.2 _ _ _ (𝒮 q h).1 a T) (E := E)
    (by linarith [TQ'.1, show (Q : ℝ) ≤ q.1 by exact_mod_cast (hQ q m).1]) jw b
  refine ⟨v.ctr, I₂, dI, k.lo_mono _ _ _ _ _ _ _ (Finset.insert_eq _ _).ge Ry (by rw [← pow_mul]; exact tp (by omega)) v₁, Fil.mean_centered (mass_arith A) _,
    ⟨_, fun q => by linarith [φ0 q, sq_nonneg (g q)], r₁.trans (by gcongr; nlinarith only [δt, δs, δ0, w0, mul_pos δ0 s0]), fun q m h E b c =>
      le_trans (pow_le_pow_left₀ dist_nonneg (reduction_center q v ▸ dist_center_le_of_mean_eq_zero _ (r₃ q m h E b).2) 2) (r₂ q m h E b c)⟩, le_trans ?_ δt⟩
  obtain ⟨q, m, r₄⟩ := Finset.exists_le_of_sum_le (Finset.card_pos.1 (Nat.cast_pos.1 c0)) (r₁.trans_eq (sum_c _).symm)
  have qβ : q.1 ^ (w + 1) ≤ β := le_trans ((Nat.pow_le_pow_left (hQ q m).2 _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega))) β₁
  have q2 := q.2.two_le.trans ((Nat.le_self_pow w.succ_ne_zero _).trans qβ)
  haveI : NeZero β := ⟨by omega⟩
  have uX := unif1 (Vars.unif_coord_one q2 l)
  obtain ⟨E, b₁, -, b₂⟩ := hats (β := fun _ : Unit => β) (q.1 ^ w) (X := fun _ => coord β l) uX (Vars.indep_const uX.1) fun _ => (Nat.pow_le_pow_right q.2.pos w.le_succ).trans qβ
  replace b₁ := (unif_pi_iff.1 b₁).1 ()
  have r₅ := (abs_le_of_sq_le_sq' (b := 5 * δ) ((r₂ q m (Q7.trans (hQ q m).1) _ b₁ ((b₂ ()).trans (by
    rw [div_le_iff₀ (by positivity), le_inv_mul_iff₀ (Nat.cast_pos.2 q.2.pos)]; rw [pow_succ'] at qβ; exact_mod_cast qβ))).trans (by linarith)) (by linarith)).2
  obtain ⟨f₁, f₂⟩ := norm_residueFil_sq_le_and_mean_eq_zero (A := A) hF p (j + 1) β l
  replace u₃ := (abs_le_of_sq_le_sq' u₃ δ0.le).2
  push_cast at f₁
  refine last δ0.le δs w0 (nrm_nonneg _) (nrm_nonneg (z1 (𝒮 q (Q7.trans (hQ q m).1)).1 a T (j + 1) (E ()))) dist_nonneg (f₁.trans ?_)
    (abs_le_of_sq_le_sq' (f₁.trans ?_) (by positivity)).2 ((dist_triangle _ _ _).trans (add_le_add_left u₃ _)) ?_ (projectionStatement_holds.2 A p _ u) ?_
  · have o := abs_le.1 (hZ.1 a T (by linarith) aT)
    have u₁ := Real.log_le_log p0' p₂
    have u₂ := Real.log_le_log (by linarith) a₂
    rw [Real.log_div (by linarith) (by linarith)] at o
    rw [Real.log_mul (by linarith) (by positivity)] at u₁
    rw [Real.log_pow] at u₁ u₂
    have u₃ : c * Real.log t ≤ n ^ 2 := by rw [sq]; gcongr
    rw [(r₃ q m _ _ b₁).1, ← sub_le_iff_le_add', Nat.cast_add_one, ← mul_sub]
    calc _ ≤ ((j : ℝ) + 1) * (3 * n ^ 2) := by gcongr; linarith [one_le_pow₀ (n := 2) n1]
      _ ≤ n * (n * n ^ 2) := by gcongr <;> linarith
      _ ≤ _ := le_trans (le_of_eq (by ring)) δn
  · rw [mul_pow, es]
    exact mul_le_mul (jw'.trans (le_self_pow₀ (by linarith [j.cast_nonneg (α := ℝ)]) two_ne_zero)) lp (Real.log_natCast_nonneg _) (by positivity)
  · linarith [red_nrm q v, show nrm (z1 (𝒮 q (Q7.trans (hQ q m).1)).1 a T (j + 1) (E ())) ≤ _ + nrm (A.reduceFiltration q v) from dist_triangle_left _ _ _,
      show nrm v ≤ _ + nrm (projLivesOn {nm β l} u) from dist_triangle _ _ _]
  · rw [reduction_center]
    exact (dist_center_le_of_mean_eq_zero _ f₂).trans ((dist_triangle4 _ (A.reduceFiltration p (projLivesOn {nm β l} u)) (projLivesOn {nm β l} (A.reduceFiltration p u)) _).trans (by linarith [red_lip p v (projLivesOn {nm β l} u)]))
section
variable (hT : BasicLawsStatement) (hK : OneLevelLawsStatement) (hZ : JetSumStatement) (hF : JetLimitLawsStatement) (hL : JetLineStatement) (hD : LowPointNearlyNearest)
include hT hK hZ hF hL hD
theorem claim (dg : Degree A) (𝒮 : PrimeJetSystems A w) : ∀ j ≤ w, Claim dg 𝒮 j
  | 0, _ => claim0 hK hZ hF
  | j + 1, h => claim1 hK hZ hF h (step hT hK hZ hF hL (shortVariables_core_estimate hT hK hF hD) dg 𝒮 h (claim dg 𝒮 j (Nat.le_of_succ_le h)))
theorem shortVariables_inductionStep : StepStmt := fun dg _ 𝒮 j h => step hT hK hZ hF hL (shortVariables_core_estimate hT hK hF hD) dg 𝒮 h (claim hT hK hZ hF hL hD dg 𝒮 j h.le)
theorem shortJetLift : ShortJetLiftStatement := fun dg w 𝒮 => by
  obtain ⟨_, k⟩ := hK dg
  choose C h using fun j : Fin (w + 1) => claim hT hK hZ hF hL hD dg 𝒮 j (Nat.le_of_lt_succ j.2)
  refine ⟨Finset.univ.sup C, fun c ε ε0 => ?_⟩
  filter_upwards [eventually_all.2 fun j => h j c ε ε0, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1, eventually_ge_atTop 1]
    with Q h t1 Q1 t a T β j 𝒬 p et a₁ a₂ aT jw β₁ β₂ hQ TQ p₁ p₂ l I'
  simp only [Function.comp, ← et] at t1
  have e := pow_le_pow_right₀ t1 (Finset.le_sup (f := C) (Finset.mem_univ ⟨j, Nat.lt_succ_of_le jw⟩))
  obtain ⟨y, I, d, y₁, y₂⟩ := h ⟨j, Nat.lt_succ_of_le jw⟩ t a T β 𝒬 p ⟨et, e.trans a₁, a₂, aT, (Nat.pow_le_pow_right Q1 (by simp only; omega)).trans β₁, β₂, hQ, TQ,
    (mul_le_mul_of_nonneg_left e (((pow_nonneg (zero_le_one.trans t1) _).trans a₁).trans aT)).trans p₁, p₂⟩ l I'
  exact ⟨y, I, d, k.lo_mono _ _ _ _ _ _ _ subset_rfl le_rfl e y₁, y₂⟩
end

end JetModuleSystems.U
