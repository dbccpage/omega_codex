import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.UniformPairs

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Li
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {𝒥 : Jets W w (1 / 8) (AbuttingWindows p)} {E E' : NameSampleSpace → ZMod (p ^ w)}
def co (w j : ℕ) (S : Finset (AbuttingWindows p)) : Fin 2 × AbuttingWindows p × Fin w → ℝ≥0 := fun x => if x.2.1 ∈ S ∧ (x.2.2 : ℕ) + 1 = ![j, j - 1] x.1 then 1 else 0
theorem phi (hZ : JetSumStatement) (u : JetTheory.Unif (pair E E')) (l : AbuttingWindows p) (j : Fin w) :
    (∀ s : ℤ, 𝒥.comb ![fun ω => E ω + s * E' ω, E'] (co w (j + 1) {l}) = 𝒥.Phi l j E E' (s : ZMod p)) ∧
    ∀ v (r : ℝ≥0), 0 < r → dist (𝒥.Phi l j E E' v) ((𝒥.Phi l j E E' v).clip r) ≤ 4 * (2 * w * Real.log p) / r := by
  obtain ⟨l', hl⟩ : ∃ l' : ℝ, ∀ m ∈ AbuttingWindows p, l.1 ≤ m ∧ m < l' ↔ m = l.1 := by
    obtain ⟨l', h₁, h₂⟩ := (insert (l.1 + 1) ((AbuttingWindows p).filter (l.1 < ·))).exists_min_image id (by simp)
    refine ⟨l', fun m hm => ⟨fun x => le_antisymm (not_lt.1 fun y => x.2.not_ge (h₂ m (by simp [hm, y]))) x.1, fun e => ⟨e.ge, e.trans_lt ?_⟩⟩⟩
    rcases Finset.mem_insert.1 h₁ with rfl | y
    exacts [lt_add_one _, (Finset.mem_filter.1 y).2]
  have ez : ∀ V : Fin 2 → _, 𝒥.comb V (co w (j + 1) {l}) = zt 𝒥 l.1 l' ![j + 1, j + 1 - 1] V := fun V => congrArg (𝒥.comb V) (funext fun x => by
    simp only [co, ← and_assoc, hl _ x.2.1.2, Finset.mem_singleton, Subtype.ext_iff])
  have ec : ∀ (V : Fin 2 → _) (a : Fin 2 × AbuttingWindows p × Fin w → ℝ≥0), (∀ q, a q = if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0) →
      𝒥.comb V a = zt 𝒥 l.1 l' ![j + 1, j + 1 - 1] V := fun V a h => (congrArg (𝒥.comb V) (funext fun ⟨α, _⟩ => by
    rw [h]; fin_cases α <;> simp [co])).trans (ez V)
  have e₁ : ∀ s : ZMod p, 𝒥.Phi l j E E' s = zt 𝒥 l.1 l' ![j + 1, j + 1 - 1] ![fun ω => E ω + s.val * E' ω, E'] := fun s => ec _ _ fun _ => by congr
  have e₂ : 𝒥.Phi l j E E' OnePoint.infty = zt 𝒥 l.1 l' ![j + 1, j + 1 - 1] ![E', E] := ec _ _ fun _ => by congr
  have Z := hZ.2 p w W 𝒥 l.1 l'
  have jw := j.2
  refine ⟨fun s => ?_, fun v r r0 => ?_⟩
  · rw [ez, e₁]
    obtain ⟨χ, hχ⟩ : (p : ℤ) ∣ s - ((s : ZMod p).val : ℕ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)
    have hχ' : (s : ZMod (p ^ w)) = ((s : ZMod p).val : ℕ) + p * χ := by
      rw [← sub_eq_iff_eq_add', ← Int.cast_natCast, ← Int.cast_sub, hχ, Int.cast_mul, Int.cast_natCast]
    generalize (((s : ZMod p).val : ℕ) : ZMod (p ^ w)) = y at *
    rw [← (Z.tri _ _ ![1, 0] 1 !![0, p * χ; 0, 0] (unif2 u y (f := _)).1 (fun α => by fin_cases α <;> simp <;> omega)
      fun α γ => by fin_cases α <;> fin_cases γ <;> simp).2]
    congr 1
    ext α ω
    fin_cases α <;> simp [hχ', add_mul, add_assoc]
  have k : ∀ V : Fin 2 → _, _ → dist (zt 𝒥 l.1 l' ![j + 1, j + 1 - 1] V) ((zt 𝒥 l.1 l' ![j + 1, j + 1 - 1] V).clip r) ≤
      4 * (2 * w * Real.log p) / r := fun V uv => by
    obtain ⟨n, -, -, h⟩ := Z.nrm_le ![j + 1, j + 1 - 1] V uv
    refine (h r r0).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (n.trans (mul_le_mul_of_nonneg_right ?_
      (Real.log_natCast_nonneg p))) (by norm_num)) r.2)
    exact_mod_cast (show _ ≤ 2 * w by simp; omega)
  induction v using OnePoint.rec with
  | infty => exact e₂ ▸ k _ (unif2 u 0 (f := _)).2
  | coe s => exact e₁ s ▸ k _ (unif2 u s.val (f := _)).1
theorem all (T : OneLevelFiltrationLaws W) (hZ : JetSumStatement) (cn : 𝒥.CurveNorms) (u : JetTheory.Unif (pair E E')) {x : ℝ} {j ν i : ℕ} (jw : j ≤ w) (νp : ν < p) (x0 : 10 ≤ x)
    (wx : 2 * w * Real.log p ≤ x) (S : Finset (AbuttingWindows p)) (h : ∀ l ∈ S, 2 * x ≤ l.1 ∧ l.1 * x ^ 12 ≤ ν ∧ 2 * (i * x ^ 7) ≤ l.1) :
    LineIntervalCondition (fun s : ℤ => 𝒥.comb ![fun ω => E ω + s * E' ω, E'] (co w j S)) ν i (S.card * (16 / x)) := by
  have hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : Kb p) ≠ 0 := fun c a b => cast_ne a (b.trans_lt νp)
  have z0 : LineIntervalCondition (fun s : ℤ => 𝒥.comb ![fun ω => E ω + s * E' ω, E'] 0) ν i 0 := by
    rw [show (fun s : ℤ => 𝒥.comb ![fun ω => E ω + s * E' ω, E'] 0) = fun _ => 0 from funext fun s => by
      simpa using 𝒥.comb_smul _ 0 0 (unif2 u s).1]
    exact line_const₂ hK T 0
  induction S using Finset.induction_on with
  | empty => rw [show co (p := p) w j ∅ = 0 from funext fun _ => by simp [co]]; simpa using z0
  | insert l S n ih =>
    rw [Finset.card_insert_of_notMem n, Nat.cast_succ, add_one_mul, show co w j (insert l S) = co w j S + co w j {l} from
      funext fun x => by by_cases e : x.2.1 = l <;> simp [co, e, n]]
    simp only [𝒥.comb_add _ _ _ (unif2 u _).1]
    refine line_boxAdd hK T (ih fun m a => h m (Finset.mem_insert_of_mem a)) ?_
    obtain _ | j := j
    · rw [show co w 0 {l} = 0 from funext fun ⟨α, _⟩ => by fin_cases α <;> simp [co]]
      exact fun B _ _ _ N s n => (z0 B N s n).trans (by positivity)
    obtain ⟨h₁, h₂, h₃⟩ := h l (by simp)
    obtain ⟨a, b⟩ := phi (𝒥 := 𝒥) hZ u l ⟨j, jw⟩
    have e₁ : lo (1 / 8) l.1 = 31 / 32 * l.1 := by change l.1 * (1 - 1 / 8 / 4) = _; ring
    have e₂ : JetTheory.hi (1 / 8) l.1 = 17 / 16 * l.1 := by change l.1 * (1 + 1 / 8 / 2) = _; ring
    have el : ((lo (1 / 8) l.1).toNNReal : ℝ) = 31 / 32 * l.1 := by rw [e₁]; exact Real.coe_toNNReal _ (by linarith)
    rw [funext a]
    exact win T _ (lo (1 / 8) l.1).toNNReal x0 (by linarith) (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h₂) νp (by linarith)
      (fun N s h => (abs_le_of_sq_le_sq' ((cn l ⟨j, jw⟩ E E' N s u h).2.trans_le (by rw [el, e₁, e₂]; nlinarith [sq_nonneg l.1]))
        (by positivity)).2) fun v r r0 => (b v r r0).trans (by gcongr)
end Li
open Li
theorem jetLineStatement_holds (hT : BasicLawsStatement) (hZ : JetSumStatement) : JetLineStatement := by
  refine fun w c => ⟨12 * (c + 2) + 208 + 2 * w, fun p _ _ W 𝒥 t a b cn tC lt ta j ν i E E' jw hν νp hi u B _ _ _ N s n => ?_⟩
  push_cast at tC
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have t1 : 1 ≤ t := by linarith
  have t0 : 0 < t := by linarith
  have a0 : 0 < a := (pow_pos t0 _).trans_le ta
  have pw : ∀ m ≤ 12, 2 * (t ^ (c + 2)) ^ m ≤ t ^ (12 * (c + 2) + 208 + 2 * w) := fun m h => by
    refine le_trans ?_ (pow_le_pow_right₀ t1 (show (c + 2) * m + 1 ≤ _ by have := Nat.mul_le_mul_left (c + 2) h; omega))
    rw [← pow_mul, pow_succ']; gcongr; linarith
  have t2 : t * t ≤ t ^ (c + 2) := (sq t).ge.trans (pow_le_pow_right₀ t1 (by omega))
  have := all (hT _ W) hZ cn u (x := t ^ (c + 2)) (i := i) jw νp (by nlinarith)
    (le_trans (mul_le_mul (by linarith) lt (Real.log_natCast_nonneg p) t0.le) t2) (Finset.univ.filter fun l => a ≤ l.1 ∧ l.1 < b) (fun l h => by
      obtain ⟨-, h, h'⟩ := Finset.mem_filter.1 h
      have := pw 1 (by norm_num)
      have p0 : 0 < (t ^ (c + 2)) ^ 12 := by positivity
      rw [pow_one] at this
      exact ⟨by linarith, le_trans (mul_le_mul h'.le (by linarith [pw 12 le_rfl]) p0.le (by linarith)) hν,
        by linarith [mul_le_mul_of_nonneg_left (pw 7 (by norm_num)) i.cast_nonneg]⟩) B N s n
  have e : ∀ V, 𝒥.comb V (co w j (Finset.univ.filter fun l => a ≤ l.1 ∧ l.1 < b)) = zt 𝒥 a b ![j, j - 1] V := fun V =>
    congrArg (𝒥.comb V) (funext fun x => by simp only [co, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc])
  simp only [e] at this
  refine this.trans ?_
  have k : ((Finset.univ.filter fun l : AbuttingWindows p => a ≤ l.1 ∧ l.1 < b).card : ℝ) ≤ 12 * t + 1 :=
    le_trans (by exact_mod_cast (Finset.card_le_univ _).trans_eq (card_coe _)) (card_Wd lt)
  refine (mul_le_mul_of_nonneg_right k (by positivity)).trans ?_
  rw [inv_pow, pow_add, ← mul_div_assoc, div_le_iff₀ (by positivity), inv_mul_cancel_left₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (show 208 ≤ t by linarith) t0.le]

end JetModuleSystems.U
