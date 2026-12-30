import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.UniformVariables
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.Sizes

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables Sh
namespace Sh
theorem two_mul_inner_sub_le_of_dist_sq_le {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {x y z : X} {f n s : ℝ} (n0 : 0 < n) (hz : nrm z ≤ n ^ 2 * s) (h : dist x y ^ 2 ≤ f) :
    2 * ip y z - (s ^ 2 / n ^ 3 + n ^ 7 * f) ≤ 2 * ip x z := by
  have a := (product_sub_product_le z y x).trans (mul_le_mul_of_nonneg_right hz dist_nonneg)
  rw [coneInner_comm z, coneInner_comm z, dist_comm] at a
  have : 0 ≤ (s - n ^ 5 * dist x y) ^ 2 / n ^ 3 := by positivity
  rw [show (s - n ^ 5 * dist x y) ^ 2 / n ^ 3 = s ^ 2 / n ^ 3 + n ^ 7 * dist x y ^ 2 - 2 * (n ^ 2 * s * dist x y) by field_simp; ring] at this
  linarith [mul_le_mul_of_nonneg_left h (pow_pos n0 7).le]
end Sh
set_option maxHeartbeats 1600000 in
theorem step (hT : BasicLawsStatement) (hK : OneLevelLawsStatement) (hZ : JetSumStatement) (hF : JetLimitLawsStatement) (hL : JetLineStatement) (hC : ShortVariableCoreStatement) {A : Arith} (dg : Degree A) {w : ℕ} (𝒮 : PrimeJetSystems A w) {j : ℕ}
    (jw : j < w) (cl : Claim dg 𝒮 j) : Step dg 𝒮 j := by
  obtain ⟨C₀, cl⟩ := cl
  obtain ⟨C₁, co⟩ := hC dg
  obtain ⟨C₂, ln⟩ := hL w 1
  obtain ⟨C₃, k⟩ := hK dg
  refine ⟨(C₀ + 9) * C₁ + C₀ + 2 * C₂ + 1, fun c ε ε0 => ⟨(c + 2) * 26, fun c₂ => ?_⟩⟩
  filter_upwards [cl ((c + 2) * 26 + c₂) (ε / 2) (by positivity), nums ((100 * (w + 1) + (C₀ + 9) * C₁ + C₂ + C₃ * (c + 1) + c : ℕ)) c ε0, eventually_ge_atTop 7] with Q cl nu Q7
  rintro t a T β 𝒬 p ⟨et, a₁, a₂, aT, β₁, β₂, hQ, TQ, p₁, p₂⟩
  obtain ⟨n, l₀, l₁, l₂, l₃, nt, G⟩ := nu t et
  have nK : 100 * (w + 1) + (C₀ + 9) * C₁ + C₂ + C₃ * (c + 1) + c ≤ n := by exact_mod_cast l₀.trans l₃
  have nR : ∀ {x : ℕ}, x ≤ n → (x : ℝ) ≤ n := fun h => Nat.cast_le.2 h
  have C1n : (C₁ : ℝ) ≤ n := nR (le_trans (Nat.le_mul_of_pos_left C₁ (C₀ + 8).succ_pos) (show (C₀ + 9) * C₁ ≤ n by omega))
  have l100 : 100 ≤ Real.log t := le_trans (by exact_mod_cast (by omega)) l₀
  have n1 : (1 : ℝ) ≤ n := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have np : ∀ {x y : ℕ}, x ≤ y → (n : ℝ) ^ x ≤ n ^ y := fun h => pow_le_pow_right₀ n1 h
  have n' : (n : ℝ) ≤ t := (le_self_pow₀ n1 (by norm_num)).trans nt
  have t1 : 1 ≤ t := by linarith
  have t0 : 0 < t := by linarith
  have tp : ∀ {x y : ℕ}, x ≤ y → t ^ x ≤ t ^ y := fun h => pow_le_pow_right₀ t1 h
  have tw : 100 * ((w : ℝ) + 1) ≤ n := by exact_mod_cast (by omega)
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have jw' : (j : ℝ) + 1 ≤ w := by exact_mod_cast jw
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have cn : (c : ℝ) ≤ n := nR (by omega)
  have a2 : t ≤ a := (le_self_pow₀ t1 (by omega)).trans a₁
  have Q0 : (0 : ℝ) < Q := by positivity
  have n13 : n ≤ n ^ 13 := Nat.le_self_pow (by norm_num) n
  have y1 := G 0 (by omega)
  have e₁ : (Q : ℝ) ^ ε = ((Q : ℝ) ^ (ε / 2)) ^ 2 := by rw [← Real.rpow_mul_natCast Q0.le]; congr 1; push_cast; ring
  have e₂ : (Q : ℝ) ^ (2 * ε) = ((Q : ℝ) ^ (ε / 2)) ^ 4 := by rw [← Real.rpow_mul_natCast Q0.le]; congr 1; push_cast; ring
  have TQ' : T * (Q : ℝ) ^ (2 * (ε / 2)) ≤ (min Q 𝒬.card : ℕ) := le_trans (by gcongr; exacts [by linarith, by exact_mod_cast (by omega), by linarith]) TQ
  replace cl := fun b h₁ h₂ => cl t a T b 𝒬 p ⟨et, (tp (by omega)).trans a₁, a₂.trans (tp (by omega)), aT, h₁, h₂, hQ, TQ',
    le_trans (by gcongr; exacts [by linarith, by omega]) p₁, p₂.trans (by gcongr; exacts [by linarith, by omega])⟩
  rw [show 2 * (ε / 2) = ε by ring] at TQ'
  rw [e₁] at TQ' ⊢
  clear TQ e₂ e₁
  generalize (Q : ℝ) ^ (ε / 2) = y at *
  rw [pow_zero] at y1
  rw [Nat.cast_min, le_min_iff] at TQ'
  have T1 : 1 ≤ T := by linarith
  have Ty : T * y ≤ T * y ^ 2 := by gcongr; exact le_self_pow₀ y1 two_ne_zero
  have yQ : y ≤ Q := (le_mul_of_one_le_left (by linarith) T1).trans (Ty.trans TQ'.1)
  have H1 : 1 ≤ T * y := one_le_mul_of_one_le_of_one_le T1 y1
  have c0 : (0 : ℝ) < 𝒬.card := by linarith [TQ'.2]
  have p0 := p.2.pos
  have p0' : (0 : ℝ) < p.1 := by positivity
  have t2 : 2 * t ≤ t ^ 2 := by rw [sq]; gcongr; linarith
  have pt : p.1 * t ^ 2 ≤ T * y := (mul_le_mul_of_nonneg_right p₂ (by positivity)).trans (by rw [mul_assoc, ← pow_add]; gcongr; exact G _ (by omega))
  have pQ : 2 * (p.1 : ℝ) ≤ Q := by linarith [mul_le_mul_of_nonneg_left (show 2 ≤ t ^ 2 by linarith) p0'.le, TQ'.1]
  have pQ' : 2 * p.1 ≤ Q := by exact_mod_cast pQ
  have lp : Real.log (2 * p.1) ≤ t := et ▸ Real.log_le_log (by positivity) pQ
  have lp' : Real.log p.1 ≤ t := (Real.log_le_log p0' (by linarith)).trans lp
  have Tp : T * (2 * t) ^ C₂ + 1 ≤ p.1 := by
    have : 1 ≤ T * t ^ (2 * C₂) := one_le_mul_of_one_le_of_one_le T1 (one_le_pow₀ t1)
    calc _ ≤ T * t ^ (2 * C₂) + T * t ^ (2 * C₂) := by rw [pow_mul]; gcongr; rwa [← pow_mul]
      _ = T * (t ^ (2 * C₂) * 2) := by ring
      _ ≤ T * (t ^ (2 * C₂) * t) := by gcongr; linarith
      _ ≤ _ := le_trans (by rw [← pow_succ]; gcongr; omega) p₁
  have Tp' : T ≤ p.1 := (le_mul_of_one_le_right (by linarith) (one_le_pow₀ t1)).trans p₁
  have κ₁ := Nat.le_ceil (t ^ 10)
  have κ₂ : 4 * (⌈t ^ 10⌉₊ : ℝ) ≤ t ^ 11 := by
    have := Nat.ceil_lt_add_one (pow_pos t0 10).le
    rw [pow_succ t 10]; linarith [one_le_pow₀ (n := 10) t1, mul_le_mul_of_nonneg_left (show 8 ≤ t by linarith) (pow_pos t0 10).le]
  have κ0 : 0 < ⌈t ^ 10⌉₊ := Nat.ceil_pos.2 (by positivity)
  generalize ⌈t ^ 10⌉₊ = κ at *
  have tQ : t ^ 11 ≤ Q := (G 11 (by omega)).trans yQ
  obtain ⟨b, b2, s₁, s₂, s₃, s₄⟩ := sizes κ0 p0 (by exact_mod_cast (show 2 * (κ : ℝ) ≤ Q by linarith [κ.cast_nonneg (α := ℝ)])) (by omega) β₁
  have s₅ : p.1 ^ (j + 1) * b ≤ β := (Nat.le_mul_of_pos_left _ κ0).trans s₁
  have s₆ : p.1 ^ j * b ≤ β := le_trans (by gcongr <;> omega) s₅
  have s₇ : t ^ 10 * (p.1 * (p.1 ^ j * b : ℕ)) ≤ β := le_trans (mul_le_mul_of_nonneg_right κ₁ (by positivity)) (by rw [pow_succ', mul_assoc] at s₁; exact_mod_cast s₁)
  have b2' : 2 ≤ p.1 ^ j * b := b2.trans (Nat.le_mul_of_pos_left _ (by positivity))
  haveI : NeZero β := ⟨by omega⟩
  have lβ : Real.log β ≤ c * t := by rw [et, ← Real.log_pow]; exact Real.log_le_log (Nat.cast_pos.2 (by omega)) (by exact_mod_cast β₂)
  have lβ' : Real.log β ≤ n * t := lβ.trans (by gcongr)
  have l26 : (n : ℝ) ^ 26 ≤ Real.log t ^ ((c + 2) * 26) := by rw [pow_mul]; gcongr
  have d26 : t / Real.log t ^ ((c + 2) * 26) ≤ t / n ^ 26 := by gcongr
  have d26' : t / Real.log t ^ ((c + 2) * 26 + c₂) ≤ t / n ^ 26 := le_trans (by gcongr; exacts [by linarith, by omega]) d26
  have dn : ∀ {x y : ℕ}, x ≤ y → t / n ^ y ≤ t / n ^ x := fun h => by gcongr
  have d1 : 38 * (t / n) ≤ t / Real.log t ^ c := by
    rw [← mul_div_assoc, div_le_div_iff₀ n0 (by positivity), mul_comm 38, mul_assoc]; gcongr
    exact le_trans (by rw [pow_succ']; gcongr; linarith) l₁
  have d0 : ∀ {x y : ℕ}, x + y ≤ 20 → (n : ℝ) ^ x ≤ t / n ^ y := fun h => by rw [le_div_iff₀ (by positivity), ← pow_add]; exact (np h).trans nt
  obtain ⟨s, s0, es⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 t0, Real.sq_sqrt t0.le⟩
  have ns : (n : ℝ) ^ 10 ≤ s := (abs_le_of_sq_le_sq' (by rwa [← pow_mul, es]) s0.le).2
  have J1 : ((n ^ 2 : ℕ) : ℝ) + 1 ≤ 2 * n ^ 2 := by push_cast; linarith [one_le_pow₀ (n := 2) n1]
  have J2 : 2 * (n : ℝ) ^ 2 ≤ n ^ 3 := by rw [pow_succ' _ 2]; gcongr; linarith
  have J3 := (np (show 3 ≤ 20 by norm_num)).trans nt
  have B2 : 2 * (((n ^ 2 : ℕ) : ℝ) + 1) * w * t ≤ (n ^ 2 * s) ^ 2 :=
    calc _ = 2 * w * ((n ^ 2 : ℕ) + 1) * t := by ring
      _ ≤ n * n ^ 3 * t := by gcongr <;> linarith
      _ = _ := by rw [← es]; ring
  have M1 : (j : ℝ) + 1 + (n ^ 2 : ℕ) * j ≤ ((n ^ 2 : ℕ) + 1) * w := by
    linarith only [jw', mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ w by linarith only [jw']) (n ^ 2).cast_nonneg]
  have o := abs_le.1 (hZ.1 a T (by linarith) aT)
  rw [Real.log_div (by linarith) (by linarith)] at o
  have o1 : om a T ≤ 2 * t := by linarith [Real.log_le_log (by linarith) Tp', Real.log_nonneg (t1.trans a2)]
  have o0 : 0 ≤ om a T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have o2 : ((j : ℝ) + 1 + (n ^ 2 : ℕ) * j) * (Real.log p.1 - om a T) ≤ t / n := by
    have u₁ := Real.log_le_log p0' p₂
    have u₂ := Real.log_le_log (by linarith) a₂
    rw [Real.log_mul (by linarith) (by positivity)] at u₁
    rw [Real.log_pow] at u₁ u₂
    have u₃ : c * Real.log t ≤ n ^ 2 := by rw [sq]; gcongr
    calc _ ≤ ((j : ℝ) + 1 + (n ^ 2 : ℕ) * j) * n ^ 3 := by
          gcongr; rw [pow_succ' _ 2]; linarith [one_le_pow₀ (n := 2) n1, mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ n by linarith) (sq_nonneg (n : ℝ))]
      _ ≤ n ^ 3 * n * n ^ 3 := mul_le_mul_of_nonneg_right (M1.trans (mul_le_mul (J1.trans J2) (by linarith) w0 (by positivity))) (by positivity)
      _ = n ^ 7 := by ring
      _ ≤ _ := by simpa using d0 (y := 1) (by norm_num)
  have ηB : ((n : ℝ)⁻¹ ^ 6) ^ 2 * (n ^ 2 * s) = s / n ^ 10 := by field_simp
  have ηB1 : 1 ≤ s / n ^ 10 := (one_le_div (by positivity)).2 ns
  have d2 : 1 ≤ t / n := (one_le_div n0).2 n'
  refine ⟨n ^ 2, p.1 ^ j * b, by push_cast; exact (np (by norm_num)).trans l26, s₆, s₃, s₇, fun l I₀ Φ m hΦ => ?_⟩
  obtain ⟨f, rfl, rfl, hf⟩ := cf (by omega) b2' m hΦ (Ψ := fun l' U => ∃ y', Lo dg U (T * y) (t ^ C₀) y' ∧ y'.mean = 0 ∧
      ReadsInMean 𝒮 𝒬 a T j (iv (coord (p.1 ^ j * b) l')) (t / Real.log t ^ ((c + 2) * 26 + c₂)) y' ∧
      dist (A.reduceFiltration p y') (FZ (A.res p) (JetTheory.rs (p.1 ^ j) (iv (coord (p.1 ^ j * b) l')))) ^ 2 ≤ t / Real.log t ^ ((c + 2) * 26 + c₂)) fun l' I' =>
    let ⟨y', I, d, h⟩ := cl _ s₄ (s₆.trans (β₂.trans (Nat.pow_le_pow_right (by omega) (by omega)))) l' I'; ⟨I, d, y', h⟩
  choose U hU ξ x₁ x₂ x₃ x₄ using fun i => (hf i).2
  choose φ φ0 φ1 φ2 using x₃
  obtain ⟨r, er⟩ : ∃ r : ℝ≥0, (r : ℝ) = t ^ 3 := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨x₀, y₁, y₂, y₃⟩ := k.lo_F (f.I 0) r f.X (by change (3 : ℝ) ≤ r; linarith [le_self_pow₀ t1 (show 3 ≠ 0 by norm_num)]) f.dX
  rw [er] at y₁ y₃
  have uX := Vars.unif_coord_one (q := β) (by omega) f.l
  replace y₃ : dist x₀ (FZ A.toLeveledPartitionPartyModel f.X) ≤ t⁻¹ := y₃.trans (by
    rw [uX.H, ZMod.card, div_le_iff₀ (by positivity)]
    calc _ ≤ C₃ * (t + c * t) := by gcongr
      _ = (C₃ * (c + 1) : ℕ) * t := by push_cast; ring
      _ ≤ t * t := by gcongr; exact (nR (by omega)).trans n'
      _ = _ := by field_simp)
  refine ⟨f, fun i => match i with | 0 => x₀ | i + 1 => ξ i, rfl, rfl, fun i => (hf i).1, y₃, fun i => ⟨φ i, φ0 i, (φ1 i).trans (by
    gcongr; exacts [by linarith, by omega]), φ2 i⟩, fun ι _ _ z z₁ z₂ z₃ => ?_⟩
  have q7 : ∀ q ∈ 𝒬, 7 ≤ q.1 := fun q h => Q7.trans (hQ q h).1
  have lq : ∀ q ∈ 𝒬, Real.log q.1 ≤ 2 * t ∧ (Q : ℝ) ≤ q.1 := fun q h => ⟨by
    rw [et, ← Nat.cast_two, ← Real.log_pow]; exact Real.log_le_log (Nat.cast_pos.2 q.2.pos) (by exact_mod_cast (hQ q h).2), by exact_mod_cast (hQ q h).1⟩
  have νq : ∀ q ∈ 𝒬, p.1 - 1 < q.1 := fun q h => by have := (hQ q h).1; omega
  have eν : ((p.1 - 1 : ℕ) : ℝ) + 1 = p.1 := by exact_mod_cast Nat.sub_add_cancel p0
  choose ζ' E V v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ using fun q (h : q ∈ 𝒬) => test (J := n ^ 2) (p := p.1) (hT _ _) (hZ.2 _ _ _ (𝒮 q (q7 q h)).1 a T) (hF _ _) f (tw.trans n') (lq q h).1
    ((tp (by norm_num)).trans (tQ.trans (lq q h).2)) (by linarith [(lq q h).2]) jw (νq q h) (by omega) (by linarith)
    (le_trans ((Nat.pow_le_pow_left (hQ q h).2 _).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega))) s₄) s₇ (lβ'.trans (by rw [sq]; gcongr))
    fun E E' u B _ _ _ N s e => (ln _ _ (𝒮 q (q7 q h)).1 (2 * t) a T (𝒮 q (q7 q h)).2 (by linarith [nR (show C₂ ≤ n by omega)]) (lq q h).1
      (le_trans ((pow_le_pow_left₀ (by linarith) t2 _).trans (by rw [← pow_mul]; exact tp (by omega))) a₁) (j + 1) _ 1 E E' jw (by linarith) (νq q h)
      (le_trans ((by simp : _ = _).trans_le ((pow_le_pow_left₀ (by linarith) t2 C₂).trans (by rw [← pow_mul]; exact tp (by omega)))) a₁) u B N s e).trans
      (by rw [pow_one, one_div]; exact inv_anti₀ two_pos (by linarith))
  obtain ⟨ζ, eζ⟩ : ∃ ζ : ∀ q, (A.res q).M.F, ∀ q h, ζ' q h = ζ q := ⟨fun q => if h : q ∈ 𝒬 then ζ' q h else 0, fun q h => (dif_pos h).symm⟩
  simp only [eζ] at v₁ v₂ v₃ v₇ v₈
  have nζ : ∀ q ∈ 𝒬, nrm (ζ q) ≤ n ^ 2 * s := fun q h => (abs_le_of_sq_le_sq' ((v₁ q h).trans_le
    ((mul_le_mul M1 o1 o0 (by positivity)).trans (le_trans (le_of_eq (by ring)) B2))) (by positivity)).2
  have Ry : (t ^ (C₀ + 9)) ^ (C₁ * n ^ 12) * (T * y) ≤ T * y ^ 2 := by
    rw [← pow_mul, mul_comm, mul_assoc, sq]; gcongr
    exact G _ (by rw [← mul_assoc, pow_succ' n 12]; gcongr; omega)
  obtain ⟨u, u₁, u₂, u₃, u₄⟩ := co 𝒬 p j (n ^ 2) (p.1 - 1) (n ^ 12) (2 * κ) β b f (fun i => match i with | 0 => x₀ | i + 1 => ξ i) (T * y) (t ^ (C₀ + 9)) (n ^ 2 * s) ((n : ℝ)⁻¹ ^ 6)
    (Option ι) (fun q o => o.elim (ζ q) (z q)) b2 s₅ s₂ (Nat.pow_pos (by omega)) (Nat.pow_lt_pow_right (by omega) (by norm_num)) (le_trans (by omega) (Nat.le_self_pow (by norm_num) n))
    (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ n1)) (le_of_eq (by push_cast; field_simp)) (ηB ▸ ηB1)
    (by
      have := Real.log_le_log (by positivity) κ₂
      rw [Real.log_pow] at this
      calc _ = Real.log (4 * κ) := by push_cast; ring_nf
        _ ≤ n ^ 2 := this.trans (by rw [sq]; push_cast; gcongr; linarith)
        _ ≤ t / n ^ 8 := d0 (by norm_num)
        _ = _ := by rw [← es]; field_simp)
    (calc _ = n ^ 14 * s := by push_cast; ring
      _ ≤ t * t := by gcongr; exacts [(np (by norm_num)).trans nt, es ▸ le_self_pow₀ ((one_le_pow₀ n1).trans ns) two_ne_zero]
      _ ≤ _ := by rw [← sq]; exact tp (by omega))
    (by omega) νq (by rw [eν]; exact le_trans (by gcongr; linarith) pt) (Ry.trans TQ'.2)
    (by
      rintro (_ | i) -
      exacts [⟨k.lo_mono _ _ _ _ _ _ _ subset_rfl H1 (by rw [← pow_mul]; exact tp (by omega)) y₁, y₂⟩, ⟨k.lo_mono _ _ _ _ _ _ _ (hU i) le_rfl (tp (by omega)) (x₁ i), x₂ i⟩])
    (le_trans (by
      calc _ ≤ (n ^ 2 : ℕ) * w * t + (n ^ 2 : ℕ) * w * t := by
            gcongr
            · exact lβ'.trans (by gcongr; push_cast; exact (le_self_pow₀ n1 two_ne_zero).trans (le_mul_of_one_le_right (by positivity) (by linarith)))
        _ ≤ _ := by linarith [mul_nonneg w0 t0.le]) B2)
    (le_trans ((mul_le_mul (J1.trans (J2.trans J3)) y₃ dist_nonneg t0.le).trans_eq (mul_inv_cancel₀ t0.ne')) (ηB ▸ ηB1))
    (fun i _ => (mul_le_mul (J1.trans J2) (abs_le_of_sq_le_sq' (b := s / n ^ 13) ((x₄ i).trans (d26'.trans_eq (by rw [← es]; field_simp))) (by positivity)).2
      dist_nonneg (by positivity)).trans_eq (by field_simp))
    (by rintro q h (_ | o); exacts [nζ q h, (abs_le_of_sq_le_sq' ((z₁ q h o).trans B2) (by positivity)).2])
    (fun i l => ex_all c0 (by
      rw [ηB]
      rintro (_ | o)
      · exact (Finset.sum_le_sum fun q h => pow_le_pow_left₀ dist_nonneg ((v₂ q h i l).trans ηB1) 2).trans_eq (sum_c _)
      · exact (z₂ o i l).trans (by gcongr; exact d26.trans ((dn (show 20 ≤ 26 by norm_num)).trans_eq (by rw [← es]; field_simp)))))
    (9 * (t / n)) (by
      have g₁ : Real.log β / (n ^ 2 : ℕ) ≤ t / n := by push_cast; exact (div_le_div_of_nonneg_right lβ' (by positivity)).trans_eq (by field_simp)
      have g₂ : C₁ * (n : ℝ)⁻¹ ^ 6 * (n ^ 2 * s) ^ 2 ≤ t / n := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C1n (by positivity)) (by positivity)).trans_eq (by rw [← es]; field_simp)
      refine le_trans (add_le_add (add_le_add (add_le_add_left (ex_all (c := 6 * (t / n) - (j + 1 + (n ^ 2 : ℕ) * j) * om a T) c0 ?_) _) g₁) g₂) (by linarith)
      rintro (_ | o)
      · refine (Finset.sum_le_sum (g := fun q => 5 * (t / n) - (j + 1 + (n ^ 2 : ℕ) * j) * om a T + n ^ 7 * ∑ i ∈ Finset.range (n ^ 2), φ i q) fun q h => ?_).trans ?_
        · have g₃ := Finset.sum_le_sum fun i (l : i ∈ Finset.range (n ^ 2)) => show 2 * (j * om a T) - (s ^ 2 / n ^ 3 + n ^ 7 * φ i q) ≤ 2 * ip (A.reduceFiltration q (ξ i)) (ζ q) from
            let ⟨E', a, b, c⟩ := v₈ q h i (Finset.mem_range.1 l); c ▸ two_mul_inner_sub_le_of_dist_sq_le n0 (nζ q h) (φ2 i q h _ E' a b)
          have g₄ := (product_sub_product_le (ζ q) (FZ _ f.X) (A.reduceFiltration q x₀)).trans (mul_le_mul ((nζ q h).trans (show _ ≤ t by
            rw [← es, sq s]; gcongr; exact (np (by norm_num)).trans ns)) (show _ ≤ t⁻¹ by rw [← reduction_varFiltration q uX.1, dist_comm]; exact (red_lip _ _ _).trans y₃) dist_nonneg t0.le)
          rw [mul_inv_cancel₀ t0.ne', coneInner_comm, coneInner_comm (ζ q)] at g₄
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at g₃
          rw [show ((n ^ 2 : ℕ) : ℝ) * (s ^ 2 / n ^ 3) = t / n by rw [← es]; push_cast; field_simp] at g₃
          simp only [Finset.sum_range_succ', Option.elim, v₁ q h]
          linarith [v₃ q h]
        · rw [Finset.sum_add_distrib, sum_c, ← Finset.mul_sum, Finset.sum_comm]
          have := (Finset.sum_le_sum fun i (_ : i ∈ Finset.range (n ^ 2)) => (φ1 i).trans (mul_le_mul_of_nonneg_right (d26'.trans (dn (show 10 ≤ 26 by norm_num))) c0.le))
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
          linarith [(mul_le_mul_of_nonneg_left this (pow_pos n0 7).le).trans_eq (show _ = t / n * 𝒬.card by push_cast; field_simp)]
      · have := (z₃ o).trans (mul_le_mul_of_nonneg_right (d26.trans (dn (show 1 ≤ 26 by norm_num))) c0.le)
        rw [Finset.sum_add_distrib, sum_c, pow_one] at this
        exact (le_sub_iff_add_le.2 this).trans (by linarith [mul_pos (div_pos t0 n0) c0]))
  have u₅ := ex_one c0 (by rw [card_option]; exact Nat.succ_le_succ (card_le_one_iff_subsingleton.2 ‹_›)) (by positivity) u₃
  have d1' := mul_le_mul_of_nonneg_right d1 c0.le
  have d2' := mul_le_mul_of_nonneg_right d2 c0.le
  refine ⟨u, k.lo_mono _ _ _ _ _ _ _ subset_rfl Ry (by rw [← pow_mul]; exact tp (by omega)) u₁, ?_, fun o => (u₅ (some o)).trans (by linarith),
    ⟨fun q => 2 * dist (A.reduceFiltration q u) (ζ q) ^ 2 + 2, fun _ => by positivity, ?_, fun q h h' E' a' b => ?_⟩, (pow_le_pow_left₀ dist_nonneg u₄ 2).trans ?_⟩
  · calc _ ≤ (n * (n ^ 2 * s)) ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) (u₂.trans (mul_le_mul_of_nonneg_right C1n (by positivity))) 2
      _ = n ^ 6 * t := by rw [← es]; ring
      _ ≤ _ := by gcongr; exact (np (by norm_num)).trans l26
  · rw [Finset.sum_add_distrib, sum_c, ← Finset.mul_sum]
    linarith [show ∑ q ∈ 𝒬, dist (A.reduceFiltration q u) (ζ q) ^ 2 ≤ _ from u₅ none]
  · have g₁ := lipschitz_dist_projLivesOn_le (f.I 0 ∪ V q h) (A.reduceFiltration q u) (ζ q)
    rw [v₇ q h, projectionStatement_holds.1 _ _ _ _ (red_on q (k.lo_on _ _ _ _ u₁)) (v₅ q h)] at g₁
    have iq : (q.1 : ℝ)⁻¹ ≤ t⁻¹ ^ 10 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ((tp (by norm_num)).trans (tQ.trans (lq q h).2))
    have g₂ := (hat_le (hZ.2 _ _ _ (𝒮 q h').1 a T) (tw.trans n') (lq q h).1 (j + 1) (v₄ q h) a' ((parts_lemma121 _ _ _).trans ((add_le_add (v₆ q h)
      ((prob_congr₂ fun _ => ne_comm).trans_le b)).trans (by linarith [pow_pos (inv_pos.2 t0) 10])))).trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ t1))
    exact (pow_le_pow_left₀ dist_nonneg ((dist_triangle _ _ _).trans (add_le_add g₁ g₂)) 2).trans (by nlinarith only [sq_nonneg (dist (A.reduceFiltration q u) (ζ q) - 1)])
  · have g₁ : Real.log β / (n ^ 2 : ℕ) ≤ t / n := by push_cast; exact (div_le_div_of_nonneg_right lβ' (by positivity)).trans_eq (by field_simp)
    refine (add_sq_le).trans ?_
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (div_nonneg (Real.log_natCast_nonneg _) (by positivity))]
    linarith

end JetModuleSystems.U
