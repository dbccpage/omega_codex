import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.GhostLifts.ReductionBound
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.GhostLifts.Numerics


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Gh
open Finset Real
variable {A : Arith} {dg : Degree A} {w : ℕ} {𝒮 : PrimeJetSystems A w} {𝒮₁ : PrimeJetSystems A 1}
theorem lin (hT : BasicLawsStatement) (hZ : JetSumStatement) (hC : JetWindowStatement) : ∃ C₀, ∀ {Ck} (_ : HeightReductionLaws dg Ck) {C c K Q t a T L β β' i j J ε 𝒬 𝓛 R e u} {f : CompanionConfiguration β β'} {p : ℕ},
    C₀ ≤ C → K = C → Hy w C c ε Q t a T L β i (j + 1) 𝒬 𝓛 → Fa w C c K Q t a T L β →
    BandLiftData dg Ck 𝒮₁ 𝓛 f j J (fun r => Q ^ (i + r) * a) (fun r => Q ^ (i + r) * T) (Q ^ (w + 1)) R e u → T * t ^ C ≤ p → p ≤ T * t ^ (C + 1) →
    t ^ 10 * (p * β') ≤ β → ∀ q ∈ 𝒬, ∀ r < J, dv (p - 1) p (f.B r).g (A.reduceFiltration q (JetTheory.boxSum (BandLiftCombination j u) (J + 1))) ≤ 20 * (J + 1) * (j + 1) * e := by
  obtain ⟨C₀, h⟩ := Vb.lines_as_modules hZ hC 1 1
  refine ⟨4 * C₀ + 8, ?_⟩
  rintro Ck k C c _ Q t a T L β β' i j J ε 𝒬 𝓛 R e u f p hC rfl H F D p₁ p₂ p₃ q m r l
  obtain ⟨l₁, l₂, l₃, Q1, l₄⟩ := F.l
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have pw := fun {n n'} (h : n ≤ n') => pow_le_pow_right₀ t1 h
  have T1 : 1 ≤ T := by linarith [F.ta, H.aT]
  have p1 : (1 : ℝ) ≤ p := (one_le_mul_of_one_le_of_one_le T1 (one_le_pow₀ t1)).trans p₁
  have p0 : 1 ≤ p := Nat.one_le_cast.1 p1
  have pQ : (p : ℝ) ≤ Q := p₂.trans F.TQ
  have pQ' : p ≤ Q := Nat.cast_le.1 pQ
  have ij : i + j < w := H.ij
  obtain ⟨q₁, q₂⟩ := H.q q m
  have c0 : 0 < c := Nat.pos_of_ne_zero fun e => by rw [e] at q₂; linarith [F.Q7]
  have q₃ : ((q.1 ^ (i + j) : ℕ) : ℝ) ≤ t * Q ^ (i + j) := (Nat.cast_le.2 (Nat.pow_le_pow_left q₂ _)).trans (by
    rw [mul_pow, Nat.cast_mul, Nat.cast_pow Q]; gcongr
    exact (F.n ((Nat.pow_le_pow_right c0 ij.le).trans (by omega))).trans F.lt)
  have q₄ : (Q : ℝ) ^ (i + j) ≤ (q.1 ^ (i + j) : ℕ) := by exact_mod_cast Nat.pow_le_pow_left q₁ _
  have C4 : 4 * (C₀ : ℝ) ≤ t := by exact_mod_cast (F.n (x := 4 * C₀) (by omega)).trans F.lt
  have n1 : 1 ≤ Q ^ (i + j) * T * (t ^ 2) ^ C₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ Q1) T1) (one_le_pow₀ (one_le_pow₀ t1))
  obtain ⟨n, n₁, n₂⟩ : ∃ n : ℕ, Q ^ (i + j) * T * (t ^ 2) ^ C₀ ≤ n ∧ n ≤ Q ^ (i + j) * T * (t ^ 2) ^ C₀ * t :=
    ⟨_, Nat.le_ceil _, by nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans n1)]⟩
  rw [← pow_mul, mul_assoc, ← pow_succ] at n₂
  have β0 : (0 : ℝ) < β := Nat.cast_pos.2 (lt_of_lt_of_le (pow_pos (by linarith [F.Q7, F.QL]) _) F.Lβ)
  refine D.dv k hZ hT (l := i + j) (n := n) (μ := 2 / t ^ 10) (ε := (t ^ 2)⁻¹ ^ 1 + C₀ * 2 ^ (1 - 1) * t ^ 2 / t ^ 3) (ρ := t ^ 3) l (by omega) (by omega) ?_ ?_ ?_ fun P m => ?_
  · have : log (2 * p) ≤ 2 * t := (log_le_log (by linarith) (show (2 * p : ℝ) ≤ Q ^ 2 by nlinarith [F.tQ, pw (show 1 ≤ 20 by omega)])).trans_eq (by rw [log_pow, H.ht]; rfl)
    rw [Nat.sub_add_cancel p0, Nat.cast_mul]
    calc _ ≤ Q * (t * Q ^ (i + j)) * (t * t) := by gcongr; exacts [add_nonneg zero_le_one (log_nonneg (by linarith)), by nlinarith]
      _ = Q ^ (i + j + 1) * t ^ 3 := by ring
      _ ≤ Q ^ w * Q := by gcongr; exacts [ij, (pw (by omega)).trans F.tQ]
      _ = _ := (pow_succ _ _).symm
  · have : ((p + (p - 1) : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast (by omega)
    rw [div_le_div_iff₀ β0 (by positivity)]
    calc _ ≤ 2 * p * β' * t ^ 10 := by gcongr
      _ ≤ _ := by linarith
  · have a₁ : √(n / ((p - 1 + 1) * q.1 ^ (i + j) : ℕ)) ≤ 1 / (2 * t ^ 3) := sqrt_le_iff.2 ⟨by positivity, by
      rw [Nat.sub_add_cancel p0, Nat.cast_mul]
      calc _ ≤ Q ^ (i + j) * T * t ^ (2 * C₀ + 1) / (T * t ^ (2 * C₀ + 8) * Q ^ (i + j)) := by
            gcongr; exact (mul_le_mul_of_nonneg_left (pw (by omega)) (by linarith)).trans p₁
        _ = 1 / (t * t ^ 6) := by field_simp; ring
        _ ≤ 1 / (4 * t ^ 6) := by gcongr; linarith
        _ = _ := by field_simp; ring⟩
    have a₂ := mul_le_mul_of_nonneg_left a₁ (pow_pos t0 3).le
    have a₃ : (t ^ 2)⁻¹ ≤ 4⁻¹ := inv_anti₀ four_pos (by nlinarith)
    have a₄ : C₀ * 2 ^ (1 - 1) * t ^ 2 / t ^ 3 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; simp only [Nat.sub_self, pow_zero]; nlinarith [sq_nonneg t]
    rw [show t ^ 3 * (1 / (2 * t ^ 3)) = 1 / 2 by field_simp] at a₂
    rw [pow_one]; linarith
  obtain ⟨P₁, P₂⟩ := H.l P m
  have QP : (Q : ℝ) ≤ P.1 := Nat.cast_le.2 (F.QL.trans P₁)
  have lP : log P.1 ≤ t ^ 2 := ((log_le_log (by linarith) (Nat.cast_le.2 P₂)).trans F.lL).trans l₃
  refine ⟨by linarith [F.QL, Nat.sub_lt p0 one_pos], ?_, ?_, fun h7 E E' v => h _ _ _ _ _ _ (𝒮₁ P h7).2 (by nlinarith) lP
    ((pow_mul _ _ _).ge.trans (((pw (by omega)).trans H.a₁).trans (l₄ _))) 1 n _ E E' le_rfl n₁ ?_ ?_ v _ (by positivity)⟩
  · rw [inv_eq_one_div]; gcongr; exacts [one_le_two, ((pw (by omega)).trans F.tQ).trans QP]
  · have a₁ : 4 * (2 / t ^ 10) * t ^ 2 ≤ (1 / 64) ^ 2 := by
      rw [show 4 * (2 / t ^ 10) * t ^ 2 = 8 / t ^ 8 by field_simp; ring, div_le_iff₀ (by positivity)]; nlinarith [pw (show 2 ≤ 8 by omega)]
    have a₂ := sqrt_le_iff.2 ⟨by norm_num, (le_mul_of_one_le_right (by positivity) (one_le_pow₀ t1)).trans a₁⟩
    have a₃ := mul_le_mul_of_nonneg_left lP (show 0 ≤ 4 * (2 / t ^ 10) by positivity)
    rw [Nat.cast_one, mul_one]; linarith
  · exact lt_of_le_of_lt (by exact_mod_cast n₂.trans (F.b H.aT ij (pw (by omega)))) ((Nat.pow_lt_pow_right (by linarith [F.Q7]) (by omega : w < 2 * w + 2)).trans_le (H.QL.trans P₁))
  · calc _ ≤ t * Q ^ (i + j) * (t ^ 2) ^ C₀ := by gcongr
      _ = Q ^ (i + j) * t ^ (2 * C₀ + 1) := by ring
      _ ≤ _ := by gcongr; exact (pw (by omega)).trans H.a₁
section
variable {C c K Q L β i j : ℕ} {t a T ε : ℝ} {𝒬 𝓛 : Finset Nat.Primes} (H : Hy w C c ε Q t a T L β i j 𝒬 𝓛) (F : Fa w C c K Q t a T L β)
include H F
theorem prime : (∃ p : ℕ, p.Prime ∧ T * t ^ C ≤ p ∧ p ≤ T * t ^ (C + 1)) ∧ 2 ≤ t ^ (C + 1) ∧ 2 * T ≤ Q ∧
    ∀ r r', r < r' → (Q : ℝ) ^ (i + r) * T ≤ Q ^ (i + r') * a := by
  obtain ⟨l₁, l₂, l₃, Q1, l₄⟩ := F.l
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have x1 : 1 ≤ log t := by linarith
  have pw := fun {n n'} (h : n ≤ n') => pow_le_pow_right₀ t1 h
  have aT := H.aT
  have ta := F.ta
  have n1 : 1 ≤ T * t ^ C := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ t1)
  obtain ⟨p, pp, p₁, p₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈T * t ^ C⌉₊ (Nat.ceil_pos.2 (by linarith)).ne'
  have p₃ : T * t ^ C ≤ p := (Nat.le_ceil _).trans (Nat.cast_le.2 p₁.le)
  have p₄ : p ≤ T * t ^ (C + 1) := by
    have : (p : ℝ) ≤ 2 * ⌈T * t ^ C⌉₊ := by exact_mod_cast p₂
    rw [pow_succ]; nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans n1)]
  have T2 : 2 ≤ t ^ (C + 1) := le_trans (by linarith) (le_self_pow₀ t1 C.succ_ne_zero)
  have TQ : 2 * T ≤ Q := by nlinarith [F.TQ]
  refine ⟨⟨p, pp, p₃, p₄⟩, T2, TQ, fun r r' c => ?_⟩
  calc _ ≤ (Q : ℝ) ^ (i + r) * Q := by gcongr; linarith
        _ ≤ Q ^ (i + r') := (pow_succ _ _).ge.trans (pow_le_pow_right₀ Q1 (by omega))
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
theorem topBand_aux_first {Ck c₄ c₁ n J : ℕ} (jw : j ≤ w) (hk : Ck ≤ K) (hn : c₁ + 1 ≤ n) (J₁ : J ≤ log t ^ c₁) (g₁ : (2 * (c₄ * Ck * Ck * Ck + 1 + c₄ * Ck * Ck + c₄ * Ck * w) : ℕ) ≤ log t)
    (g₂ : log t ^ n ≤ √t) (g₃ : ∀ M : ℕ, M ≤ log t ^ n → t ^ M ≤ (Q : ℝ) ^ (1 : ℝ)) : log t ≤ √t ∧ (J + 1 : ℕ) ≤ t ∧
    (((t ^ c₄) ^ Ck) ^ Ck) ^ Ck * (Ck * (((t ^ c₄) ^ Ck) ^ (Ck * (J + 1)) * ((t ^ c₄) ^ (Ck * j) * Q ^ (w + 1)))) ≤ 𝓛.card := by
  obtain ⟨l₁, l₂, l₃, Q1, l₄⟩ := F.l
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have x1 : 1 ≤ log t := by linarith
  have pw := fun {n n'} (h : n ≤ n') => pow_le_pow_right₀ t1 h
  have s1 : log t ≤ √t := (le_self_pow₀ x1 (by omega)).trans g₂
  have st := mul_self_sqrt t0.le
  have J₂ : (J + 1 : ℕ) ≤ 2 * log t ^ c₁ := by push_cast; linarith [one_le_pow₀ (n := c₁) x1]
  refine ⟨s1, J₂.trans (by nlinarith [(pow_le_pow_right₀ x1 (show c₁ ≤ n by omega)).trans g₂]), ?_⟩
  · have := g₃ (c₄ * Ck * Ck * Ck + 1 + c₄ * Ck * Ck * (J + 1) + c₄ * Ck * j) (by
      calc _ ≤ (((c₄ * Ck * Ck * Ck + 1 + c₄ * Ck * Ck + c₄ * Ck * w) * (J + 1) : ℕ) : ℝ) := Nat.cast_le.2 (by
            have := Nat.mul_le_mul_left (c₄ * Ck) jw
            nlinarith [Nat.zero_le ((c₄ * Ck * Ck * Ck + 1 + c₄ * Ck * w) * J)])
        _ ≤ log t / 2 * (2 * log t ^ c₁) := by rw [Nat.cast_mul] at g₁ ⊢; gcongr; rw [Nat.cast_two] at g₁; linarith
        _ = log t ^ (c₁ + 1) := by ring
        _ ≤ _ := pow_le_pow_right₀ x1 (by omega))
    calc _ ≤ (((t ^ c₄) ^ Ck) ^ Ck) ^ Ck * (t * (((t ^ c₄) ^ Ck) ^ (Ck * (J + 1)) * ((t ^ c₄) ^ (Ck * j) * Q ^ (w + 1)))) := by
          gcongr; exact (F.n (by omega)).trans F.lt
      _ = t ^ (c₄ * Ck * Ck * Ck + 1 + c₄ * Ck * Ck * (J + 1) + c₄ * Ck * j) * Q ^ (w + 1) := by ring
      _ ≤ Q * Q ^ (w + 1) := by gcongr; simpa using this
      _ ≤ _ := by exact_mod_cast (pow_succ' _ _).ge.trans H.card
theorem topBand_aux_second (hZ : JetSumStatement) : (∀ r, |om (Q ^ (i + r) * a) (Q ^ (i + r) * T) - om a T| ≤ 2) ∧ om a T ≤ t := by
  obtain ⟨l₁, l₂, l₃, Q1, l₄⟩ := F.l
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have x1 : 1 ≤ log t := by linarith
  have pw := fun {n n'} (h : n ≤ n') => pow_le_pow_right₀ t1 h
  have aT := H.aT
  have ta := F.ta
  have TQ := (prime H F).2.2.1
  have o := abs_le.1 (hZ.1 a T (by linarith) aT)
  exact ⟨fun r => by
      have := abs_le.1 (hZ.1 _ _ (le_trans (by linarith) (l₄ (i + r))) (mul_le_mul_of_nonneg_left aT (by positivity)))
      rw [mul_div_mul_left _ _ (by positivity)] at this
      exact abs_le.2 ⟨by linarith, by linarith⟩, by
      rw [log_div (by linarith) (by linarith)] at o
      linarith [log_le_log t0 ta, log_le_log (by linarith) (show T ≤ Q by linarith), H.ht]⟩
omit H in
theorem topBand_aux_third {Ck} (k : HeightReductionLaws dg Ck) (hF : JetLimitLawsStatement) (hk : 2 * Ck ≤ K) (s1 : log t ≤ √t) {β'} (f : CompanionConfiguration β β') : ∃ G, Lo dg (f.I 0) 1 ((t ^ 3) ^ 3) G ∧
    dist G (FZ A.toLeveledPartitionPartyModel (coord β f.l)) ≤ t⁻¹ ∧ nrm G ≤ √t * log t := by
  obtain ⟨l₁, l₂, l₃, Q1, l₄⟩ := F.l
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have x1 : 1 ≤ log t := by linarith
  have pw := fun {n n'} (h : n ≤ n') => pow_le_pow_right₀ t1 h
  have st := mul_self_sqrt t0.le
  have β2 : 2 ≤ β := by linarith [F.Q7, F.QL, (Nat.le_self_pow (by omega) _).trans F.Lβ]
  have : NeZero β := ⟨by omega⟩
  have uX := Vars.unif_coord_one β2 f.l
  have HX : JetTheory.H (coord β f.l) ≤ log t * t := by rw [uX.H, ZMod.card]; exact F.lβ
  obtain ⟨G, G₁, -, G₂⟩ := k.lo_F (f.I 0) ⟨t ^ 3, by positivity⟩ (coord β f.l) (show (3 : ℝ) ≤ t ^ 3 by linarith [pw (show 1 ≤ 3 by omega)])
    ((Vars.dependsOn_coord β f.l).mono (by simpa using f.mem₀))
  have G₃ : dist G (FZ A.toLeveledPartitionPartyModel (coord β f.l)) ≤ t⁻¹ := G₂.trans (by
    have : 2 * (Ck : ℝ) ≤ log t := by exact_mod_cast F.n (x := 2 * Ck) (by omega)
    change _ / t ^ 3 ≤ _
    rw [div_le_iff₀ (by positivity), show t⁻¹ * t ^ 3 = t * t by field_simp]
    calc _ ≤ log t / 2 * (2 * (log t * t)) := by gcongr; exacts [add_nonneg zero_le_one (H_nonneg _), by linarith, by nlinarith]
      _ = log t * log t * t := by ring
      _ ≤ _ := by gcongr; nlinarith)
  have G₄ : nrm G ≤ √t * log t := (dist_triangle _ _ _).trans ((add_le_add (G₃.trans (inv_le_one_of_one_le₀ t1)) (abs_le_of_sq_le_sq' (b := √t * log t / 2)
    (((((hF _ _).nrm _ uX.1).1.trans_le HX)).trans (by rw [div_pow, mul_pow, sq_sqrt t0.le]; nlinarith [mul_pos t0 (one_pos.trans_le x1)])) (by positivity)).2).trans (by nlinarith))
  exact ⟨G, G₁, G₃, G₄⟩
theorem topBand_aux_fourth (hM : JetProductMassStatement) {P} (d : P ∈ 𝓛) (b₁ : 2 * P.1 ^ 2 ≤ β) {x y : ℝ} (b₂ : 2 * y ≤ P.1) (h7 l E) (c₁ : JetTheory.Unif E)
    (c₂ : JetTheory.pr (fun ω => E ω ≠ JetTheory.rs _ (iv (coord β l)) ω) ≤ (P.1 : ℝ)⁻¹) : om x y - 1 ≤ ip (FZ (A.res P) (coord β l)) (z1 (𝒮₁ P h7).1 x y 1 E) := by
  obtain ⟨l₁, l₂, l₃, Q1, l₄⟩ := F.l
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have x1 : 1 ≤ log t := by linarith
  have pw := fun {n n'} (h : n ≤ n') => pow_le_pow_right₀ t1 h
  simpa only [Nat.cast_one, one_mul] using hM _ 1 _ (𝒮₁ P h7).1 (t ^ 2) _ _ β l 1 E (by push_cast; nlinarith)
    ((log_le_log (Nat.cast_pos.2 P.2.pos) (Nat.cast_le.2 (H.l P d).2)).trans (by nlinarith [F.lL]))
    ((pow_mul _ _ _).ge.trans (F.tQ.trans (Nat.cast_le.2 (F.QL.trans (H.l P d).1)))) b₂ le_rfl b₁
    ((F.lβ.trans l₃).trans ((pw (by omega)).trans (pow_mul _ _ _).le)) c₁ c₂
end
end Gh

end JetModuleSystems.U
