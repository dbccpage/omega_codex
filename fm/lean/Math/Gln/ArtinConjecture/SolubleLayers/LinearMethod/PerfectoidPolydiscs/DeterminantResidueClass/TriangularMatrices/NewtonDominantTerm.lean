import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Evaluation
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
open C.Rec Loc
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_max {ι : Type} {t : ι → ℝ} (h : Tendsto t cofinite (𝓝 0)) (pos : ∀ i, 0 < t i) {S : Set ι} {a} (ha : a ∈ S) :
    ∃ i ∈ S, ∀ j ∈ S, t j ≤ t i := by
  obtain ⟨i, hi, m⟩ := exists_max_image _ t ((eventually_cofinite.1 (h.eventually (gt_mem_nhds (pos a)))).inter_of_right S) ⟨a, ha, lt_irrefl _⟩
  exact ⟨i, hi.1, fun j hj => if k : t j < t a then k.le.trans (not_lt.1 hi.2) else m j ⟨hj, k⟩⟩

theorem exists_dominant (𝔈 : Curve p) (s : Bool) {ρ₀ : ℝ} (h0 : 0 ≤ ρ₀) (h1 : ρ₀ < 1) : ∃ ρ ∈ Ioo ρ₀ 1, ∃ (a : PInvertedNaturals p) (c : ℂ_[p]), a ≠ 0 ∧ c ≠ 0 ∧
    ∃ B < ‖c‖ * ρ ^ ((a : ℚ) : ℝ), ∀ x, 𝔈.D.rad x ≤ ρ → ‖𝔈.coord s s x - c * 𝔈.D.T x () a‖ ≤ B := by
  let a (i : ℤ) := C.Rec.ppow p (rot s + 2 * i)
  let c (i : ℤ) := 𝔈.per s s * (p : ℂ_[p]) ^ (-i)
  have p1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have a0 i : (0 : ℝ) < ((a i : ℚ) : ℝ) := Rat.cast_pos.2 (zpow_pos (one_pos.trans p1) _)
  have ai i j (e : ((a i : ℚ) : ℝ) = ((a j : ℚ) : ℝ)) : i = j := by
    have := (zpow_right_strictMono₀ p1).injective (Rat.cast_injective e); omega
  have c0 i : c i ≠ 0 := mul_ne_zero (𝔈.per_ne_zero s s) (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))
  have sum x : HasSum (fun i => c i * 𝔈.D.T x () (a i)) (𝔈.coord s s x) := by
    simp only [c, mul_assoc]; exact (𝔈.hasSum_q s x).mul_left _
  clear_value a c
  have nm x i : ‖c i * 𝔈.D.T x () (a i)‖ = ‖c i‖ * 𝔈.D.rad x ^ ((a i : ℚ) : ℝ) := by
    rw [norm_mul, LocalModelAction.rad_eq, norm_addChar]
  obtain ⟨ρ, bad, hρ⟩ := ((countable_range fun i : ℤ × ℤ =>
    Real.exp ((Real.log ‖c i.2‖ - Real.log ‖c i.1‖) / (((a i.1 : ℚ) : ℝ) - ((a i.2 : ℚ) : ℝ)))).dense_compl ℝ).exists_between h1
  have ρ0 := h0.trans_lt hρ.1
  let t i := ‖c i‖ * ρ ^ ((a i : ℚ) : ℝ)
  have pos i : 0 < t i := by have := c0 i; positivity
  have lg i : Real.log (t i) = Real.log ‖c i‖ + ((a i : ℚ) : ℝ) * Real.log ρ := by
    rw [Real.log_mul (norm_ne_zero_iff.2 (c0 i)) (by positivity), Real.log_rpow ρ0]
  obtain ⟨y, hy⟩ : ∃ y, ρ < 𝔈.D.rad y := by 
    obtain ⟨z, z0, z1⟩ := C.Rec.Ser.exists_norm_btwn (p := p) ρ0 hρ.2
    obtain ⟨e, rfl⟩ := C.Rec.Ser.exists_addChar one_ne_zero z
    obtain ⟨y, hy⟩ := 𝔈.D.surj (fun _ => e) fun _ => z1
    exact ⟨y, by rwa [LocalModelAction.rad_eq, hy]⟩
  have lim : Tendsto t cofinite (𝓝 0) := squeeze_zero (fun i => (pos i).le)
    (fun i => by rw [nm]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ρ0.le hy.le (a0 i).le) (norm_nonneg _))
    (tendsto_zero_iff_norm_tendsto_zero.1 (sum y).summable.tendsto_cofinite_zero)
  obtain ⟨i, -, hi⟩ := exists_max lim pos (mem_univ 0)
  obtain ⟨j, ji, hj⟩ := exists_max lim pos (S := {i}ᶜ) (a := i + 1) (by simp)
  refine ⟨ρ, hρ, a i, c i, fun e => by simpa [e] using a0 i, c0 i, t j, (hi j trivial).lt_of_ne fun e => bad ⟨(j, i), ?_⟩, fun x hx => ?_⟩
  · refine (congrArg _ ((div_eq_iff (sub_ne_zero.2 (mt (ai j i) ji))).2 ?_)).trans (Real.exp_log ρ0)
    have := lg j; rw [e, lg] at this; dsimp only; linarith
  · rw [← (hasSum_ite_sub_hasSum (sum x) i).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
    split_ifs with e
    · simpa using (pos j).le
    · rw [nm]; exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx (a0 k).le) (norm_nonneg _)) (hj k e)

theorem near_pow {R : Type} [CommRing R] [Algebra ℂ_[p] R] (x : Pt p R) {a b : R} (h : x (a - b) < x b) :
    x a = x b ∧ ∀ n : ℕ, x (a ^ n - b ^ n) < x (a ^ n) := by
  have e : x a = x b := congrArg NNReal.toReal (x.valuation.map_eq_of_sub_lt h)
  have pos := (x.nonneg _).trans_lt h
  refine ⟨e, fun n => ?_⟩
  rw [map_pow, e]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) by ring]
    refine (x.add_le _ _).trans_lt (max_lt ?_ ?_) <;> simp only [map_mul, map_pow, e, pow_succ] <;> gcongr

def q1 (𝔈 : Curve p) (s : Bool) : Hol 𝔈.D := Hol.mk _ (𝔈.coord s s)
@[simp] theorem ev_q1 (𝔈 : Curve p) (s x) : Hol.ev _ x (q1 𝔈 s) = 𝔈.coord s s x := Hol.ev_mk (ClassicalVectors.coord_hol 𝔈 s s) _

theorem exists_circle (𝔈 : Curve p) (s : Bool) {ρ₀ : ℝ} (h0 : 0 ≤ ρ₀) (h1 : ρ₀ < 1) : ∃ ρ ∈ Ioo ρ₀ 1, ∃ (m n : ℕ) (c : ℂ_[p]), m ≠ 0 ∧ n ≠ 0 ∧
    ∃ M > 0, ∀ x ∈ spec 𝔈.D, x (Hol.coord _ () 1) = ρ → x (q1 𝔈 s) = M ∧ x (q1 𝔈 s ^ m - c • Hol.coord _ () 1 ^ n) < x (q1 𝔈 s ^ m) := by
  obtain ⟨ρ, hρ, a, c, a0, c0, B, hB, h⟩ := exists_dominant 𝔈 s h0 h1
  have ρ0 := h0.trans_lt hρ.1
  obtain ⟨m, n, m0, e⟩ : ∃ m n : ℕ, m ≠ 0 ∧ (a : ℚ) * m = n := by
    obtain ⟨k, n, e⟩ := a.2
    exact ⟨p ^ k, n, pow_ne_zero _ hp.out.ne_zero, by simpa using e⟩
  have pw : Hol.coord 𝔈.D () a ^ m = Hol.coord _ () 1 ^ n := by
    ext x
    simp only [map_pow, PerfectoidCovers.ev_coord, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul', one_mul]
    exact congrArg _ (Subtype.ext e)
  refine ⟨ρ, hρ, m, n, c ^ m, m0, by rintro rfl; simp [a0, m0] at e, ‖c‖ * ρ ^ ((a : ℚ) : ℝ), by positivity, fun x hx r => ?_⟩
  have v : x (Hol.coord _ () a) = ρ ^ ((a : ℚ) : ℝ) := by
    rw [← pow_left_inj₀ (x.nonneg _) (by positivity) m0, ← map_pow, pw, map_pow, r, ← Real.rpow_mul_natCast ρ0.le, ← Real.rpow_natCast]
    congr 1; simpa using congrArg (Rat.cast (K := ℝ)) e.symm
  rw [← v, ← x.smul] at hB ⊢
  have := (mem_ball_iff 𝔈.D ⟨ρ0, hρ.2⟩).2 ⟨hx, fun _ => r.le⟩ (q1 𝔈 s - c • Hol.coord _ () a) B (by simpa using h)
  obtain ⟨u, w⟩ := near_pow x (this.trans_lt hB)
  exact ⟨u, by rw [← pw, ← smul_pow]; exact w m⟩
end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
