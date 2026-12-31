import Gln.GaussianModel.AllRanks.GeneratingSeries.DistantCosetsShortAtoms

noncomputable section

namespace Grand.Series

open Limit Tube 𝔸 Matrix Converse
open Zero (HasSharp)

variable {n k M : ℕ} {ι : Type} {g : Matrix (Fin n) (Fin n) ℝ} {b : Box n} {s : Bool}

def latPoint (g : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℚ) : Fin n → 𝔸 := 𝔸.vec (WithLp.toLp 2 (g *ᵥ real (rat t))) (ratToFinite t)

def latSum (g : Matrix (Fin n) (Fin n) ℝ) (φ : Test (Fin n) ℝ) : ℝ := ∑' t, φ (latPoint g t)

theorem latPoint_eq (g : GL (Fin n) ℝ) (t) : (joinGL g 1).1 *ᵥ rat t = latPoint g.1 t := by rw [joinGL_mulVec, Units.val_one, one_mulVec]; rfl

theorem hasSum_latSum (d : g.det ≠ 0) (φ : Test (Fin n) ℝ) : HasSum (fun t => φ (latPoint g t)) (latSum g φ) :=
  ((Test.summable_rat ((joinGL (.mkOfDetNeZero g d) 1)⁻¹ • φ)).of_norm.congr fun t => by rw [Test.act_apply, inv_inv, latPoint_eq]; rfl).hasSum

theorem joinGL_apply (g : GL (Fin n) ℝ) (u i j) : (joinGL g u).1 i j = (g.1 i j, u.1 i j) := rfl

theorem poisson_re (φ : Test (Fin n) ℂ) : ∑' t, (Test.transform φ (rat t)).re = ∑' t, (φ (rat t)).re := by
  rw [← Complex.re_tsum (Test.summable_rat φ).of_norm, ← Complex.re_tsum (Test.summable_rat (Test.transform φ)).of_norm, Test.poisson φ]

theorem latSum_mirror (d : g.det ≠ 0) (θ : Test (Fin n) ℝ) : latSum g θ.mirror = |g.det|⁻¹ * latSum g⁻¹ᵀ θ := by
  obtain ⟨G, q⟩ : ∃ G : GL (Fin n) ℝ, G.1 = gᵀ := ⟨.mkOfDetNeZero gᵀ (by simpa), rfl⟩
  obtain ⟨G', rfl⟩ : ∃ G : GL (Fin n) ℝ, G.1 = g := ⟨.mkOfDetNeZero g d, rfl⟩
  have e : (joinGL G 1).1ᵀ = (joinGL G' 1).1 := Matrix.ext fun i j => by simp only [transpose_apply, joinGL_apply, q, Units.val_one, isSymm_one.apply i j]
  have a (t) : ((joinGL G 1 • Test.toComplex θ) (rat t)).re = θ (latPoint G'.1⁻¹ᵀ t) := by
    rw [Test.act_apply, joinGL_inv, inv_one, latPoint_eq, coe_units_inv, q, transpose_nonsing_inv, Test.toComplex_apply, Complex.ofReal_re]
  have b (t) : (Test.transform (joinGL G 1 • Test.toComplex θ) (rat t)).re = |G'.1.det| * θ.mirror (latPoint G'.1 t) := by
    rw [Test.transform_act, Complex.smul_re, e, latPoint_eq, absDet_joinGL _ (one_mem _), ← Test.mirror_apply, q, det_transpose, smul_eq_mul]
  have := poisson_re (joinGL G 1 • Test.toComplex θ)
  rw [tsum_congr a, tsum_congr b, tsum_mul_left] at this
  rw [eq_inv_mul_iff_mul_eq₀ (abs_ne_zero.2 d), latSum, latSum, this]

theorem latSum_mirror_mirror (d : g.det ≠ 0) (φ : Test (Fin n) ℝ) : latSum g φ.mirror.mirror = latSum g φ := by
  refine ((((hasSum_latSum d φ).add ((Equiv.neg _).hasSum_iff.2 (hasSum_latSum d φ))).div_const 2).congr_fun fun t => ?_).tsum_eq.trans (add_self_div_two _)
  have : latPoint g (-t) = -latPoint g t := by simp only [latPoint, map_neg, WithLp.ofLp_neg, mulVec_neg]; rfl
  simp [Test.mirror_mirror, this]

variable (n) in
theorem latSum_le : ∃ d : ℕ, ∃ S ≥ 0, ∀ {M : ℕ} {g} {R T : ℝ} {φ : Test (Fin n) ℝ} (K : ℕ), M ≠ 0 → φ.level ∣ M → 1 ≤ R → 0 ≤ T →
    (∀ t, ‖t‖ ≤ R * ‖WithLp.toLp 2 (g *ᵥ t)‖) → (∀ m ≠ 0, ‖WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr m)‖ ^ 2 < T → φ (latPoint g (frac M m)) = 0) →
    T ^ K * |latSum g φ - φ 0| ≤ S * (M * R) ^ d * φ.seminorm (d + 2 * K) := by
  obtain ⟨d, S, s⟩ := exists_summable (Fin n)
  refine ⟨d, S, s.nonneg fun _ => by positivity, fun {M g R T φ} K ne l o p low z => ?_⟩
  have det : g.det ≠ 0 := fun h => let ⟨v, a, e⟩ := exists_mulVec_eq_zero_iff.2 h; a (by simpa [e] using low v)
  have := φ.seminorm_nonneg (d + 2 * K)
  have t := ((((frac_injective ne).hasSum_iff fun _ c => not_not.1 (mt (Test.hasLevel_iff.2 ⟨ne, l⟩).support (mt ratToFinite_mem_iff_frac.1 c))).2
    (hasSum_latSum det φ)).sub (hasSum_ite_eq 0 (φ 0))).mul_left (T ^ K)
  refine le_of_eq_of_le (by simp [abs_of_nonneg p]) ((t.norm_le_of_bounded (s.mul_right ((M * R) ^ d * φ.seminorm (d + 2 * K))) fun m => ?_).trans (mul_assoc ..).ge)
  rw [Function.comp]
  split_ifs with e
  · rw [e, show latPoint g (frac M 0) = 0 by rw [show frac M (0 : Fin n → ℤ) = 0 by ext; simp [frac]]; simp [latPoint], sub_self, mul_zero, norm_zero]
    positivity
  rcases lt_or_ge (‖WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr m)‖ ^ 2) T with c | c
  · rw [z m e c, sub_self, mul_zero, norm_zero]; positivity
  have u := φ.le_seminorm (d + 2 * K) (latPoint g (frac M m))
  have v := low ((M : ℝ)⁻¹ • zr m)
  rw [norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at v
  rw [show real (latPoint g (frac M m)) = WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr m) by rw [latPoint, real_vec, real_frac]] at u
  generalize WithLp.toLp 2 (g *ᵥ (M : ℝ)⁻¹ • zr m) = x at *
  have a : 1 + ‖zr m‖ ≤ M * R * (1 + ‖x‖) := by linarith [one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega : 1 ≤ M)) o]
  rw [le_inv_mul_iff₀ (by positivity), sub_zero, norm_mul, Real.norm_of_nonneg (pow_nonneg p K)]
  grw [← u, a, show T ≤ (1 + ‖x‖) ^ 2 from c.trans (by gcongr; simp), mul_pow, pow_add, pow_mul]
  exact le_of_eq (by ring)

def matOf (s : Bool) (g : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := bif s then g⁻¹ᵀ else g
def fnOf (s : Bool) (θ : Test (Fin n) ℝ) : Test (Fin n) ℝ := bif s then θ.mirror else θ
def volOf (s : Bool) (g : Matrix (Fin n) (Fin n) ℝ) : ℝ := bif s then |g.det|⁻¹ else 1

theorem level_fnOf {θ : Test (Fin n) ℝ} (l : θ.level ∣ M) : ∀ s, (fnOf s θ).level ∣ M
  | false => l
  | true => (Test.level_map_dvd _ _).trans ((Test.level_transform_dvd _).trans ((Test.level_map_dvd _ _).trans l))

def Near {N : Window} (U : Chart n N) (T : ℝ) (θ : Test (Fin n) ℝ) : Bool → Prop
  | false => U.Misses T θ
  | true => U.DualMisses T θ

theorem Far.near {N : Window} {U : Chart n N} {T φ} (h : Far U T φ s) : Near U T (fnOf s φ) s ∧ (fnOf s φ).slice 0 = 0 := by cases s <;> exact h

theorem Near.mono {N : Window} {U : Chart n N} {T T' θ} (h : Near U T θ s) (l : T' ≤ T) : Near U T' θ s := by cases s <;> exact fun t z q => h t z (q.trans_le l)

theorem det_ne_zero (m : .mk g 0 0 ∈ b) : g.det ≠ 0 := by simpa using (Zero.sharp_bounds (Box.heightLE m).toShapeLE (by simp) (by simp)).1

theorem formOf_le_matOf (m : .mk g 0 0 ∈ b) (s t) : quad (formOf s b) t ≤ 2 * ‖WithLp.toLp 2 (matOf s g *ᵥ t)‖ ^ 2 := by
  have e : (Coord.mk g 0 0).Q = gᵀ * g := by simp [Coord.Q, form]
  have q (g : Matrix (Fin n) (Fin n) ℝ) : quad (gᵀ * g) t = ‖WithLp.toLp 2 (g *ᵥ t)‖ ^ 2 := by
    rw [quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (101 / 100 : ℝ) ≤ 2) (sq_nonneg _))
  rw [← q]
  cases s
  · exact e ▸ Box.quad_le b.center_mem m t
  · simpa [e, Matrix.mul_inv_rev, matOf, formOf, ← transpose_nonsing_inv] using
      quad_inv_le b.center_le.posDef (Box.heightLE m).posDef (by norm_num) (Box.quad_le m b.center_mem) t

def plain (b : Box n) [NeZero M] (h : 3 ≤ (Window.sym M).size) : Chart n (.sym M) := ⟨b, .clean 1, h⟩

theorem isLift_plain (b : Box n) [NeZero M] (h : 3 ≤ (Window.sym M).size) : IsLift (plain b h) 1 := by rw [IsLift, map_one]; rfl

theorem Near.plain [NeZero M] {h : 3 ≤ (Window.sym M).size} {T θ} (a : Near (plain b h) T θ s) (l : θ.level ∣ M) {m} (z : m ≠ 0)
    (lt : quad (formOf s b) ((M : ℝ)⁻¹ • zr m) < T) (u) : θ (𝔸.vec u (ratToFinite (frac M m))) = 0 := by
  have := (Window.sym M).inCell_residue (n := n) fun i => m i
  simp only [map_intCast] at this
  rw [show ratToFinite (frac M m) = (M : ℚ)⁻¹ • fun i => (m i : Zhat).1 by ext; simp [frac, Algebra.smul_def], (fits_sym l).eq this]
  cases s
  · simpa [Series.plain] using a m z lt u
  · exact a m z lt u _ (vecMul_one _)

variable {R T : ι → ℝ} {M : ι → ℕ} [∀ i, NeZero (M i)] {b : ι → Box n} {g : ι → Matrix (Fin n) (Fin n) ℝ} {θ : ι → Test (Fin n) ℝ}
  (hM : Bounded R fun i => (M i : ℝ)) (hb : Bounded R fun i => (b i).height) (mem : ∀ i, .mk (g i) 0 0 ∈ b i) (lev : ∀ i, (θ i).level ∣ M i)
include hM hb mem lev

theorem latSum_sub_le (s) : ∃ (d : ℕ) (A : ι → ℝ), Bounded R A ∧ ∀ i K {T}, 0 ≤ T →
    (∀ m ≠ 0, quad (formOf s (b i)) ((M i : ℝ)⁻¹ • zr m) < 2 * T → ∀ u, θ i (𝔸.vec u (ratToFinite (frac (M i) m))) = 0) →
    T ^ K * |latSum (matOf s (g i)) (θ i) - θ i 0| ≤ A i * (θ i).seminorm (d + 2 * K) := by
  obtain ⟨d, S, -, le⟩ := latSum_le n
  refine ⟨d, fun i => S * (M i * (2 * (b i).height)) ^ d, by bounded, fun i K T p z => le K (NeZero.ne _) (lev i) (by linarith [(b i).one_le]) p (fun t => ?_)
    fun m ne lt => z m ne ((formOf_le_matOf (mem i) s _).trans_lt (by linarith)) _⟩
  have o := (b i).one_le
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => abs_le_of_sq_le_sq ?_ (by positivity)
  grw [sq, show t j * t j ≤ t ⬝ᵥ t from Finset.single_le_sum (fun j _ => mul_self_nonneg (t j)) (Finset.mem_univ j), (formOf_le s (b i) t).1, formOf_le_matOf (mem i),
    mul_pow, ← mul_assoc]
  gcongr ?_ * _; nlinarith

theorem bounded_latSum (u : ∀ l, Bounded R fun i => (θ i).seminorm l) : Bounded R fun i => latSum (g i) (θ i) := by
  obtain ⟨d, A, a, le⟩ := latSum_sub_le hM hb mem lev false
  refine ((a.mul (u d)).add (u 0)).of_le fun i => (norm_le_norm_sub_add _ (θ i 0)).trans (add_le_add ?_ (by simpa using (θ i).le_seminorm 0 0))
  simpa using! le i 0 le_rfl fun m _ lt => absurd (quad_nonneg (formOf_nonneg _ _) _) (by simpa using lt)

def Evenly (R : ι → ℝ) (θ : ι → Test (Fin n) ℝ) : Prop := ∃ b : ι → ℝ, Bounded R b ∧ ∀ l, ∃ A, ∀ i, (θ i).seminorm l ≤ A * b i

theorem near_latSum (u : Evenly R θ) (hT : Bounded T R) (two : ∀ i, 2 ≤ T i) {h : ∀ i, 3 ≤ (Window.sym (M i)).size}
    (near : ∀ i, Near (plain (b i) (h i)) (8 * T i) (θ i) s) : Negligible R fun i => latSum (g i) (fnOf s (θ i)) - volOf s (g i) * θ i 0 := by
  obtain ⟨d, A, a, le⟩ := latSum_sub_le hM hb mem lev s
  obtain ⟨B, c, u⟩ := u
  obtain ⟨C, c⟩ := (a.mul c).trans hT
  have : Rapid T T fun i => latSum (matOf s (g i)) (θ i) - θ i 0 := ⟨C, fun K => (u (d + 2 * K)).elim fun D u => ⟨‖D‖, fun i => by
    grw [← c i, big_eq (two i), ← norm_mul, mul_left_comm, norm_mul, ← Real.le_norm_self (D * _), ← u i, ← Real.le_norm_self (A i)]
    · exact le i K (by linarith [two i]) fun _ => ((near i).mono (by linarith [two i])).plain (lev i)
    · exact Test.seminorm_nonneg _ _⟩⟩
  replace := (this.negligible .self).trans hT
  cases s
  · simpa [volOf] using! this
  refine (Bounded.mul_negligible (f := fun i => |(g i).det|⁻¹) (Bounded.of_nonneg (b := fun i => (2 * (b i).height) ^ n) (by bounded) (fun _ => by positivity)
    fun i => ?_) this).congr fun i => by rw [fnOf, cond_true, latSum_mirror (det_ne_zero (mem i)), mul_sub]; rfl
  simpa [Coord.density_sharp (Coord.q_mk ..) (Coord.q'_mk ..)] using (Box.heightLE (mem i)).density_le

omit hM hb mem lev in
theorem Θ_eq_latSum [HasField n] {b : Box n} {g} (m : .mk g 0 0 ∈ b) (φ : Fin k → Test (Fin n) ℝ) : Θ b (prodTest φ) (of.symm g) = ∏ i, (latSum g (φ i) : ℂ) := by
  refine ((Jet.eval (of.symm g)).hasSum (hasSum_Θ b (prodTest φ))).unique ((((Equiv.curry _ _ _).trans (Equiv.piComm _)).hasSum_iff.2
    (hasSum_tuples fun i => Complex.hasSum_ofReal.2 (hasSum_latSum (det_ne_zero m) (φ i)))).congr_fun fun t => ?_)
  rw [Jet.eval_apply, spreadTest_rat, Zero.nearMap_apply, Zero.near_apply _ (by simpa using HasSharp.isNear ⟨_, m, by simp⟩ m), Test.slice_apply, prodTest_apply]
  simp only [vec_apply, Zero.act_apply]; rfl

end Grand.Series
