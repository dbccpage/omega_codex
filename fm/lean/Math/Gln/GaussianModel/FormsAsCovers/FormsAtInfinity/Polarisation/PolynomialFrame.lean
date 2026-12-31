import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Defs

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff

variable {n : ℕ} {R : ℝ} {x y : Point n} {h γ : Matrix (Fin n) (Fin n) ℂ}

theorem pol (f : ℝ → ℝ) (h : Bounded (fun R : ℝ => R) f := by bounded) : ∃ C : ℕ, ∀ R ≥ 2, f R ≤ R ^ C :=
  h.exists_le.imp fun _ h R b => (h R).trans_eq (by rw [big_eq b])

theorem move_move (h' γ') : move h' γ' (move h γ x) = move (h' * h) (γ * γ') x := by simp [move, Matrix.mul_assoc]

@[simp] theorem move_one : move 1 1 x = x := by simp [move]

theorem move_rescale (c d) : move h γ (rescale c d x) = rescale c d (move h γ x) := by simp [move, rescale, mulVec_smul, smul_vecMul]

theorem rescale_rescale' (a b c d : ℂ) : rescale a b (rescale c d x) = rescale (a * c) (b * d) x := by simp [rescale, mul_smul]

def moveContinuousLinearMap₂ (h γ : Matrix (Fin n) (Fin n) ℂ) : Point n →L[ℂ] Point n := LinearMap.toContinuousLinearMap
  { toFun := move h γ
    map_add' x y := Prod.ext (show h * (of x.1 + of y.1) * γ = h * of x.1 * γ + h * of y.1 * γ by rw [mul_add, add_mul])
      (by simp [move, mulVec_add, add_vecMul])
    map_smul' c x := Prod.ext (show h * (c • of x.1) * γ = c • (h * of x.1 * γ) by rw [Matrix.mul_smul, Matrix.smul_mul])
      (by simp [move, mulVec_smul, smul_vecMul]) }

theorem Frame.mul_inv (F : Frame n) : complex F.γ * ((F.d : ℂ)⁻¹ • complex F.γ') = 1 := by
  rw [Matrix.mul_smul, ← map_mul, F.right, map_natCast, inv_smul_eq_iff₀ (by simpa using F.ne), Nat.cast_smul_eq_nsmul, nsmul_one]

@[simp] theorem Frame.back_map (F : Frame n) (x) : F.back (F.map x) = x := by rw [back, map, move_move, F.left, F.mul_inv, move_one]

@[simp] theorem Frame.map_back (F : Frame n) (x) : F.map (F.back x) = x := by
  rw [back, map, move_move, mul_eq_one_comm.1 F.left, mul_eq_one_comm.1 F.mul_inv, move_one]

theorem Frame.EntriesBoundedBy₄.mono {F : Frame n} {R'} (h : F.EntriesBoundedBy₄ R) (l : R ≤ R') : F.EntriesBoundedBy₄ R' :=
  ⟨fun _ _ => (h.1 ..).trans l, fun _ _ => (h.2 ..).trans l, fun _ _ => (h.3 ..).trans l, fun _ _ => (h.4 ..).trans l, h.5.trans l⟩

theorem Frame.EntriesBoundedBy₄.inv {F : Frame n} (h : F.EntriesBoundedBy₄ R) (i j) : ‖((F.d : ℂ)⁻¹ • complex F.γ') i j‖ ≤ R := by
  rw [Matrix.smul_apply, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using Nat.cast_inv_le_one F.d)).trans (h.γ' i j)

theorem uAt_rescale (c d) : outerProductEntry (rescale c d x) = (c * d) • outerProductEntry x := by ext; simp [outerProductEntry, rescale]; ring

theorem phase_invariant_invar : IsUnitScalingInvariant (invar (n := n)) := fun c d e x => Prod.ext rfl <| funext₂ fun a b => by
  have : c * d * conj (c * d) = 1 := by rw [Complex.mul_conj', e]; simp
  simp only [invar, uAt_rescale, Pi.smul_apply, smul_eq_mul, map_mul _ (c * d)]
  linear_combination outerProductEntry x a * conj (outerProductEntry x b) * this

@[fun_prop] theorem contDiff_invar {k} : ContDiff ℝ k (invar (n := n)) :=
  .prodMk (by fun_prop) <| contDiff_pi.2 fun _ => contDiff_pi.2 fun _ => .mul (by unfold outerProductEntry; fun_prop)
    (Complex.conjCLE.contDiff.comp (f := fun x : Point n => outerProductEntry x _) (by unfold outerProductEntry; fun_prop))

theorem uAt_move (a) : outerProductEntry (move h γ x) a = ∑ b, h a.1 b.1 * γ b.2 a.2 * outerProductEntry x b := by
  simp only [outerProductEntry, move, mulVec, vecMul, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]; congr! 2; ring

theorem norm_comb_le (a : ∀ i j, ‖h i j‖ ≤ R) (b : ∀ i j, ‖γ i j‖ ≤ R) (c : Fin n × Fin n) {v : Fin n × Fin n → ℂ} {B} (l : ∀ b, ‖v b‖ ≤ B) :
    ‖∑ b, h c.1 b.1 * γ b.2 c.2 * v b‖ ≤ (n * R) ^ 2 * B :=
  (norm_sum_le_of_le _ fun _ _ => norm_mul_le_of_le (norm_mul_le_of_le (a ..) (b ..)) (l _)).trans (le_of_eq (by simp; ring))

theorem exists_linear (a : ∀ i j, ‖h i j‖ ≤ R) (b : ∀ i j, ‖γ i j‖ ≤ R) :
    ∃ A : Invariants n →L[ℝ] Invariants n, ‖A‖ ≤ (n * R) ^ 2 + (n * R) ^ 4 ∧ ∀ x, A (invar x) = invar (move h γ x) := by
  let T (v : Fin n × Fin n → ℂ) (c : Fin n × Fin n) := ∑ b, h c.1 b.1 * γ b.2 c.2 * v b
  let A : Invariants n →ₗ[ℝ] Invariants n :=
    { toFun v := (T v.1, fun c d => T (fun b => conj (T (fun e => conj (v.2 b e)) d)) c)
      map_add' _ _ := by ext <;> simp [T, mul_add, Finset.sum_add_distrib]
      map_smul' r _ := by ext <;> simp [T, mul_left_comm _ (r : ℂ), ← Finset.mul_sum] }
  refine ⟨A.toContinuousLinearMap, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_, fun x => Prod.ext (funext fun c => ?_) (funext₂ fun c d => ?_)⟩
  · rw [add_mul]
    exact max_le (le_add_of_le_of_nonneg ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun c =>
      norm_comb_le a b c fun _ => (norm_le_pi_norm ..).trans (norm_fst_le v)) (by positivity)) <| le_add_of_nonneg_of_le (by positivity) <|
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d =>
      (norm_comb_le a b c fun i => (Complex.norm_conj _).trans_le <| norm_comb_le a b d fun j => (Complex.norm_conj _).trans_le <|
        (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (norm_snd_le v))).trans_eq (by ring)
  · show T _ c = (h * of x.1 * γ) c.1 c.2
    simp only [T, mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, invar, of_apply, mul_right_comm]
  show T (fun b => conj (T (fun e => conj (outerProductEntry x b * conj (outerProductEntry x e))) d)) c = outerProductEntry _ c * conj (outerProductEntry _ d)
  simp only [T, uAt_move, map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]; congr! 2; ring

def sect (a : Fin n × Fin n) (v : Invariants n) : Point n :=
  (fun i j => v.1 (i, j), fun i => ((v.2 a a).re)⁻¹ • v.2 (i, a.2) a, fun j => (√(v.2 a a).re)⁻¹ • v.2 (a.1, j) a)

theorem invar_self (x : Point n) (a) : ((invar x).2 a a).re = ‖outerProductEntry x a‖ ^ 2 := by
  rw [show (invar x).2 a a = _ from Complex.mul_conj' _]; norm_cast

theorem sect_invar {a} (ne : outerProductEntry x a ≠ 0) : sect a (invar x) = rescale (x.2.1 a.1)⁻¹ (x.2.1 a.1 * (conj (outerProductEntry x a) / ‖outerProductEntry x a‖)) x := by
  have p := left_ne_zero_of_mul ne; have q := right_ne_zero_of_mul ne
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_)) <;>
    simp only [sect, invar_self, Real.sqrt_sq (norm_nonneg _), Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.mul_conj']
  · have := (map_ne_zero conj).2 ne
    simp only [invar, rescale, Pi.smul_apply, smul_eq_mul]; generalize conj (outerProductEntry x a) = c at this; simp only [outerProductEntry]; field_simp
  · simp only [invar, rescale, Pi.smul_apply, smul_eq_mul]; rw [show outerProductEntry x (a.1, j) = x.2.1 a.1 * x.2.2 j from rfl]; ring

theorem exists_sect {a} (ne : outerProductEntry x a ≠ 0) : ∃ c d : ℂ, ‖c * d‖ = 1 ∧ sect a (invar x) = rescale c d x :=
  ⟨_, _, by rw [inv_mul_cancel_left₀ (left_ne_zero_of_mul ne)]; simp [ne], sect_invar ne⟩

theorem contDiffAt_sect {a k} {v : Invariants n} (p : 0 < (v.2 a a).re) : ContDiffAt ℝ k (sect a) v := by
  have r : ContDiffAt ℝ k (fun v : Invariants n => (v.2 a a).re) v := (Complex.reCLM.contDiff.comp (f := fun v : Invariants n => v.2 a a) (by fun_prop)).contDiffAt
  exact .prodMk (by fun_prop) <| .prodMk (contDiffAt_pi.2 fun _ => (r.inv p.ne').smul (by fun_prop))
    (contDiffAt_pi.2 fun _ => ((r.sqrt p.ne').inv (Real.sqrt_pos.2 p).ne').smul (by fun_prop))

theorem invar_pos {a} : 0 < ((invar x).2 a a).re ↔ outerProductEntry x a ≠ 0 := by simp [invar_self, sq_pos_iff]

theorem eventually_pos {a} (ne : outerProductEntry x a ≠ 0) : ∀ᶠ v : Invariants n in 𝓝 (invar x), 0 < (v.2 a a).re :=
  (Continuous.tendsto (f := fun v : Invariants n => (v.2 a a).re) (by fun_prop) _).eventually_const_lt (invar_pos.2 ne)

theorem exists_uAt (p : x.2.1 ≠ 0) (q : x.2.2 ≠ 0) : ∃ a, outerProductEntry x a ≠ 0 :=
  let ⟨i, a⟩ := Function.ne_iff.1 p; let ⟨j, b⟩ := Function.ne_iff.1 q; ⟨(i, j), mul_ne_zero a b⟩

theorem eventually_saturate {a N} (ne : outerProductEntry x a ≠ 0) (o : N ∈ 𝓝 x) : ∀ᶠ v in 𝓝 (invar x), ∀ y, invar y = v → y ∈ saturate N := by
  obtain ⟨c, d, one, e⟩ := exists_sect ne
  obtain ⟨c0, d0⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 (one ▸ one_ne_zero : ‖c * d‖ ≠ 0))
  have := (Continuous.tendsto' (f := rescale c⁻¹ d⁻¹) (by unfold rescale; fun_prop) (sect a (invar x)) x (by simp [e, rescale, c0, d0])).comp
    (contDiffAt_sect (k := 0) (invar_pos.2 ne)).continuousAt
  filter_upwards [this o, eventually_pos ne] with v m p y eq
  subst eq
  obtain ⟨c', d', one', e'⟩ := exists_sect (invar_pos.1 p)
  exact ⟨c⁻¹ * c', d⁻¹ * d', by rw [mul_mul_mul_comm, ← mul_inv, norm_mul, norm_inv, one, one']; simp, by rwa [← rescale_rescale', ← e']⟩

structure Within (R : ℝ) (x : Point n) : Prop where
  le : ‖x‖ ≤ R
  inv (v) : ‖v‖ ≤ R * ‖of x.1 *ᵥ v‖
  dir : 1 ≤ R * ‖x.2.1‖

theorem Within.mono {R'} (h : Within R x) (l : R ≤ R') : Within R' x := ⟨h.1.trans l, fun v => (h.2 v).trans (by gcongr), h.3.trans (by gcongr)⟩

theorem Within.det (h : Within R x) : detAt x ≠ 0 := fun z =>
  let ⟨v, a, b⟩ := exists_mulVec_eq_zero_iff.2 z; a (by simpa [b] using h.inv v)

theorem Within.ne (h : Within R x) : x.2.1 ≠ 0 := fun z => absurd h.dir (by simp [z])

theorem eventually_within (d : detAt x ≠ 0) (p : x.2.1 ≠ 0) : ∀ᶠ R in atTop, Within R x := by
  let A := (of x.1)⁻¹.mulVecLin.toContinuousLinearMap
  filter_upwards [eventually_ge_atTop ‖x‖, eventually_ge_atTop ‖A‖, eventually_ge_atTop (1 / ‖x.2.1‖)] with R a b c
  exact ⟨a, fun v => le_of_eq_of_le (by simp [A, nonsing_inv_mul (of x.1) (Ne.isUnit d)]) (A.le_of_opNorm_le b _), (div_le_iff₀ (norm_pos_iff.2 p)).1 c⟩

theorem exists_norm_eq {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) : ∃ i, ‖v i‖ = ‖v‖ :=
  (Finite.exists_max (‖v ·‖)).imp fun i h => le_antisymm (norm_le_pi_norm v i) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h)

theorem exists_round (z : ℂ) : ∃ a : GaussianInt, ‖a - z‖ ≤ 1 := ⟨⟨round z.re, round z.im⟩, (Complex.norm_le_abs_re_add_abs_im _).trans (by
  simp [GaussianInt.toComplex_def', abs_sub_comm _ z.re, abs_sub_comm _ z.im]; linarith [abs_sub_round z.re, abs_sub_round z.im])⟩

theorem exists_along {v : Vec n} {i} (ne : v i ≠ 0) (N : ℕ) : ∃ e : Atom n, e i = N ∧ ‖atomVec e - (N / v i) • v‖ ≤ 1 := by
  classical
  choose a h using exists_round
  refine ⟨fun j => if j = i then N else a (N / v i * v j), by simp, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_⟩
  by_cases e : j = i <;> simp [atomVec, e, ne, h]

theorem norm_point (x : Point n) : ‖x.1‖ ≤ ‖x‖ ∧ ‖x.2.1‖ ≤ ‖x‖ ∧ ‖x.2.2‖ ≤ ‖x‖ := by simp [Prod.norm_def]

theorem norm_mul_entry {A B : ℝ} (a : ∀ i j, ‖h i j‖ ≤ A) (b : ∀ i j, ‖γ i j‖ ≤ B) (i j) : ‖(h * γ) i j‖ ≤ n * (A * B) :=
  (norm_sum_le_of_le _ fun _ _ => norm_mul_le_of_le (a ..) (b ..)).trans (by simp)

variable (n) in
theorem exists_frame [NeZero n] {δ : ℝ} (δ0 : 0 < δ) : ∃ y₀ > 0, ∃ C : ℕ, ∀ R ≥ 2, ∀ x : Point n, Within R x → ‖yAt x‖ ≤ y₀ →
    ∃ F : Frame n, F.EntriesBoundedBy₄ (R ^ C) ∧ Close δ (F.map x) := by
  have s0 := Real.sqrt_pos.2 δ0
  let B (R : ℝ) := 4 * (n + 1) / √δ * R ^ 3 + 1
  obtain ⟨C, hC⟩ := pol fun R => n * (R * (2 * (4 * (n + 1) / √δ * R ^ 3 + 1) + 2))
  refine ⟨√δ / 4, by positivity, C, fun R R2 x w small => ?_⟩
  obtain ⟨xg, xp, xα⟩ := (norm_point x).imp (·.trans w.le) (And.imp (·.trans w.le) (·.trans w.le))
  have u : IsUnit (of x.1).det := Ne.isUnit w.det
  have inv (v) : ‖(of x.1)⁻¹ *ᵥ v‖ ≤ R * ‖v‖ := by simpa [mul_nonsing_inv _ u] using w.inv ((of x.1)⁻¹ *ᵥ v)
  obtain ⟨π, hπ⟩ : ∃ π, π = (of x.1)⁻¹ *ᵥ x.2.1 := ⟨_, rfl⟩
  have πR : ‖π‖ ≤ R * R := by grw [hπ, inv, xp]
  have hy : x.2.2 ⬝ᵥ π = yAt x := by simp [hπ, yAt, Matrix.inv_def, smul_mulVec, detAt, div_eq_inv_mul]
  obtain ⟨i, top⟩ := exists_norm_eq π
  have π0 : 0 < ‖π‖ := norm_pos_iff.2 fun z => w.ne (by simpa [z, mul_nonsing_inv _ u] using (congrArg (of x.1 *ᵥ ·) hπ).symm)
  have ne : π i ≠ 0 := norm_pos_iff.1 (top ▸ π0)
  obtain ⟨N, N₁, N₂⟩ : ∃ N : ℕ, 4 * (n + 1) / √δ * R ^ 3 ≤ N ∧ N ≤ B R := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨e, ei, near⟩ := exists_along ne N
  obtain ⟨r, r1, he⟩ : ∃ r : Vec n, ‖r‖ ≤ 1 ∧ atomVec e = (N / π i) • π + r := ⟨_, near, by simp⟩
  have eN : ‖atomVec e‖ ≤ N + 1 := by grw [he, norm_add_le, r1, norm_smul]; simp [top, π0.ne']
  let E : Matrix (Fin n) (Fin n) GaussianInt := vecMulVec e (Pi.single i 1)
  have EE : E * E = N * E := by rw [← nsmul_eq_mul]; ext1 a b; simp [E, vecMulVec_mul_vecMulVec, vecMulVec_apply, ei, -nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
  have right : (1 + E) * ((N + 1 : ℕ) - E) = (N + 1 : ℕ) := by
    simp only [Nat.cast_succ, add_mul, mul_sub, mul_add, EE, one_mul, mul_one, Nat.cast_comm]; abel
  have cE : complex E = vecMulVec (atomVec e) (Pi.single i 1) := by ext a b; by_cases z : b = i <;> simp [E, vecMulVec_apply, atomVec, z]
  let G : Frame n := ⟨1, 1, _, _, _, N.succ_ne_zero, by simp, right⟩
  have bE (a b) : ‖complex E a b‖ ≤ N + 1 := by
    grw [cE, vecMulVec_apply, norm_mul, norm_le_pi_norm (atomVec e), norm_le_pi_norm (Pi.single i _), Pi.norm_single, eN]; simp
  have one (a b) : ‖(1 : Matrix (Fin n) (Fin n) ℂ) a b‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have le : G.EntriesBoundedBy₄ (2 * B R + 2) := ⟨fun a b => (one a b).trans (by linarith), fun a b => (one a b).trans (by linarith),
    fun a b => by simp only [G, map_add, map_one, Matrix.add_apply]; grw [norm_add_le, one, bE]; linarith,
    fun a b => by
      simp only [G, map_sub, map_natCast, Matrix.sub_apply]; grw [norm_sub_le, ← nsmul_one, Matrix.smul_apply, norm_nsmul_le, one, bE]; push_cast; linarith,
    by simp only [G]; push_cast; linarith⟩
  have big : 2 * B R + 2 ≤ R ^ C := le_trans (by
    rw [← mul_assoc]; exact le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.one_le) (by linarith))) (hC R R2)
  have left : (G.d : ℂ)⁻¹ • complex G.γ' * (of x.1)⁻¹ * of x.1 * complex G.γ = 1 := by
    rw [nonsing_inv_mul_cancel_right _ _ u, mul_eq_one_comm.1 G.mul_inv]
  refine ⟨{ G with h := (G.d : ℂ)⁻¹ • complex G.γ' * (of x.1)⁻¹, h' := of x.1 * complex G.γ, left := mul_eq_one_comm.1 (by rwa [← mul_assoc]) },
    ⟨fun a b => (norm_mul_entry le.inv (B := R) (fun a b => ?_) a b).trans (le_of_eq_of_le (by ring) (hC R R2)),
    fun a b => (norm_mul_entry (fun a b => (norm_le_pi_norm (x.1 a) b).trans ((norm_le_pi_norm ..).trans xg)) le.γ a b).trans (hC R R2),
    (le.mono big).γ, (le.mono big).γ', (le.mono big).d⟩, max_le ?_ ?_⟩
  · simpa [Pi.norm_single] using (norm_le_pi_norm _ a).trans (inv (Pi.single b 1))
  · simp only [Frame.map, move, left]; exact (norm_eq_zero.2 (sub_self _)).trans_le δ0.le
  have hp : ‖((G.d : ℂ)⁻¹ • complex G.γ' * (of x.1)⁻¹) *ᵥ x.2.1‖ ≤ ((N : ℝ) + 1)⁻¹ * (2 * ‖π‖) := by
    rw [← mulVec_mulVec, ← hπ, smul_mulVec, norm_smul, show complex G.γ' *ᵥ π = π - π i • r by
      simp only [G, map_sub, map_natCast, cE, sub_mulVec]; ext; simp [vecMulVec_mulVec, he, add_mulVec]; field_simp; ring]
    grw [norm_sub_le, norm_smul, r1, top, norm_inv, Complex.norm_natCast]; simp [G, two_mul]
  have hα : ‖x.2.2 ᵥ* complex G.γ‖ ≤ (n + 1) * R + N / ‖π‖ * (√δ / 4) := by
    simp only [G, map_add, map_one, cE, vecMul_add, vecMul_one, vecMul_vecMulVec, he, dotProduct_add, dotProduct_smul, hy]
    grw [norm_add_le, norm_smul, Pi.norm_single, norm_add_le, norm_smul, norm_dot_le, xα, r1, small]; simp [top]; linarith
  have hu (a b) : ‖(((G.d : ℂ)⁻¹ • complex G.γ' * (of x.1)⁻¹) *ᵥ x.2.1) a * (x.2.2 ᵥ* complex G.γ) b‖ ≤ √δ := by
    refine (norm_mul_le_of_le ((norm_le_pi_norm ..).trans hp) ((norm_le_pi_norm ..).trans hα)).trans ?_
    rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ s0] at N₁
    calc _ = 2 * (n + 1) * R * ‖π‖ + N * √δ / 2 := by field_simp; ring
      _ ≤ _ := by grw [πR]; linarith
  refine (pi_norm_le_iff_of_nonneg δ0.le).2 fun a => (pi_norm_le_iff_of_nonneg δ0.le).2 fun b => ?_
  show ‖outerProductEntry _ a * conj (outerProductEntry _ b) - 0 * 0 * _‖ ≤ _
  rw [zero_mul, zero_mul, sub_zero]
  exact (norm_mul_le_of_le (hu ..) ((Complex.norm_conj _).trans_le (hu ..))).trans_eq (Real.mul_self_sqrt δ0.le)

end FormsAsCovers.Infinity.Polar
