import Gln.GaussianModel.Arakelov.Currents.LocalCurvature
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace Arakelov.Locus
open Filter Finset Real Topology Analysis Current
variable {σ ι A κ : Type} [Fintype σ] [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A}
  {D : MetrisedLineBundle σ ι} {x : Y.sphere} {χ : MetrisedLineBundle σ ι → ℝ} {V V' : Set Y.sphere} {w : ℕ} {M ε : ℝ}

theorem eq_lagrange {f : ℚ → ℝ} {K a : ℕ} (l : K ≤ a) (h : ∀ q : ℕ, ∀ s ∈ Set.Icc (0 : ℚ) a, (fwdDiff (q : ℚ)⁻¹)^[K + 1] f s = 0) {t : ℚ} (m : t ∈ Set.Icc (0 : ℚ) a) :
    f t = ∑ j ∈ range (K + 1), f j * (Lagrange.basis (range (K + 1)) Nat.cast j).eval (t : ℝ) := by
  lift t to ℚ≥0 using m.1
  have q := t.den_pos
  obtain ⟨P, deg, val⟩ : ∃ P : Polynomial ℝ, P.natDegree ≤ K ∧ ∀ n ∈ range (K + 1), P.eval (n : ℝ) = f (n / t.den) :=
    ⟨_, Polynomial.natDegree_le_of_degree_le ((Lagrange.degree_interpolate_le _ Nat.cast_injective.injOn).trans (by simp)),
      fun _ => Lagrange.eval_interpolate_at_node (fun n : ℕ => f (n / t.den)) Nat.cast_injective.injOn⟩
  have val (n : ℕ) (l : (n / t.den : ℚ) ≤ a) : P.eval (n : ℝ) = f (n / t.den) := by
    induction n using Nat.strong_induction_on with | _ n ih =>
    obtain k | k := lt_or_ge n (K + 1)
    · exact val n (mem_range.2 k)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' k
    have := (congrFun (P.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le deg)) n).trans (h t.den (n / t.den) ⟨by positivity, le_trans (by gcongr; simp) l⟩).symm
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, sum_range_succ, sum_range_succ _ (K + 1), sum_congr rfl fun j k => ?_, add_right_inj] at this
    · simpa [div_eq_mul_inv, add_mul] using this
    congr 1; simpa [div_eq_mul_inv, add_mul] using ih (n + j) (by simpa using k) (le_trans (by gcongr; exact (mem_range.1 k).le) l)
  have e := Lagrange.eq_interpolate (s := range (K + 1)) (f := P.comp (.C t.den * .X)) Nat.cast_injective.injOn <| Polynomial.degree_le_natDegree.trans_lt <| by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (by positivity)]; norm_cast; simpa
  convert congr(($e).eval (t : ℝ))
  · simpa [← mul_comm (t : ℝ), show (t : ℝ) * t.den = t.num from mod_cast t.mul_den_eq_num, ← NNRat.cast_def] using (val t.num (NNRat.cast_def (K := ℚ) t ▸ m.2)).symm
  · rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j k => ?_
    simp [show P.eval (t.den * j : ℝ) = f j by simpa using val (t.den * j) (by simp at k ⊢; omega)]

variable (Y) in
structure Lives (χ : MetrisedLineBundle σ ι → ℝ) (V : Set Y.sphere) (w : ℕ) (M : ℝ) : Prop where
  le : ∀ D ∈ Y.ball (w + (Fintype.card σ + 2) : ℕ), |χ D| ≤ M
  diff : ∀ n ≤ Fintype.card σ + 2, ∀ E ∈ Y.ball 1, Y.Covers (fun _ : Fin n => E) V → ∀ D ∈ Y.ball w, (fwdDiff E)^[n] χ D = 0

variable (σ) in
def wide (w : ℕ) := w + 1 + 2 * (2 * w + 1 + Fintype.card σ)

variable (Y w) in
theorem exists_ray : ∃ b : ℕ → ℕ → Polynomial ℝ, ∀ {χ V M}, Y.Lives χ V (wide σ w) M → ∀ D ∈ Y.ball w, ∃ c : ℕ → ℕ → ℝ, letI s := range (Fintype.card σ + 1)
    (∀ j ∈ s, ∀ k ∈ s, |c j k| ≤ M) ∧ ∀ t : ℚ, 0 ≤ t → t ≤ 1 → χ (t • D) = ∑ j ∈ s, ∑ k ∈ s, c j k * (b j k).eval (t : ℝ) := by
  set K := Fintype.card σ
  set a := 2 * w + 1 + K
  let B := Lagrange.basis (range (K + 1)) (Nat.cast : _ → ℝ)
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ → Polynomial ℝ, ∀ j k t, (b j k).eval t = (B k).eval ((2 * w + 1) * t) * (B j).eval ((w + 1) * (1 - t)) :=
    ⟨fun j k => (B k).comp ((2 * w + 1) * .X) * (B j).comp ((w + 1) * (1 - .X)), by simp⟩
  refine ⟨b, fun {χ V M} h => ?_⟩
  have step {D E r} (i : D ∈ Y.ball r) (j : E ∈ Y.ball 1) {t} (m : t ∈ Set.Icc (0 : ℚ) a) : D + t • E ∈ Y.ball (r + a) := ball_mono (ball_add i (ball_smul j m.1)) (by simp [m.2])
  have line {D E} (i : D ∈ Y.ball (w + 1 + a)) (j : E ∈ Y.ball 1) (c : Y.Covers (fun _ : Fin (K + 1) => E) V) {t} (m : t ∈ Set.Icc (0 : ℚ) a) :
      χ (D + t • E) = ∑ j ∈ range (K + 1), χ (D + (j : ℚ) • E) * (B j).eval (t : ℝ) := eq_lagrange (f := fun t => χ (D + t • E)) le_add_self (fun q s m => by
    simpa only [fwdDiff_iter_eq_sum_shift, add_smul, smul_assoc, add_assoc] using h.diff _ (by simp [K]) _ (ball_mono (ball_smul j (t := (q : ℚ)⁻¹) (by positivity))
      (by simpa using q.cast_inv_le_one)) (c.smul (by positivity)) _ (ball_mono (step i j m) (by simp [wide, a, K]; linarith))) m
  let E (D : MetrisedLineBundle σ ι) := (2 * w + 1 : ℚ)⁻¹ • ((w + 1 : ℚ) • .unit + D)
  have u : (w + 1 : ℚ) • .unit ∈ Y.ball (w + 1) := by simpa using ball_smul unit_mem_ball (t := w + 1) (by positivity)
  have hE {D} (i : D ∈ Y.ball w) : E D ∈ Y.ball 1 := ball_mono (ball_smul (ball_add u i) (by positivity)) (by field_simp; linarith)
  have nat {j} (m : j ∈ range (K + 1)) : (j : ℚ) ∈ Set.Icc (0 : ℚ) a := by simp at m ⊢; omega
  let c D (j k : ℕ) := χ (-((w + 1 : ℚ) • .unit) + (k : ℚ) • E D + (j : ℚ) • .unit)
  have ray {D} (i : D ∈ Y.ball w) (t : ℚ) (l : 0 ≤ t) (k : t ≤ 1) : χ (t • D) = ∑ j ∈ range (K + 1), ∑ k ∈ range (K + 1), c D j k * (b j k).eval (t : ℝ) := by
    have w0 := w.cast_nonneg (α := ℚ); have K0 := K.cast_nonneg (α := ℚ)
    have m : (2 * w + 1) * t ∈ Set.Icc (0 : ℚ) a := ⟨by positivity, by simp [a]; nlinarith⟩
    rw [show t • D = -((w + 1 : ℚ) • .unit) + ((2 * w + 1) * t) • E D + ((w + 1) * (1 - t)) • .unit by simp only [E]; match_scalars <;> field_simp; ring,
      line (step (ball_neg u) (hE i) m) unit_mem_ball (Positive.unit.covers one_ne_zero K.le_succ) ⟨by nlinarith, by simp [a]; nlinarith⟩]
    refine sum_congr rfl fun j n => ?_
    rw [add_right_comm, line (step (ball_neg u) unit_mem_ball (nat n)) (hE i) (Covers.smul (Positive.covers (Positive.unit.add i.1).cast
      (fun e => by have := congr($e (Classical.arbitrary _)); have l := i.1.nonneg (Classical.arbitrary _); simp at this l; linarith) K.le_succ) (by positivity)) m, sum_mul]
    simp only [c, hb, add_right_comm _ (_ • E D), mul_assoc]; push_cast; rfl
  exact fun D i => ⟨c D, fun j m k n => h.le _ (ball_mono (step (step (ball_neg u) (hE i) (nat n)) unit_mem_ball (nat m)) (by norm_cast; simp only [wide]; omega)), ray i⟩

theorem Lives.extend (h : Y.Lives χ V (wide σ w) M) (pos : 0 < w) : ∃ Φ : _ → ℝ, (∀ D ∈ Y.ball w, Φ D = χ D) ∧ (∀ t, ∃ C, ∀ D ∈ Y.ball t, |Φ D| ≤ C) ∧
    ∀ n, ∀ D ∈ Y.bounded, ∀ E ∈ Y.bounded, (∀ᶠ q : ℕ in atTop, (fwdDiff ((q : ℚ)⁻¹ • E))^[n] χ ((q : ℚ)⁻¹ • D) = 0) → (fwdDiff E)^[n] Φ D = 0 := by
  obtain ⟨b, H⟩ := Y.exists_ray w
  choose! c le ray using H h
  set K := Fintype.card σ
  let R D (p : Polynomial ℝ) := ∀ᶠ q : ℕ in atTop, χ ((q : ℚ)⁻¹ • D) = p.eval (q : ℝ)⁻¹
  have unique {p p' : Polynomial ℝ} (h : ∀ᶠ q : ℕ in atTop, p.eval (q : ℝ)⁻¹ = p'.eval (q : ℝ)⁻¹) : p = p' := p.eq_of_infinite_eval_eq _ <|
    Set.infinite_of_injOn_mapsTo (inv_injective.comp Nat.cast_injective).injOn (fun _ => id) (Nat.frequently_atTop_iff_infinite.1 h.frequently)
  have spec {D} {n : ℕ} (p : 0 < n) (i : (n : ℚ)⁻¹ • D ∈ Y.ball w) : R D (Classical.epsilon (R D)) ∧
      (Classical.epsilon (R D)).eval 1 = ∑ j ∈ range (K + 1), ∑ k ∈ range (K + 1), c ((n : ℚ)⁻¹ • D) j k * (b j k).eval (n : ℝ) := by
    have h : R D (∑ j ∈ range (K + 1), ∑ k ∈ range (K + 1), .C (c ((n : ℚ)⁻¹ • D) j k) * (b j k).comp (n * .X)) := (eventually_ge_atTop n).mono fun q l => by
      convert ray _ i (n / q) (by positivity) (div_le_one_of_le₀ (mod_cast l) q.cast_nonneg) using 1
      · rw [smul_smul]; field_simp
      · simp [Polynomial.eval_finsetSum, div_eq_mul_inv]
    have k := Classical.epsilon_spec ⟨_, h⟩
    exact ⟨k, by rw [unique ((k.and h).mono fun _ h => h.1.symm.trans h.2)]; simp [Polynomial.eval_finsetSum]⟩
  refine ⟨fun D => (Classical.epsilon (R D)).eval 1, fun D i => (spec one_pos (by simpa)).2.trans (by simpa using (ray _ i 1 zero_le_one le_rfl).symm), fun t => ?_, fun n D i E j z => ?_⟩
  · obtain ⟨n, p, l⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop t)).exists
    refine ⟨∑ j ∈ range (K + 1), ∑ k ∈ range (K + 1), M * ‖(b j k).eval (n : ℝ)‖, fun D i => ?_⟩
    have i : (n : ℚ)⁻¹ • D ∈ Y.ball w := ball_mono (ball_smul (ball_mono i l) (by positivity)) (by simpa [p.ne'] using! pos)
    exact (congrArg norm (spec p i).2).trans_le (norm_sum_le_of_le _ fun j m => norm_sum_le_of_le _ fun k n => norm_mul_le_of_le (le _ i j m k n) le_rfl)
  have k (k : ℕ) := ((eventually_gt_atTop 0).and (eventually_narrow (add_mem i (nsmul_mem j k)) (Nat.cast_pos.2 pos))).exists.elim fun _ h => (spec h.1 h.2).1
  have := unique (p := ∑ k ∈ range (n + 1), ((-1 : ℤ) ^ (n - k) * n.choose k) • Classical.epsilon (R (D + k • E))) (p' := 0) <| by
    filter_upwards [z, (eventually_all_finset (range (n + 1))).2 fun j _ => k j] with q z h
    rw [Polynomial.eval_zero, ← z, fwdDiff_iter_eq_sum_shift, Polynomial.eval_finsetSum]
    exact sum_congr rfl fun j m => by rw [Polynomial.eval_smul, ← h j m, smul_add, smul_comm _ j]
  simpa only [fwdDiff_iter_eq_sum_shift, Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_zero] using congr(($this).eval 1)

theorem exists_local (h : ∀ V ∈ 𝓝 x, Y.Lives χ V (wide σ w) M) (pos : 0 < w) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (L : Local R x), ∀ D ∈ Y.ball w, L.φ (L.T D) = χ D := by
  classical
  obtain ⟨Φ, eq, le, diff⟩ := (h _ univ_mem).extend pos
  obtain ⟨G, _, _, T, φ, add, val, span⟩ : ∃ (G : Type) (_ : CommRing G) (_ : Algebra ℂ G) (T : _ → G) (φ : G →ₗ[ℂ] ℂ),
      (∀ D ∈ Y.bounded, ∀ E ∈ Y.bounded, T (D + E) = T D * T E) ∧ (∀ D ∈ Y.bounded, φ (T D) = Φ D) ∧ ∀ b, ∃ c : Y.bounded →₀ ℂ, b = ∑ D ∈ c.support, c D • T D := by
    refine ⟨AddMonoidAlgebra ℂ Y.bounded, inferInstance, inferInstance, fun D => if m : _ then .single ⟨D, m⟩ 1 else 0, (AddMonoidAlgebra.basis ..).constr ℂ (Φ ·.1),
      fun D a E b => by simp [a, b, add_mem a b], fun D a => by simpa [a] using (AddMonoidAlgebra.basis Y.bounded ℂ).constr_basis ℂ (fun D => (Φ D : ℂ)) ⟨D, a⟩, fun b => ?_⟩
    exact ⟨_, ((AddMonoidAlgebra.basis ..).linearCombination_repr b).symm.trans (sum_congr rfl (by simp))⟩
  let I : Ideal G := ⟨⟨⟨{a | ∀ b, φ (a * b) = 0}, by simp +contextual [add_mul]⟩, by simp⟩, fun c a h b => .trans (congrArg φ (by simp; ring)) (h (c * b))⟩
  refine ⟨G ⧸ I, inferInstance, inferInstance, ⟨(Ideal.Quotient.mk I <| T ·), fun a b => by simp [add, a, b], fun {n V E} m l i c => ?_,
    (I.restrictScalars ℂ).liftQ φ fun a h => by simpa using h 1, fun {a} => ?_, fun b t => ?_⟩, fun D m => (val D ⟨_, m⟩).trans (by rw [eq D m])⟩
  · refine (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := (T E - 1) ^ n)).2 fun b => ?_
    suffices ∀ D ∈ Y.bounded, φ ((T E - 1) ^ n * T D) = 0 by obtain ⟨c, rfl⟩ := span b; simp [mul_sum, this]
    intro D j
    have := diff n D j E m <| ((eventually_narrow m one_pos).and (eventually_narrow j (t := wide σ w) (by simp [wide]; positivity))).mono fun q k =>
      (h V i).diff n l _ k.1 (c.smul (by positivity)) _ k.2
    rw [← Complex.ofReal_zero, ← this]; clear this c l
    induction n generalizing D with
    | zero => simpa using val D j
    | succ n ih => rw [Function.iterate_succ_apply', fwdDiff, Complex.ofReal_sub, ← ih _ j, ← ih _ (add_mem j m), ← map_sub, add D j E m]; congr 1; ring
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun h => Ideal.Quotient.eq_zero_iff_mem.2 fun b => h (Ideal.Quotient.mk I b)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c, rfl⟩ := span b
  choose C le using le
  choose r m using fun D : Y.bounded => D.2
  refine ⟨∑ D ∈ c.support, ‖c D‖ * C (t + r D), fun E i => show ‖φ (T E * _)‖ ≤ _ from ?_⟩
  rw [mul_sum, map_sum]
  exact norm_sum_le_of_le _ fun D _ => by grw [← le _ _ (ball_add i (m D)), mul_smul_comm, map_smul, ← add E ⟨_, i⟩ D D.2, val _ (add_mem ⟨_, i⟩ D.2)]; simp

theorem exists_partition {V : Y.sphere → Set Y.sphere} (near : ∀ x, V x ∈ 𝓝 x) : ∃ (J : ℕ) (y : Fin J → Y.sphere) (g : Fin J → _ → ℝ), (∀ j, Y.Smooth (g j)) ∧
    ∀ v : Y.sphere, ∑ j, g j v = 1 ∧ ∀ j, 0 ≤ g j v ∧ (0 < g j v → ∃ w ∈ V (y j), Same v w) := by
  choose β smooth range zero one using fun x => exists_bump (near x)
  obtain ⟨J, y, pos⟩ : ∃ (J : ℕ) (y : Fin J → Y.sphere), ∀ v : Y.sphere, 0 < ∑ j, (1 - β (y j) v) := by
    obtain ⟨t, h⟩ := finite_cover_nhds zero
    refine ⟨_, (t.equivFin.symm ·), fun v => ?_⟩
    obtain ⟨x, m, e : β x v = 0⟩ := Set.mem_iUnion₂.1 (h.ge (Set.mem_univ v))
    exact sum_pos' (fun _ _ => sub_nonneg.2 (range ..).2) ⟨t.equivFin ⟨x, m⟩, by simp [e]⟩
  exact ⟨J, y, _, fun j => (Smooth.pi fun j => smooth (y j)).comp (ψ := fun b => (1 - b j) / ∑ j, (1 - b j)) fun v => .div (by fun_prop) (by fun_prop) (pos v).ne', fun v =>
    ⟨by rw [← sum_div, div_self (pos v).ne'], fun j => ⟨div_nonneg (sub_nonneg.2 (range ..).2) (pos v).le, fun l => one _ v fun e => by simp [e] at l⟩⟩⟩

variable (Y) in
def potential (D : MetrisedLineBundle σ ι) (p : σ → ℂ) : ℝ := D.2 (fun s => (√(Y.square p (Y.block s)))⁻¹ • p s) + ∑ i, D.1 i * log √(Y.square p i)

theorem potential_mul (m : D ∈ Y.bounded) (v : Y.sphere) {t : ι → ℂ} (n : ∀ i, t i ≠ 0) : Y.potential D (t ∘ Y.block * v) = D.2 v + ∑ i, D.1 i * log ‖t i‖ := by
  have one i : ‖‖t i‖⁻¹ • t i‖ = 1 := by simp [n]
  rw [← Same.eq (w := ⟨_, turn_mem v.2 one⟩) ⟨_, one, rfl⟩ m]
  simp only [potential, square_mul, v.2.2]; simp [Pi.mul_def, mul_assoc]

@[fun_prop] theorem contDiff_square {n} (i) : ContDiff ℝ n (Y.square · i) := .sum fun _ _ => .norm_sq ℂ (contDiff_apply ..)

theorem Smooth.potential (h : Y.Smooth D.2) {p} (m : p ∈ Y.points) : ContDiffAt ℝ 2 (Y.potential D) p := by
  have a i := square_pos.2 ((Y.mem_points.1 m).1 i)
  have b i := (sqrt_pos.2 (a i)).ne'
  have d i := (contDiff_square (n := 2) i).contDiffAt.sqrt (a i).ne'
  obtain ⟨v, e⟩ := exists_sphere m
  refine .add (.comp (g := D.2) _ ?_ (contDiffAt_pi.2 fun s => ((d _).inv (b _)).smul (contDiffAt_apply ..))) (.sum fun i _ => contDiffAt_const.mul ((d i).log (b i)))
  convert h.diff v with s
  simp [congrFun e s, b]

variable (Y) in
class Manifold : Prop where
  out (x : Y.sphere) : ∃ ρ, AnalyticAt ℂ ρ x.1 ∧ ∀ᶠ p in 𝓝 x.1, ρ p ∈ Y.points ∧ (p ∈ Y.points → ρ p = p)

def Cancels (x : Y.sphere) (c : κ → ℂ) (D : κ → MetrisedLineBundle σ ι) : Prop := ∀ n ≤ Fintype.card σ, ∀ φ : (Fin n → ℂ) → σ → ℂ, AnalyticAt ℂ φ 0 → φ 0 = x →
  (∀ᶠ z in 𝓝 0, φ z ∈ Y.points) → ∑ k, c k * (hess (Y.potential (D k) ∘ φ) 0).det = 0

variable [Y.Manifold] {c : κ → ℂ} {D : κ → MetrisedLineBundle σ ι}

theorem Cancels.sum_eq_zero (z : Cancels x c D) (s : ∀ k, Y.Smooth (D k).2) (m : ∀ k, D k ∈ Y.ball w) (pos : 0 < w) (h : ∀ V ∈ 𝓝 x, Y.Lives χ V (wide σ w) M) :
    ∑ k, c k * χ (D k) = 0 := by
  classical
  obtain ⟨R, _, _, L, val⟩ := exists_local h pos
  obtain ⟨ρ, an, h⟩ := Manifold.out x
  have e := h.self_of_nhds.2 x.2.1
  have d k := ((s k).potential h.self_of_nhds.1).comp _ (an.contDiffAt.restrict_scalars ℝ)
  have eq k : L.germ 0 (Y.potential (D k) ∘ ρ) = L.T (D k) := by
    rw [← L.germ_eq (D k).1 (d k), L.eq_germ (s k).mem]
    filter_upwards [(tendsto_affine x).eventually h, eventually_ratio x] with v h n
    have n i : (ratio x v)⁻¹ i ≠ 0 := inv_ne_zero (n i)
    rw [Function.comp, h.2 (Y.smul_mem v.2.1 n), affine, potential_mul (s k).mem v n]; simp
  have := L.sum_germ (c := c) d fun n B => by
    have a : AnalyticAt ℂ (x.1 + Matrix.vecMul · B) 0 := analyticAt_const.add (B.vecMulLinear.toContinuousLinearMap.analyticAt 0)
    obtain l | l := lt_or_ge (Fintype.card σ) n
    · refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (by_contra fun ne => l.not_ge ?_)
      simpa using (Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit ne))).ge.trans ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _))
    simp only [← hess_linear (d _)]
    exact z n l _ (an.comp_of_eq a (by simp)) (by simpa) (a.continuousAt.eventually (p := (ρ · ∈ Y.points)) (by simpa using h.mono fun _ => And.left))
  simpa [eq, val _ (m _)] using congr(L.φ $this)

theorem Cancels.estimate (z : Cancels x c D) (s : ∀ k, Y.Smooth (D k).2) (m : ∀ k, D k ∈ Y.ball w) (pos : 0 < w) (p : 0 < ε) :
    ∃ V ∈ 𝓝 x, ∀ χ M, Y.Lives χ V (wide σ w) M → ‖∑ k, c k * χ (D k)‖ ≤ ε * M := by
  by_contra! h
  obtain ⟨V, basis⟩ := (𝓝 x).exists_antitone_basis
  choose χ M lives big using fun n => h _ (basis.mem n)
  have mem k : D k ∈ Y.ball (wide σ w + (Fintype.card σ + 2) : ℕ) := ball_mono (m k) (Nat.cast_le.2 (by simp only [wide]; omega))
  have M0 n : 0 < M n := ((abs_nonneg _).trans ((lives n).le _ (ball_mono (const_mem_ball 0) (Nat.cast_nonneg _)))).lt_of_ne fun e => by
    simpa [← e, fun k => abs_nonpos_iff.1 (e ▸ (lives n).le _ (mem k))] using big n
  have : ∀ D ∈ Y.ball (wide σ w + (Fintype.card σ + 2) : ℕ), ∃ y ∈ Metric.closedBall 0 1, Tendsto (fun n => χ n D / M n) (hyperfilter ℕ) (𝓝 y) := fun D m =>
    (isCompact_closedBall ..).ultrafilter_le_nhds' ((hyperfilter ℕ).map _) (Ultrafilter.mem_map.2 (univ_mem' fun n => by simpa [abs_of_pos (M0 n), div_le_one (M0 n)] using (lives n).le D m))
  choose! Φ le lim using this
  have t := (tendsto_finsetSum univ fun k _ => (lim _ (mem k)).ofReal.const_mul (c k)).norm
  rw [z.sum_eq_zero s m pos (M := 1) fun U i => ⟨fun D m => by simpa using le D m, fun n l E j c D m => ?_⟩, norm_zero] at t
  · exact p.not_ge (ge_of_tendsto' t fun n => by simpa [← mul_div_assoc, ← sum_div, abs_of_pos (M0 n), le_div_iff₀ (M0 n)] using (big n).le)
  rw [fwdDiff_iter_eq_sum_shift]
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k r => (lim _ (ball_mono (ball_add m (ball_nsmul j k)) ?_)).const_smul _) tendsto_const_nhds ?_
  · norm_cast; simp at r; omega
  filter_upwards [Nat.hyperfilter_le_atTop (basis.eventually_subset i)] with k sub
  simpa only [fwdDiff_iter_eq_sum_shift, sum_div, smul_div_assoc, zero_div] using congr($((lives k).diff n l E j (c.mono sub) D m) / M k)

end Arakelov.Locus
