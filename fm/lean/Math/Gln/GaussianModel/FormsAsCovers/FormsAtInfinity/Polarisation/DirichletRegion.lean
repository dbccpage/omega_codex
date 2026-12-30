import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.NaturalCoordinates
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.NegligibleErrors

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set Real
open scoped Matrix

variable {n : ℕ} {h m l R X ρ : ℝ} {a : Fin n × Fin n} {y : Par n} {U : Set (Par n)}

theorem exists_dirichlet (n : ℕ) [NeZero n] : ∃ C : ℕ, ∀ R ≥ (2 : ℝ), ∀ W : Matrix (Fin n) (Fin n) ℂ, W.det = 0 → ∀ B, (∀ v, ‖W *ᵥ v‖ ≤ B * ‖v‖) → 0 ≤ B →
    ∃ (χ : Atom n →+ ℤ) (e : Atom n), Odd (χ e) ∧ ‖atomVec e‖ ≤ R ^ C ∧ ‖W *ᵥ atomVec e‖ ≤ B * R⁻¹ := by
  obtain ⟨C, net⟩ := exists_net (Vec n)
  refine ⟨C + 1, fun R R2 W det B le B0 => ?_⟩
  obtain ⟨v, v0, ker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 det
  obtain ⟨i, top⟩ := exists_norm_eq v
  have ne : v i ≠ 0 := norm_ne_zero_iff.1 (top ▸ norm_ne_zero_iff.2 v0)
  choose e ei near using exists_along ne
  obtain ⟨s, card, close⟩ := net R R2 (fun N : Fin (⌊R ^ C⌋₊ + 1) => atomVec (e N) - ((N : ℕ) / v i) • v) fun N => (near N).trans (by linarith)
  obtain ⟨N, no⟩ : ∃ N, N ∉ s := by_contra fun k => (Nat.lt_floor_add_one (R ^ C)).not_ge (by
    simpa [Finset.eq_univ_of_forall (not_exists_not.1 k)] using card)
  obtain ⟨M, mem, close⟩ := close N
  obtain ⟨f, f0, small⟩ : ∃ f : Atom n, f ≠ 0 ∧ ‖atomVec f‖ ≤ R ^ (C + 1) ∧ ‖W *ᵥ atomVec f‖ ≤ B * R⁻¹ := by
    rw [sub_sub_sub_comm, ← sub_smul, ← sub_div, ← Unit.atomHom_apply, ← Unit.atomHom_apply, ← map_sub, Unit.atomHom_apply] at close
    refine ⟨e N - e M, fun z => no ((show M = N by simpa [ei, sub_eq_zero, Fin.val_inj, eq_comm] using congrFun z i) ▸ mem), ?_,
      le_of_eq_of_le (by simp [Matrix.mulVec_sub, Matrix.mulVec_smul, ker]) ((le _).trans (mul_le_mul_of_nonneg_left close B0))⟩
    have b (N : Fin (⌊R ^ C⌋₊ + 1)) : (N : ℕ) ≤ R ^ C := (Nat.le_floor_iff (by positivity)).1 N.is_le
    have : ‖((N : ℕ) - (M : ℕ) : ℂ)‖ ≤ R ^ C := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real]
      exact abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) (b N) (Nat.cast_nonneg _) (b M)
    grw [norm_le_insert' _ ((((N : ℕ) - (M : ℕ)) / v i) • v), close, norm_smul, norm_div, top, div_mul_cancel₀ _ (norm_ne_zero_iff.2 v0), this, pow_succ]
    nlinarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ R), one_le_pow₀ (n := C) (by linarith : 1 ≤ R)]
  obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt ‖atomVec f‖ one_lt_two
  induction k generalizing f with
  | zero => exact absurd (Unit.one_le_atom f0) (by simpa using lt)
  | succ k ih =>
    by_cases odd : ∃ χ : Atom n →+ ℤ, Odd (χ f)
    · exact odd.imp fun _ o => ⟨f, o, small⟩
    simp only [not_exists, Int.not_odd_iff_even] at odd
    choose r hr using fun i => odd (.mk' (fun t => (t i).re) fun _ _ => rfl)
    choose s hs using fun i => odd (.mk' (fun t => (t i).im) fun _ _ => rfl)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + g := ⟨fun i => ⟨r i, s i⟩, funext fun i => Zsqrtd.ext (hr i) (hs i)⟩
    simp only [show atomVec (g + g) = (2 : ℂ) • atomVec g from (map_add Unit.atomHom g g).trans (two_smul ..).symm, Matrix.mulVec_smul, norm_smul,
      Complex.norm_two] at small lt
    exact ih g (fun z => f0 (by simp [z])) ⟨by linarith [small.1, norm_nonneg (atomVec g)], by linarith [small.2, norm_nonneg (W *ᵥ atomVec g)]⟩
      (by rw [pow_succ] at lt; linarith)

structure Centre (X ρ : ℝ) (a : Fin n × Fin n) (y : Par n) : Prop where
  one : y.2.2.1 a.1 = 1
  zero : y.2.1 a.1 = 0
  le : ‖y‖ ≤ X
  dir : ‖y.2.2.1‖ ≤ 1
  large : 1 ≤ X * ‖y.2.2.2 a.2‖
  top : ‖y.2.2.2‖ ≤ ‖y.2.2.2 a.2‖
  apart (v) : ‖v‖ ≤ X * ‖(y.2.2.2 ⬝ᵥ v, y.1 ⬝ᵥ v)‖ + ‖side y v 0‖ / (16 * ρ)

structure Region (y : Par n) (j : Fin n) (χ : Atom n →+ ℤ) (l ρ X R : ℝ) : Prop where
  good : Good (Metric.ball y R⁻¹) l ρ R
  le : ∀ x ∈ Metric.ball y R⁻¹, ‖x‖ ≤ R
  large (i) : ∀ x ∈ Metric.ball y R⁻¹, 1 ≤ R * ‖x.2.2.2 ⬝ᵥ tilt j i‖
  along : ∃ e, Along (Metric.ball y R⁻¹) χ e l X (log R)

theorem side_sub (x y : Par n) (v η) : side x v η - side y v η = side (x - y) v η := by ext; simp [side]; ring

theorem exists_region (n : ℕ) [NeZero n] : ∃ C : ℕ, ∀ ρ ≥ 1, ∀ᶠ X : ℝ in atTop, ∀ {a y l}, Centre X ρ a (y : Par n) → X ^ (C + 1) ≤ l →
    ∃ χ, Region y a.2 χ l ρ X (X ^ (C + 1)) := by
  obtain ⟨D, dir⟩ := exists_dirichlet n
  obtain ⟨C, hC⟩ := pol fun X => X * (X * X * (X ^ 4) ^ D) * X
  refine ⟨C, fun ρ ρ1 => ?_⟩
  filter_upwards [eventually_ge_atTop (100 * ρ), eventually_ge_atTop (100 * (n : ℝ)), eventually_ge_atTop (exp 1)] with X Xρ Xn Xe a y l c Rl
  have X1 : 100 ≤ X := by linarith
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have E1 : 1 ≤ (X ^ 4) ^ D := one_le_pow₀ (one_le_pow₀ (by linarith))
  have big := (hC X (by linarith)).trans (pow_le_pow_right₀ (by linarith) C.le_succ)
  generalize X ^ (C + 1) = R at big Rl
  have XX : X * X ≤ R := le_trans (by gcongr; exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le (by nlinarith) E1)) big
  have XR : 100 * X ≤ R := by nlinarith only [XX, X1]
  have R0 : 0 < R := by linarith
  have l0 : 0 < l := by linarith
  have u : X * R⁻¹ * X ≤ 1 := by rwa [mul_right_comm, mul_inv_le_iff₀ R0, one_mul]
  have r0 := inv_pos.2 R0
  have u0 : 0 < X * R⁻¹ := by positivity
  have u' : X * R⁻¹ ≤ 100⁻¹ := by nlinarith only [u, X1, u0]
  have r1 : R⁻¹ ≤ 100⁻¹ := by nlinarith only [u', X1, r0]
  have near {x} (m : x ∈ Metric.ball y R⁻¹) : ‖x - y‖ ≤ R⁻¹ := (mem_ball_iff_norm.1 m).le
  have le {x} (m : x ∈ Metric.ball y R⁻¹) : ‖x‖ ≤ 2 * X := by linarith [norm_le_insert' x y, near m, c.le]
  obtain ⟨χ, e, odd, eR, small⟩ := dir (X ^ 4) (le_trans (by linarith) (le_self_pow₀ (by linarith) four_ne_zero)) (.of y.2.1)
    (Matrix.det_eq_zero_of_row_eq_zero a.1 (congrFun c.zero)) (n * X)
    (fun v => le_of_eq_of_le (by congr 1; ext; simp [side, Matrix.mulVec]) ((norm_side_le y v 0).trans (by grw [c.le]; simp; linarith))) (by positivity)
  refine ⟨χ, ⟨Metric.isOpen_ball, convex_ball .., by linarith, by linarith, fun x m => ?_, fun x m v η b => ?_⟩, fun x m => by linarith [le m], fun i x m => ?_,
    e, odd, (le_log_iff_exp_le R0).2 (by linarith), fun x m => ?_, fun x m => ?_⟩
  · linarith [norm_le_insert' x.2.2.1 y.2.2.1, c.dir, show ‖x.2.2.1 - y.2.2.1‖ ≤ _ from (norm_parts (x - y)).2.2.1.trans (near m)]
  · obtain ⟨δ, hδ⟩ : ∃ δ, δ = (n * ‖v‖ + ‖η‖) * R⁻¹ := ⟨_, rfl⟩
    have δ0 : 0 ≤ δ := hδ ▸ by positivity
    have v0 := norm_nonneg v; have η0 := norm_nonneg η; have ν0 := norm_nonneg (outer l x v η)
    have s : ‖side y v η‖ ≤ ρ + δ := by grw [norm_le_insert (side x v η), b, side_sub, norm_side_le, near m, hδ]
    have s₁ : ‖η‖ ≤ ρ + δ := le_of_eq_of_le (by simp [side, c.zero, c.one]) ((norm_le_pi_norm _ a.1).trans s)
    have s₂ : ‖side y v 0‖ / (16 * ρ) ≤ (1 + δ) / 8 := by
      grw [eq_sub_of_add_eq (side_eq y v η).symm, norm_sub_le, norm_smul, c.dir, s, s₁]; rw [div_le_iff₀ (by positivity)]; nlinarith only [δ0, ρ1]
    have o : ‖(y.2.2.2 ⬝ᵥ v, y.1 ⬝ᵥ v)‖ ≤ ‖outer l x v η‖ + δ := by
      rw [show (y.2.2.2 ⬝ᵥ v, y.1 ⬝ᵥ v) = outer l x v η - ((x - y).2.2.2 ⬝ᵥ v, (x - y).1 ⬝ᵥ v) + (0, η / l) by ext <;> simp [outer]]
      grw [norm_add_le, norm_sub_le, norm_dots_le, near m, show ‖((0 : ℂ), η / l)‖ = ‖η‖ / l by simp [abs_of_pos l0, div_nonneg, l0.le], ← Rl, hδ]
      exact le_of_eq (by ring)
    have Xδ : X * δ ≤ (‖v‖ + 1 + δ) / 100 := calc
      _ = X * R⁻¹ * n * ‖v‖ + X * R⁻¹ * ‖η‖ := by rw [hδ]; ring
      _ ≤ X * R⁻¹ * (X / 100) * ‖v‖ + X * R⁻¹ * (X / 100 + δ) := by gcongr <;> linarith
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right u v0, mul_le_mul_of_nonneg_right u' δ0]
    have ap := c.apart v
    grw [o, s₂] at ap
    have := mul_le_mul_of_nonneg_right X1 δ0
    exact ⟨by nlinarith only [s₁, Xδ, this, XR, Xρ, X1, v0, δ0], by linarith [mul_le_mul_of_nonneg_right XR ν0, mul_nonneg (by linarith : 0 ≤ X) ν0]⟩
  · have b₁ : ‖y.2.2.2 a.2‖ ≤ ‖y.2.2.2 ⬝ᵥ tilt a.2 i‖ := by
      have := norm_le_add_norm_add' (y.2.2.2 i) (y.2.2.2 a.2 * 2)
      simp [tilt] at this ⊢; linarith [(norm_le_pi_norm _ i).trans c.top]
    have b₂ : ‖y.2.2.2 ⬝ᵥ tilt a.2 i‖ ≤ ‖x.2.2.2 ⬝ᵥ tilt a.2 i‖ + X / 100 * (R⁻¹ * 3) := by
      grw [norm_le_insert (x.2.2.2 ⬝ᵥ tilt a.2 i) (y.2.2.2 ⬝ᵥ tilt a.2 i), ← sub_dotProduct, norm_dot_le (_ - _), norm_tilt]
      gcongr; exacts [by linarith, (norm_parts (x - y)).2.2.2.trans (near m)]
    have := c.large
    grw [b₁, b₂] at this
    nlinarith only [this, u, XR, X1, norm_nonneg (x.2.2.2 ⬝ᵥ tilt a.2 i)]
  · grw [norm_le_insert' _ (side y (atomVec e) 0), side_sub, norm_side_le (x - y), near m, eR,
      show side y (atomVec e) 0 = .of y.2.1 *ᵥ atomVec e by ext; simp [side, Matrix.mulVec], small, show (n : ℝ) ≤ X / 2 by linarith, ← big, norm_zero]
    field_simp; nlinarith only [X1, E1, mul_le_mul_of_nonneg_right (show X ≤ X ^ 3 from le_self_pow₀ (by linarith) three_ne_zero) (zero_le_one.trans E1)]
  rw [exp_log R0, outer, zero_div, sub_zero]
  grw [norm_dots_le, le m, eR, show (n : ℝ) ≤ X / 2 by linarith, ← big, ← le_mul_of_one_le_right (a := X * (X * X * _)) (by positivity) (by linarith : 1 ≤ X)]
  linarith

theorem Region.unique {j χ M γ x} {c d c₁ c₂ : ℂ} (r : Region y j χ l ρ X R) (ρ1 : 1 ≤ ρ) (big : 4 * R ^ 2 ≤ (M : ℕ)) (c1 : ‖c‖ = 1) (d1 : ‖d‖ = 1)
    (e : ‖c₁‖ = ‖c₂‖) {i} (m₁ : raw h m i c₁ x ∈ Metric.ball y R⁻¹) (m₂ : raw h m i c₂ (rescale c d (move 1 (complex (1 + M • γ)) x)) ∈ Metric.ball y R⁻¹) :
    γ = 0 := by
  have R2 := r.good.two
  have c0 : c ≠ 0 := fun z => by simp [z] at c1
  refine Matrix.ext fun a k => congrFun (f := (γ · k)) (g := 0) (by_contra fun ne => ?_) a
  obtain ⟨v, hv⟩ : ∃ v, v = M • atomVec (γ · k) := ⟨_, rfl⟩
  have col (w : Vec n) : (w ᵥ* complex (1 + M • γ)) k = w k + w ⬝ᵥ v := by
    rw [map_add, map_one, map_nsmul, Matrix.vecMul_add, Matrix.vecMul_one, hv]; rfl
  have row (j) : (move 1 (complex (1 + M • γ)) x).1 j k = x.1 j k + x.1 j ⬝ᵥ v := by rw [move, one_mul]; exact col _
  have dir : (move 1 (complex (1 + M • γ)) x).2.1 = x.2.1 := Matrix.one_mulVec _
  have al : (move 1 (complex (1 + M • γ)) x).2.2 k = _ := col _
  generalize move 1 _ x = z at m₂ row dir al
  have dist : ‖raw h m i c₂ (rescale c d z) - raw h m i c₁ x‖ ≤ 1 := by
    rw [← dist_eq_norm]; linarith [dist_triangle_right (raw h m i c₂ (rescale c d z)) (raw h m i c₁ x) y, Metric.mem_ball.1 m₁, Metric.mem_ball.1 m₂, inv_anti₀ two_pos R2]
  have s : ‖side (raw h m i c₁ x) v 0‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => le_of_eq_of_le (by
    congr 1
    rw [side, show (raw h m i c₁ x).2.1 j = (h : ℂ) • (x.1 j - (x.2.1 j / x.2.1 i) • x.1 i) from rfl]
    simp [raw, rescale, row, dir, mul_div_mul_left _ _ c0]; ring) ((norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans ((norm_parts _).2.1.trans dist)))
  have o : ‖outer l (raw h m i c₁ x) v 0‖ ≤ R + R := by
    have b {w} (m : w ∈ Metric.ball y R⁻¹) := (norm_le_pi_norm _ k).trans ((norm_parts _).2.2.2.trans (r.le _ m))
    refine max_le ((norm_le_add_norm_add' ((raw h m i c₁ x).2.2.2 k) _).trans (add_le_add (le_of_eq_of_le ?_ (b m₂)) (b m₁)))
      ((le_of_eq_of_le (by simp [outer, raw, rescale, row, mul_add]) ((norm_le_pi_norm _ k).trans ((norm_parts _).1.trans dist))).trans (by linarith))
    simp only [outer, raw, rescale, dir, al, Pi.smul_apply, smul_dotProduct, ← smul_add, norm_smul, norm_mul, c1, d1, e, one_mul]
  have := (r.good.side _ m₁ v 0 (s.trans ρ1)).2
  grw [o, hv, RCLike.norm_nsmul ℝ, nsmul_eq_mul, ← Unit.one_le_atom ne] at this
  nlinarith

variable {k : ℕ} {c : ℝ} {φ : Vec n → ℝ}

theorem Small.scale (s : Small k ρ c φ) {r : ℝ} (p : 0 < r) (l : r ≤ 1) : Small k (ρ / r) c fun v => φ (r • v) := by
  have norm (v : Vec n) : ‖r • v‖ = r * ‖v‖ := norm_smul_of_nonneg p.le v
  obtain ⟨A, e⟩ : ∃ A : Vec n →L[ℝ] Vec n, ∀ v, A v = r • v := ⟨r • .id ℝ _, fun _ => rfl⟩
  refine ⟨⟨s.bump.smooth.comp (contDiff_const_smul r), HasCompactSupport.comp_smul (f := φ) s.bump.compact p.ne'⟩,
    fun v z => (le_div_iff₀' p).2 (norm v ▸ s.radius _ z), fun j b v => ?_⟩
  rw [show (fun v => φ (r • v)) = φ ∘ A from funext fun v => congrArg φ (e v).symm]
  exact (norm_deriv_comp_le s.bump.smooth A (A.opNorm_le_bound zero_le_one fun v => by rw [e, norm]; gcongr) j v).trans (s.le j b _)

theorem lipschitz_pass (b : Bump φ) (k J N : ℕ) : ∃ K ρ, ∀ ε δ : Vec n, ‖ε‖ ≤ 1 → ‖δ‖ ≤ 1 → Small k ρ (K * ‖ε - δ‖) fun v => pass J N ε φ v - pass J N δ φ v := by
  let Lip (Φ : Vec n → Vec n → ℝ) := ∃ K ρ, ∀ ε δ : Vec n, ‖ε‖ ≤ 1 → ‖δ‖ ≤ 1 → Small (k + 1) ρ K (Φ δ) ∧ Small k ρ (K * ‖ε - δ‖) fun v => Φ ε v - Φ δ v
  have sub {Φ Ψ} : Lip Φ → Lip Ψ → Lip fun ε v => Φ ε v - Ψ ε v := fun ⟨K, ρ, a⟩ ⟨L, σ, b⟩ => ⟨K + L, max ρ σ, fun ε δ p q =>
    ⟨((a ε δ p q).1.mono le_rfl (by simp) le_rfl).sub ((b ε δ p q).1.mono le_rfl (by simp) le_rfl),
      (((a ε δ p q).2.mono le_rfl (by simp) le_rfl).sub ((b ε δ p q).2.mono le_rfl (by simp) le_rfl)).congr (fun _ => by ring) (add_mul ..).ge⟩⟩
  have mul {Φ} (c : ℝ) : Lip Φ → Lip fun ε v => c * Φ ε v := fun ⟨K, ρ, a⟩ => ⟨|c| * K, ρ, fun ε δ p q =>
    ⟨(a ε δ p q).1.mul c, ((a ε δ p q).2.mul c).congr (fun _ => by ring) (mul_assoc ..).ge⟩⟩
  have shift {Φ} (s : ℝ) (one : ‖s‖ = 1) : Lip Φ → Lip fun ε v => Φ ε (v + s • ε) := fun ⟨K, ρ, a⟩ => ⟨2 * K, ρ + 3, fun ε δ p q => by
    obtain ⟨a, b⟩ := a ε δ p q
    have n (v : Vec n) : ‖s • v‖ = ‖v‖ := by rw [norm_smul, one, one_mul]
    exact ⟨(a.shift _).mono le_rfl (by rw [n]; linarith) (by linarith [a.nonneg]), (((b.shift (s • ε)).mono le_rfl (by rw [n]; linarith) le_rfl).add
      (((a.diff (s • (ε - δ))).shift (s • δ)).mono le_rfl (by rw [n, n]; linarith [norm_sub_le ε δ]) le_rfl)).congr (fun v => by simp [smul_sub])
      (by rw [n]; linarith)⟩⟩
  have iter {Φ} (h : Lip Φ) : Lip fun ε => (quarter ε)^[J] (Φ ε) := by
    induction J with
    | zero => exact h
    | succ J h =>
      simp only [Function.iterate_succ_apply']
      simpa only [one_smul, neg_smul] using! mul 4⁻¹ (sub (sub (mul 2 h) (shift 1 (by simp) h)) (shift (-1) (by simp) h))
  obtain ⟨K, ρ, a⟩ : Lip fun ε => pass J N ε φ := by
    induction N with
    | zero =>
      obtain ⟨ρ, -, r⟩ := b.exists_radius
      obtain ⟨K, K0, s⟩ := exists_small b r (k + 1)
      exact ⟨K, ρ, fun _ _ _ _ => ⟨s, ((s.mono k.le_succ le_rfl le_rfl).mul 0).congr (by simp [pass]) (by simp; positivity)⟩⟩
    | succ N h => simpa only [pass_succ] using sub h (iter h)
  exact ⟨K, ρ, fun ε δ p q => (a ε δ p q).2⟩

variable {P : Type} [Divisors P]

theorem eventually_family (b : Bump φ) (C J N : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ {M r} {G : (Vec n → ℝ) → P → ℝ} {I : Type} (ε : I → Vec n) (d : I → ℝ), X ≤ M → M⁻¹ ≤ r → r ≤ 1 →
    (∀ φ ψ, Bump φ → Bump ψ → G (φ - ψ) = G φ - G ψ) → (∀ φ c, ∀ R ≥ (2 : ℝ), M ≤ R → Small C R c φ → SizeLE (G φ) (R ^ C * c)) → (∀ φ, Bump φ → G φ ∈ units P) →
    (∀ i, ‖ε i‖ ≤ 1) → (∀ i, |d i| ≤ 1) → Family (fun i p => d i * G (fun v => pass J N (ε i) φ (r • v)) p) ((M * M) ^ C * M) := by
  obtain ⟨ρ, -, rad⟩ := b.exists_radius
  obtain ⟨c, -, s⟩ := exists_small b rad C
  obtain ⟨K, σ, lip⟩ := lipschitz_pass b C J N
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (ρ + N * (J * 1)), eventually_ge_atTop (2 ^ N * c)] with X X2 Xρ Xc M r G I ε d XM Mr r1 add size unit ε1 d1
  have M0 : 0 < M := by linarith
  have r0 := (inv_pos.2 M0).trans_le Mr
  have sm (i) : Small C (M * M) M fun v => pass J N (ε i) φ (r • v) :=
    (((s.pass (ε i) J N).mono (ρ' := M) le_rfl (by grw [ε1, Xρ, XM]) (Xc.trans XM)).scale r0 r1).mono le_rfl (by grw [← Mr, div_inv_eq_mul]) le_rfl
  have sz (i) := size _ _ _ (by nlinarith) (by nlinarith) (sm i)
  refine .of_lipschitz (K := (M * M) ^ C * M + max M (σ / r) ^ C * |K|) (fun i => .of_unit (Submodule.smul_mem _ (d i) (unit _ (sm i).bump)))
    (fun i => ((sz i).mul_left _).mono (mul_le_of_le_one_left (by positivity) (d1 i))) (fun i => (ε i, d i)) (fun i => max_le (ε1 i) (d1 i)) fun i j => ?_
  have := size ((fun v => pass J N (ε i) φ (r • v)) - fun v => pass J N (ε j) φ (r • v)) (|K| * ‖ε i - ε j‖) (max M (σ / r)) (le_max_of_le_left (by linarith))
    (by simp) (((lip _ _ (ε1 i) (ε1 j)).scale r0 r1).mono le_rfl (by simp) (by gcongr; exact le_abs_self K))
  rw [add _ _ (sm i).bump (sm j).bump] at this
  refine ((((sz i).mul_left (d i - d j)).add (this.mul_left (d j))).mono ?_).congr fun p => by simp only [Pi.sub_apply]; ring
  grw [Real.norm_eq_abs (d j), d1, show ‖d i - d j‖ ≤ _ from norm_snd_le ((ε i, d i) - (ε j, d j)), show ‖ε i - ε j‖ ≤ _ from norm_fst_le ((ε i, d i) - (ε j, d j))]
  linarith

end FormsAsCovers.Infinity.Polar
