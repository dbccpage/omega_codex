import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.SharpPolarisation
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.RapidlyDecreasingForms

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set
open Norm (Fibre Fn Same)
open scoped ContDiff Matrix RealInnerProductSpace

variable {n N : ℕ} {x y : Point n} {P : Type} [Divisors P] {Y : Tests.Space P} {F : Fibre Y}

theorem coord_comp (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : P → W} {B : ℝ}
    (le : ∀ p, ‖f p‖ ≤ B) (h : ∀ A : W →L[ℝ] ℝ, F.Coord fun p => A (f p)) {g : W → ℝ} (s : ContDiff ℝ 2 g) : F.Coord fun p => g (f p) := by
  have dom {R u} : F.Dom R u ↔ Dominates (fun p => R * F.H p) u := (and_congr (hY _) (hY _)).trans ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  have ev {u} (h : u ∈ F.Tame) : ∀ᶠ R in atTop, Dominates (fun p => R * F.H p) u := let ⟨R, _, d⟩ := h; (eventually_ge_atTop R).mono fun _ l => dom.1 (d.mono l)
  let e := toEuclidean (E := W)
  obtain ⟨R, R0, dz, d⟩ := ((eventually_ge_atTop 0).and ((ev ⟨1, zero_le_one, F.dom_z⟩).and (eventually_all.2 fun i =>
    (ev (h (EuclideanSpace.proj i ∘L e.toContinuousLinearMap)).one).and (ev (h (EuclideanSpace.proj i ∘L e.toContinuousLinearMap)).two)))).exists
  obtain ⟨D, D1, mem⟩ : ∃ D ≥ 1, ∀ p, ‖e (f p)‖ ≤ D := ⟨_, le_max_left 1 _, fun p => le_max_of_le_right (e.toContinuousLinearMap.le_opNorm_of_le (le p))⟩
  have semi {g : W → ℝ} (s : ContDiff ℝ 2 g) : ∀ᶠ S in atTop, IsConvex fun p => S * F.H p + F.z p * g (f p) := by
    obtain ⟨C, C0, jet⟩ := Unit.exists_jet (convex_closedBall 0 D) (isCompact_closedBall 0 D) fun _ _ => (s.comp e.symm.contDiff).contDiffAt
    have op : IsOperation (3 * (C * D ^ 2)) (fun (i : Option _) p => F.z p * i.elim 1 (e (f p))) fun p => F.z p * (g (f p) + C * ‖e (f p)‖ ^ 2) := fun p => by
      obtain ⟨c, ℓ, a, b, t⟩ := jet _ (mem_closedBall_zero_iff.2 (mem p)) fun q => mem_closedBall_zero_iff.2 (mem q)
      simp only [Function.comp, e.symm_apply_apply] at t
      let k (i : Option _) := i.elim (c - ℓ (e (f p)) - C * ‖e (f p)‖ ^ 2) fun i => ℓ (EuclideanSpace.single i 1) + 2 * C * e (f p) i
      have eq (q) : ∑ i, k i * (F.z q * i.elim 1 (e (f q))) = F.z q * (c + ℓ (e (f q) - e (f p)) - C * ‖e (f q) - e (f p)‖ ^ 2 + C * ‖e (f q)‖ ^ 2) := by
        have : ∑ i, k (some i) * e (f q) i = ℓ (e (f q)) + 2 * C * ⟪e (f q), e (f p)⟫ := by
          rw [← congrArg ℓ ((EuclideanSpace.basisFun _ ℝ).sum_repr (e (f q))), map_sum, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp [k]; ring
        simp only [mul_left_comm _ (F.z q), ← Finset.mul_sum, Fintype.sum_option, Option.elim, this]
        simp only [k, Option.elim, norm_sub_sq_real, map_sub]; ring
      have DD : C * D ≤ C * D ^ 2 := by gcongr; nlinarith
      have CD := le_mul_of_one_le_right C0.le D1
      refine ⟨k, ?_, by rw [eq]; simp [show g (f p) = c by simpa [sub_eq_zero] using (t p).2], fun q =>
        (eq q).trans_le (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (t q).2).1]) (F.nonneg q))⟩
      rintro (_ | i) <;> simp only [k, Option.elim]
      · grw [abs_sub, abs_sub, a, show |ℓ _| ≤ _ from ℓ.le_of_opNorm_le_of_le b (mem p), abs_of_nonneg (by positivity), mem]; linarith
      grw [abs_add_le, show |ℓ _| ≤ _ from ℓ.le_of_opNorm_le b _, abs_mul, abs_of_pos (by positivity), show |e (f p) i| ≤ _ from PiLp.norm_apply_le (e (f p)) i, mem]
      simp; linarith
    have c := (op.convex (H := fun _ p => R * F.H p) (by rintro (_ | i); exacts [by simpa using dz, (d i).1])).add
      ((convex_sum (s := .univ) fun i _ => (d i).2.2).const_mul C0.le)
    refine (eventually_ge_atTop ((3 * (C * D ^ 2) * (Module.finrank ℝ W + 1) + C * Module.finrank ℝ W) * R)).mono fun S l =>
      (c.add (((hY _).1 F.convex).const_mul (sub_nonneg.2 l))).congr fun p => ?_
    simp [EuclideanSpace.norm_sq_eq, ← Finset.mul_sum]; ring
  have tame {g : W → ℝ} (s : ContDiff ℝ 2 g) : (F.z * fun p => g (f p)) ∈ F.Tame := ((eventually_ge_atTop 0).and ((semi s).and (semi s.neg))).exists.imp
    fun _ => .imp_right fun h => dom.2 ⟨h.1, h.2.congr fun _ => by simp [sub_eq_add_neg]⟩
  obtain ⟨C, b⟩ := (isCompact_closedBall (0 : W) B).bddAbove_image s.continuous.abs.continuousOn
  exact ⟨⟨_, le_max_left 0 C, fun p => le_max_of_le_right (b ⟨_, mem_closedBall_zero_iff.2 (le p), rfl⟩)⟩, tame s, tame (s.pow 2)⟩

theorem translate_eq (γ : Matrix (Fin n) (Fin n) ℂ) (x : Point n) : Norm.translate γ x = move 1 γ x := by simp only [move, one_mul, Matrix.one_mulVec]; rfl

theorem det_complex {A : Matrix (Fin n) (Fin n) GaussianInt} : (complex A).det = 1 ↔ A.det = 1 := by
  rw [← RingHom.map_det, map_eq_one_iff _ GaussianInt.toComplex_injective]

variable (n N) in
def congruence : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℂ) where
  carrier := {γ | ∃ A, γ.1 = complex (1 + N • A)}
  one_mem' := ⟨0, by rw [smul_zero, add_zero, map_one]; rfl⟩
  mul_mem' := fun ⟨A, a⟩ ⟨B, b⟩ => ⟨B + A * (1 + N • B), by
    rw [Matrix.SpecialLinearGroup.coe_mul, a, b, ← map_mul, add_mul, one_mul, smul_mul_assoc, smul_add, add_assoc]⟩
  inv_mem' {γ} := fun ⟨A, a⟩ => ⟨-(A * (1 + N • A).adjugate), by
    rw [Matrix.SpecialLinearGroup.coe_inv, a, ← RingHom.map_adjugate]; congr 1
    rw [smul_neg, eq_add_neg_iff_add_eq, ← smul_mul_assoc, ← one_add_mul, Matrix.mul_adjugate, det_complex.1 (a ▸ γ.2), one_smul]⟩

theorem det_eq_one (N3 : 3 ≤ N) {A : Matrix (Fin n) (Fin n) GaussianInt} (u : IsUnit (1 + N • A)) : (1 + N • A).det = 1 := by
  obtain ⟨k, e⟩ : ∃ k, (1 + N • A).det = 1 + k * N := ⟨_, by rw [← Nat.cast_smul_eq_nsmul GaussianInt, Matrix.det_one_add_smul, sq, ← mul_assoc, add_assoc, ← add_mul]⟩
  have := (Zsqrtd.norm_eq_one_iff' (by simp) _).2 (e ▸ (Matrix.isUnit_iff_isUnit_det _).1 u)
  simp [Zsqrtd.norm_def] at this
  have N3 : (3 : ℤ) ≤ N := by simpa
  have a : k.re * N ≤ 0 ∧ -2 ≤ k.re * N := by constructor <;> nlinarith only [this, mul_self_nonneg (k.im * N)]
  have a : k.re = 0 := by nlinarith only [a.1, a.2, N3]
  rw [e, show k = 0 from Zsqrtd.ext a (by simpa [a, show N ≠ 0 by omega] using this)]; simp

variable (n N) in
theorem count_congruence : ∃ C : ℕ, ∀ B ≥ (2 : ℝ), ∃ s : Finset (congruence n N), s.card ≤ B ^ C ∧ ∀ γ : congruence n N, (∀ i k, ‖γ.1.1 i k‖ ≤ B) → γ ∈ s := by
  classical
  refine (exists_net (Fin n × Fin n → ℂ)).imp fun C net B B2 => ?_
  obtain ⟨s, card, near⟩ := net B B2 (fun (γ : {γ : congruence n N // ∀ i k, ‖γ.1.1 i k‖ ≤ B}) a => γ.1.1.1 a.1 a.2)
    fun γ => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun _ => γ.2 ..
  refine ⟨s.image (·.1), by grw [Finset.card_image_le, card], fun γ le => ?_⟩
  obtain ⟨δ, m, l⟩ := near ⟨γ, le⟩
  refine Finset.mem_image.2 ⟨δ, m, Subtype.ext (Subtype.ext (Matrix.ext fun i k => ?_))⟩
  obtain ⟨A, a⟩ := γ.2
  obtain ⟨A', b⟩ := δ.1.2
  have l := ((norm_le_pi_norm _ (i, k)).trans l).trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  simp only [Pi.sub_apply, a, b, RingHom.mapMatrix_apply, Matrix.map_apply, ← map_sub] at l ⊢
  refine congrArg _ (sub_eq_zero.1 (by_contra fun z => l.not_ge ?_)).symm
  exact (Unit.one_le_atom (n := 1) (t := fun _ => _) fun e => z (congrFun e 0)).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => le_rfl)

namespace Labels

variable (L : Labels n P) {κ : L.Cell} {p : P}

def Lies (N : ℕ) (κ : L.Cell) (p : P) (x : Point n) : Prop := ∃ y, L.HasLabelModulo N κ p y ∧ ∃ c d : ℂ, ‖c * d‖ = 1 ∧ x = rescale c d y

variable {L} in
theorem Lies.same (z : N ≠ 0) (h : L.Lies N κ p x) (s : Same (congruence n N) x y) : L.Lies N κ p y := by
  obtain ⟨x, ⟨ν, lab, key⟩, a, b, e, rfl⟩ := h
  obtain ⟨γ, ⟨A, eq⟩, c, d, e', rfl⟩ := s
  obtain ⟨μ, lab, key'⟩ := L.rebase lab z ((Matrix.isUnit_iff_isUnit_det _).2 (det_complex.1 (eq ▸ γ.2) ▸ isUnit_one))
  exact ⟨_, ⟨μ, lab, key'.trans key⟩, c * a, d * b, by rw [mul_mul_mul_comm, norm_mul, e, e', one_mul], by rw [translate_eq, move_rescale, rescale_rescale', eq]⟩

variable {L} in
theorem Lies.unique (N3 : 3 ≤ N) (h : L.Lies N κ p x) (k : L.Lies N κ p y) : Same (congruence n N) x y := by
  obtain ⟨x, ⟨ν, lab, key⟩, a, b, e, rfl⟩ := h
  obtain ⟨y, ⟨μ, lab', key'⟩, a', b', e', rfl⟩ := k
  obtain ⟨A, u, c, d, c1, d1, rfl⟩ := L.unique lab lab' (by omega) (key.trans key'.symm)
  obtain ⟨a0, b0⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 (e ▸ one_ne_zero : ‖a * b‖ ≠ 0))
  refine ⟨⟨_, det_complex.2 (det_eq_one N3 u)⟩, ⟨A, rfl⟩, a' * c / a, b' * d / b, ?_, ?_⟩
  · rw [div_mul_div_comm, norm_div, e, mul_mul_mul_comm, norm_mul, e']; simp [c1, d1]
  simp only [translate_eq, move_rescale, rescale_rescale', div_mul_cancel₀ _ a0, div_mul_cancel₀ _ b0]

theorem exists_classes {M} (z : M ≠ 0) : ∃ s : Finset L.Cell, ∀ κ, ∃ ν ∈ s, L.key M κ = L.key M ν := by
  obtain ⟨C, lt⟩ := L.key_lt
  obtain ⟨s, -, fin, e⟩ := Set.exists_subset_image_finite_and (f := L.key M) (s := univ) (p := (range (L.key M) ⊆ ·)) |>.1
    ⟨_, image_univ.ge, (finite_Iio _).subset (range_subset_iff.2 (lt M z)), le_rfl⟩
  exact ⟨fin.toFinset, fun κ => (e ⟨κ, rfl⟩).imp fun _ h => ⟨fin.mem_toFinset.2 h.1, h.2.symm⟩⟩

theorem exists_rigid (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (det : detAt x ≠ 0) : ∃ O ∈ 𝓝 (invar x), ∀ {κ ν p y y'}, L.At κ p y → L.At ν p y' →
    invar y ∈ O → invar y' ∈ O → ∃ c d : ℂ, ‖c * d‖ = 1 ∧ y' = rescale c d y := by
  obtain ⟨R, R0, w⟩ := ((eventually_gt_atTop 0).and (eventually_within det hp)).exists
  refine ⟨_, eventually_saturate (exists_uAt hp hα).choose_spec ((w.near R0).and
    ((Continuous.tendsto (f := fun y : Point n => R * ‖y.1 - x.1‖) (by fun_prop) x).eventually_lt_const (u := 4⁻¹) (by simp))), fun {κ ν p y y'} a b m m' => ?_⟩
  obtain ⟨_, _, -, ⟨-, (inv : ∀ v, _ ≤ _ * ‖.of y.1 *ᵥ v‖), -⟩, (l : R * ‖y.1 - x.1‖ < _)⟩ := m y rfl
  obtain ⟨_, _, -, -, (l' : R * ‖y'.1 - x.1‖ < _)⟩ := m' y' rfl
  obtain ⟨C, lt⟩ := L.key_lt
  obtain ⟨γ, -, c, d, c1, d1, e⟩ := L.unique a b one_ne_zero (by have := lt 1 one_ne_zero; simp_all only [one_pow, Nat.lt_one_iff])
  refine ⟨c, d, by simp [c1, d1], ?_⟩
  rw [e, show γ = 0 from Matrix.ext fun a k => congrFun (f := (γ · k)) (g := 0) (by_contra fun ne => ?_) a, smul_zero, add_zero, map_one, move_one]
  have : ‖.of y.1 *ᵥ atomVec (γ · k)‖ ≤ ‖y'.1 - y.1‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => le_of_eq_of_le
    (congrArg norm (eq_sub_of_add_eq' (by simp only [e, rescale, move, one_mul, one_smul, map_add, map_one, mul_add, mul_one]; rfl)))
    ((norm_le_pi_norm _ k).trans (norm_le_pi_norm (y'.1 - y.1) i))
  have one := (Unit.one_le_atom ne).trans (inv _)
  grw [this, norm_sub_le_norm_sub_add_norm_sub _ x.1, norm_sub_rev x.1] at one; linarith

def Lifts (F : Fibre Y) (x : Point n) : Prop := ∀ M ≠ 0, ∃ M' ≠ 0, M ∣ M' ∧ ∃ O ∈ 𝓝 (invar x), ∀ (κ) (f : Invariants n → ℝ), ContDiff ℝ 2 f → f.support ⊆ O →
  ∃ φ ∈ F.coords, (∀ p y, L.HasLabelModulo M' κ p y → invar y ∈ O → φ p = f (invar y)) ∧ ∀ p, φ p ≠ 0 → ∃ y, L.HasLabelModulo M' κ p y ∧ f (invar y) ≠ 0

theorem eventually_lifts [NeZero n] : ∃ y₀ > 0, ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Fibre Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.z = L.z → F.H = H →
    ∀ x : Point n, x.2.1 ≠ 0 → detAt x ≠ 0 → ‖yAt x‖ ≤ y₀ → L.Lifts F x := by
  obtain ⟨y₀, y0, C, charts⟩ := L.exists_charts
  choose V cV _ B big _ chart using fun k : ℕ => charts (k + 2) (by simp)
  refine ⟨y₀, y0, (eventually_absorbs cV).mono fun H above Y F hY ez eH x hp det small M z => ?_⟩
  obtain ⟨k, w, le⟩ := ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).eventually
    ((eventually_within det hp).and (eventually_ge_atTop (M : ℝ)))).exists
  obtain ⟨M', z', dvd, chart⟩ := chart k x M w small z le
  obtain ⟨c, c0, above⟩ := above k
  obtain ⟨η, η0, near⟩ := Metric.eventually_nhds_iff.1 (ContinuousAt.eventually_lt (f := fun w : ℝ × Invariants n => ‖w.1⁻¹ • w.2 - invar x‖)
    (x₀ := (1, invar x)) (by fun_prop (disch := simp)) (continuousAt_const (y := (B k)⁻¹)) (by simpa using lt_of_lt_of_le (by positivity) (big k)))
  let χ : ContDiffBump (1 : ℝ) := ⟨min η 1 / 2, min η 1, by positivity, half_lt_self (by positivity)⟩
  have one : χ 1 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  refine ⟨M', z', dvd, _, inter_mem (Metric.ball_mem_nhds _ η0) (Metric.closedBall_mem_nhds _ (inv_pos.2 (lt_of_lt_of_le (by positivity) (big k)))), fun κ f s sub => ?_⟩
  obtain ⟨G, ch⟩ := chart κ
  refine ⟨_, coord_comp hY ch.le (fun A => ?_) (g := fun w => χ w.1 * f w.2) ((χ.contDiff.comp contDiff_fst).mul (s.comp contDiff_snd)),
    fun p y on m => by simp only [ch.near on (mem_closedBall_iff_norm.1 m.2), one, one_mul], fun p ne => ?_⟩
  · obtain ⟨a, a0, bound⟩ := A.bound
    obtain ⟨d₁, d₂⟩ := (ch.mono above).dom (a⁻¹ • A) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => show ‖a⁻¹ • A w‖ ≤ _ by
      grw [norm_smul_of_nonneg (inv_pos.2 a0).le, bound, inv_mul_cancel_left₀ a0.ne', one_mul])
    rw [← ez, ← eH] at d₁ d₂
    convert (Fibre.Coord.smul (f := fun p => (a⁻¹ • A) (G p)) ⟨⟨_, le_max_left 0 _, fun p => le_max_of_le_right ((a⁻¹ • A).le_opNorm_of_le (ch.le p))⟩,
      ⟨c, c0.le, (hY _).2 d₁.1, (hY _).2 d₁.2⟩, ⟨c, c0.le, (hY _).2 d₂.1, (hY _).2 d₂.2⟩⟩ a) using 2
    exact (mul_inv_cancel_left₀ a0.ne' _).symm
  have r := lt_min_iff.1 (Metric.mem_ball.1 (χ.support_eq.le (left_ne_zero_of_mul ne)))
  obtain ⟨y, on, t, e⟩ := (ch.far p).resolve_left fun e => absurd r.2 (by simp [e])
  have t0 : t ≠ 0 := fun z => absurd r.2 (by simp [e, z])
  have := ch.near on (le_of_eq_of_le (by simp [e, t0]) (@near (G p) (max_lt r.1 (sub (right_ne_zero_of_mul ne)).1)).le)
  exact ⟨y, on, by simpa only [this] using right_ne_zero_of_mul ne⟩

variable {L}

theorem exists_bump_in {v : Invariants n} {O} (o : O ∈ 𝓝 v) : ∃ χ : ContDiffBump v, tsupport χ ⊆ O :=
  let ⟨r, p, s⟩ := Metric.nhds_basis_closedBall.mem_iff.1 o; ⟨⟨r / 2, r, half_pos p, half_lt_self p⟩, (ContDiffBump.tsupport_eq _).trans_subset s⟩

theorem Loc.cover (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (lifts : L.Lifts F x) (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (det : detAt x ≠ 0) {c : ℝ} {u : P → Point n → ℝ} (ph : ∀ p, IsUnitScalingInvariant (u p))
    (loc : L.Loc x fun p y => c * F.H p + u p y) : F.Over (L.Lies N κ) x c u := by
  classical
  obtain ⟨M, z, O₁, o₁, loc⟩ := loc
  obtain ⟨M', z', dvd, O₂, o₂, lifts⟩ := lifts M z
  obtain ⟨O₃, o₃, rigid⟩ := L.exists_rigid hp hα det
  obtain ⟨χ, sub⟩ := exists_bump_in (inter_mem o₁ (inter_mem o₂ o₃))
  replace sub := (subset_tsupport χ).trans sub
  choose φ mem val far using fun κ => lifts κ χ χ.contDiff fun _ m => (sub m).2.1
  obtain ⟨s, classes⟩ := L.exists_classes z'
  refine ⟨{y | χ (invar y) = 1}, (contDiff_invar (k := 0)).continuous.tendsto x χ.eventuallyEq_one, s.image (F.z * φ ·), ?_, Finset.forall_mem_image.2 fun ν _ =>
    ⟨(Fibre.Coord.one (mem ν)).choose_spec.2.div, ?_⟩⟩
  · rintro p _ (one : _ = _) ⟨y, ⟨μ, lab, -⟩, a, b, e, rfl⟩
    rw [phase_invariant_invar a b e] at one
    obtain ⟨ν, m, key⟩ := classes μ
    exact ⟨_, Finset.mem_image_of_mem _ m, by rw [Pi.mul_apply, val ν p y ⟨μ, lab, key⟩ (sub (one.trans_ne one_ne_zero)).2.1, one, mul_one]⟩
  obtain ⟨v, cv, ev⟩ := loc ν
  refine ⟨v, (hY _).2 cv, ?_⟩
  rintro p _ (one : _ = _) ⟨y, ⟨μ, lab, -⟩, a, b, e, rfl⟩ pos
  rw [phase_invariant_invar a b e] at one
  obtain ⟨y', on, ne⟩ := far ν p (right_ne_zero_of_mul pos.ne')
  obtain ⟨a', b', e', eq⟩ := rigid lab on.choose_spec.1 (sub (one.trans_ne one_ne_zero)).2.2 (sub ne).2.2
  simp only [ev p y' (on.mono dvd z') (sub ne).1, eq, ph p a b e, ph p a' b' e']

theorem exists_coord (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (N3 : 3 ≤ N) (h : Fn n) (inv : ∀ γ ∈ congruence n N, ∀ x, h.1 (Norm.translate γ.1 x) = h.1 x)
    {K} (compact : IsCompact K) (good : ∀ x ∈ K, x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ L.Lifts F x) (supp : ∀ x, h.1 x ≠ 0 → ∃ y ∈ K, Same (congruence n N) x y) :
    ∃ f ∈ F.coords, (∀ p x, L.Lies N κ p x → f p = h.1 x) ∧ ∀ p, f p ≠ 0 → ∃ x, L.Lies N κ p x := by
  have same {p x y} (a : L.Lies N κ p x) (b : L.Lies N κ p y) : h.1 y = h.1 x := by
    obtain ⟨γ, m, c, d, e, rfl⟩ := a.unique N3 b
    rw [h.2.2 c d e, inv γ m]
  let Good (A : Set P) := ∃ S ∈ F.coords, ∃ T ∈ F.coords, 0 ≤ S ∧ (∀ p x, L.Lies N κ p x → T p = S p * h.1 x) ∧ (∀ p, T p ≠ 0 → ∃ x, L.Lies N κ p x) ∧ ∀ p ∈ A, 1 ≤ S p
  have empty : Good ∅ := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  have mono {A B} (l : A ⊆ B) : Good B → Good A := fun ⟨S, s, T, t, a, b, c, d⟩ => ⟨S, s, T, t, a, b, c, fun p m => d p (l m)⟩
  have union {A B} : Good A → Good B → Good (A ∪ B) := fun ⟨S, s, T, t, a, b, c, d⟩ ⟨S', s', T', t', a', b', c', d'⟩ =>
    ⟨_, add_mem s s', _, add_mem t t', add_nonneg a a', fun p x l => by simp [b p x l, b' p x l, add_mul],
      fun p z => if e : T p = 0 then c' p (by simpa [e] using z) else c p e,
      fun p m => m.elim (fun m => le_add_of_le_of_nonneg (d p m) (a' p)) fun m => le_add_of_nonneg_of_le (a p) (d' p m)⟩
  obtain ⟨S, s, T, t, -, eq, far, one⟩ : Good {p | ∃ x ∈ K, L.Lies N κ p x} := by
    refine compact.induction_on (p := fun K => Good {p | ∃ x ∈ K, L.Lies N κ p x}) (by simpa) (fun _ _ l => mono fun _ => Exists.imp fun _ => .imp_left (@l _))
      (fun _ _ a b => mono (fun p ⟨x, m, l⟩ => m.imp (⟨x, ·, l⟩) (⟨x, ·, l⟩)) (union a b)) fun x m => ?_
    obtain ⟨hp, hα, lifts⟩ := good x m
    obtain ⟨M, z, dvd, O, o, lifts⟩ := lifts N (by omega)
    obtain ⟨a, ne⟩ := exists_uAt hp hα
    obtain ⟨χ, sub⟩ := exists_bump_in (inter_mem o (eventually_pos ne))
    have sub' := (subset_tsupport χ).trans sub
    have cell (ν) : Good {p | L.key N ν = L.key N κ ∧ ∃ y, χ (invar y) = 1 ∧ L.HasLabelModulo M ν p y} := by
      by_cases key : L.key N ν = L.key N κ; swap
      · simpa [key]
      have lies {p y} (on : L.HasLabelModulo M ν p y) : L.Lies N κ p y := ⟨y, (on.mono dvd z).imp fun _ => .imp_right (·.trans key), 1, 1, by simp⟩
      obtain ⟨S, s, vS, fS⟩ := lifts ν χ χ.contDiff fun _ m => (sub' m).1
      obtain ⟨T, t, vT, fT⟩ := lifts ν (fun v => χ v * h.1 (sect a v)) (contDiff_iff_contDiffAt.2 fun v => by
        by_cases m : v ∈ tsupport χ
        · exact χ.contDiffAt.mul ((h.2.1.of_le (by norm_cast)).contDiffAt.comp v (contDiffAt_sect (sub m).2))
        exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun _ e => mul_eq_zero_of_left e _))
        fun _ m => (sub' (left_ne_zero_of_mul m)).1
      have two (p) : S p = 0 ∧ T p = 0 ∨ ∃ y, L.HasLabelModulo M ν p y ∧ χ (invar y) ≠ 0 := or_iff_not_imp_left.2 fun no =>
        (not_and_or.1 no).elim (fS p) fun z => (fT p z).imp fun _ => .imp_right left_ne_zero_of_mul
      refine ⟨S, s, T, t, fun p => ?_, fun p x l => ?_, fun p z => (fT p z).imp fun _ => (lies ·.1),
        fun p ⟨_, y, one, on⟩ => ((vS p y on (sub' (one.trans_ne one_ne_zero)).1).trans one).ge⟩ <;> obtain e | ⟨y, on, m⟩ := two p
      · exact e.1.ge
      · exact χ.nonneg.trans (vS p y on (sub' m).1).ge
      · simp [e]
      obtain ⟨c, d, one, e⟩ := exists_sect (invar_pos.1 (sub' m).2)
      rw [vS p y on (sub' m).1, vT p y on (sub' m).1, e, h.2.2 c d one, same l (lies on)]
    obtain ⟨s, classes⟩ := L.exists_classes z
    refine ⟨{y | χ (invar y) = 1}, nhdsWithin_le_nhds ((contDiff_invar (k := 0)).continuous.tendsto x χ.eventuallyEq_one),
      mono ?_ (s.sup_induction (p := Good) empty (fun _ a _ => union a) fun ν _ => cell ν)⟩
    rintro p ⟨_, (one : _ = _), y, ⟨μ, lab, key⟩, a, b, e, rfl⟩
    obtain ⟨ν, m, key'⟩ := classes μ
    exact Finset.le_sup (α := Set P) m ⟨(L.key_dvd dvd z key').symm.trans key, y, phase_invariant_invar a b e y ▸ one, μ, lab, key'⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩
  obtain ⟨B, -, le⟩ := Fibre.Coord.bdd s
  refine ⟨_, mul_mem t (coord_comp hY le (fun A => ?_) (g := fun s => s / (s ^ 2 + χ s)) (contDiff_id.div ((contDiff_id.pow 2).add χ.contDiff) fun s => ?_)),
    fun p x l => ?_, fun p z => far p (left_ne_zero_of_mul z)⟩
  · convert Fibre.Coord.smul s (A 1) using 2; simpa [mul_comm] using A.map_smul _ 1
  · obtain rfl | z := eq_or_ne s 0
    exacts [by simp [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)], (add_pos_of_pos_of_nonneg (sq_pos_iff.2 z) χ.nonneg).ne']
  by_cases z : h.1 x = 0
  · simp [eq p x l, z]
  have one := one p ((supp x z).imp fun _ => .imp_right (l.same (by omega)))
  simp only [Pi.mul_apply, eq p x l, χ.zero_of_le_dist (x := S p) (by simpa [χ] using one.trans (le_abs_self _)), add_zero]; field_simp

end Labels

end FormsAsCovers.Infinity.Polar
