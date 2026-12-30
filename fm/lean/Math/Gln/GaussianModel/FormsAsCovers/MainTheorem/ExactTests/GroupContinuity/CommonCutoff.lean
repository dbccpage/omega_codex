import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.PatchWeights

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X)
variable {P : Type} [Divisors P] {z W D E F G G' e w : P → ℝ} {t t' : Term P} {m : ℕ} {ε η : ℝ}

def Narrow (W F u : P → ℝ) (ε : ℝ) : Prop := ∀ ⦃p q⦄, 0 < F p → 0 < F q → |u p / W p - u q / W q| < ε

theorem exists_grid {ι : Type} [Fintype ι] (u : ι → P → ℝ) (dW : W ∈ (whole P).Div) (du : ∀ i, u i ∈ (whole P).Div) (le : ∀ i p, 0 < W p → |u i p| ≤ W p) (pε : 0 < ε) :
    ∃ (J : Type) (_ : Fintype J) (F : J → P → ℝ), (∀ j, F j ∈ (whole P).Div ∧ ∀ i, Narrow W (F j) (u i) ε) ∧ ∀ p, 0 < W p → ∃ j, W p ≤ F j p := by
  classical
  obtain ⟨s, -, fin, cover⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (show 0 < ε / 4 by positivity)
  have := fin.fintype
  let f (c : ι → s) (i : Option ι) : P → ℝ := i.elim W fun i => (2 : ℝ) • W - (4 / ε) • ((u i - (c i).1 • W) ⊔ -(u i - (c i).1 • W))
  have eq c i {p} (q : 0 < W p) : f c (some i) p = (2 - |u i p / W p - c i| / (ε / 4)) * W p := by
    show 2 * W p - 4 / ε * |u i p - c i * W p| = _
    rw [div_sub' q.ne', abs_div, abs_of_pos q]; field_simp
  refine ⟨ι → s, inferInstance, fun c => Finset.univ.inf' Finset.univ_nonempty (f c), fun c => ⟨Finset.inf'_induction (p := (· ∈ (whole P).Div)) _ _ (fun _ a _ b => Space.inf_div a b)
    (by rintro (_ | i) - <;> dsimp [f] <;> divisor), fun i p q a b => ?_⟩, fun p q => ?_⟩
  · simp only [Finset.inf'_apply, Finset.lt_inf'_iff] at a b
    have near {p} (a : ∀ i ∈ Finset.univ, 0 < f c i p) := (div_lt_iff₀ (by positivity)).1 (sub_pos.1 (pos_of_mul_pos_left (eq c i (a none (by simp)) ▸ a i (by simp)) (a none (by simp)).le))
    linarith [near a, near b, dist_triangle_right (u i p / W p) (u i q / W q) (c i), Real.dist_eq (u i p / W p) (c i), Real.dist_eq (u i q / W q) (c i), Real.dist_eq (u i p / W p) (u i q / W q)]
  choose c mem near using fun i => Set.mem_iUnion₂.1 (cover (a := u i p / W p) (abs_le.1 (by rw [abs_div, abs_of_pos q, div_le_one q]; exact le i p q)))
  simp only [Finset.inf'_apply, Finset.le_inf'_iff]
  refine ⟨fun i => ⟨c i, mem i⟩, Option.rec (fun _ => le_rfl) fun i _ => ?_⟩
  rw [eq _ i q]; exact le_mul_of_one_le_left q.le (by linarith [(div_lt_one (by positivity)).2 (show |u i p / W p - c i| < ε / 4 from near i)])

variable (z W) in
def Thaws (κ : TheoryConstantsCost) (e w E H : P → ℝ) : Prop := ∀ {F c ε}, F ∈ (whole P).Div → 0 < ε → (∀ p, 0 < F p → F p ≤ 64 * e p ∧ |w p - c| ≤ ε) → ∀ᶠ T in (whole P).rich, ∀ k : ℕ,
  Rules T κ.C κ.K → T.Dom 1 z → T.Dom (k + 1) H → ∀ᶠ l : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ {b χ M}, T.IsTest (fun _ => True) b χ → T.LiesOn (F ⊓ (W - (l : ℝ) • z)) M →
    |T.op (X (w * E)) χ M - c * T.op (X E) χ M| ≤ ε * ((k + 1) * b * (T.mass M + Near.slope T δ M z))

theorem exists_freezes (κ) (band : IsBand (whole P) z W) (h : NearWeighs (whole P) z W e w E) (dE : E ∈ (whole P).Div) (dw : w * E ∈ (whole P).Div) (pE : 0 ≤ E) :
    ∃ H ∈ (whole P).Div, Thaws z W κ e w E H := by
  obtain ⟨⟨H, dH, weighs⟩, A, pA, tame⟩ := And.intro h (exists_tame κ.C κ.K)
  refine ⟨A • H, by divisor, fun {F c ε} dF pε on => eventually_countable_forall.2 fun k => ?_⟩
  let σ (t : ℝ) := max (min (ε⁻¹ * (t - c)) 1) (-1)
  have one t : |σ t| ≤ 1 := abs_le.2 ⟨le_max_right .., max_le (min_le_right ..) (by simp)⟩
  have lip : LocallyLipschitz σ := ((ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)).min_const 1).max_const _
  have dv : σ ∘ w * E ∈ (whole P).Div := by
    convert (show ε⁻¹ • (w * E - c • E) ⊓ E ⊔ -E ∈ (whole P).Div by divisor) using 1
    ext p; dsimp [σ]; rw [max_mul_of_nonneg _ _ (pE p), min_mul_of_nonneg _ _ (pE p)]; ring_nf
  obtain ⟨r, pr, er⟩ : ∃ r > 0, r = A / (k + 1) := ⟨_, by positivity, rfl⟩
  have near {σ : ℝ → ℝ} (lip : LocallyLipschitz σ) (one : ∀ t, |σ t| ≤ 1) : NearConvex (whole P) z W {p | 0 < F p} (r • H + r • (σ ∘ w * E)) :=
    ((weighs (.mk σ lip) one).smul band.nonneg pr.le).congr fun p (q : 0 < F p) => ⟨show 0 < e p by linarith [(on p q).1], (mul_add ..).symm⟩
  filter_upwards [tame band dF (Submodule.smul_mem _ r dH) (Submodule.smul_mem _ r dv) (near lip one) (by convert near lip.neg (by simpa using one) using 1; ext; simp [sub_eq_add_neg]),
    ((Times.of (Θ := 1) dw).sub ((Times.of dE).smul c)).op_eq ((Times.of (Submodule.smul_mem _ r dv)).smul (ε / r)) dF fun p q => by
      have := abs_le.1 (show |ε⁻¹ * (w p - c)| ≤ 1 by grw [abs_mul, (on p q).2, abs_of_pos (by positivity), inv_mul_le_one])
      dsimp [σ]; rw [min_eq_left this.2, max_eq_left this.1]; field_simp] with T tame eq rules dz dom
  refine Eventually.mono (tame rules dz (by rw [er, div_eq_inv_mul, mul_smul]; exact (dom.smul (abs_of_pos (by positivity)).le).mono inv_mul_le_one) A pA) fun l h => h.mono fun δ h b χ M t on => ?_
  have := eq t (on.mono fun _ _ => min_le_left ..)
  simp only [mul_one, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  grw [this, abs_mul, show |T.op (X (r • (σ ∘ w * E))) χ M| ≤ b * (A * T.mass M + A * Near.slope T δ M z) by rw [op_apply, MvPolynomial.aeval_X]; exact h b χ M t on, abs_of_pos (by positivity), er]; apply le_of_eq; field_simp

namespace Term
variable (t W D)

def inner : P → ℝ := D ⊓ ((t.e - (4⁻¹ : ℝ) • (W ⊔ 0)) ⊔ 0)

def gauge : Bool → P → ℝ
  | false => t.e ⊓ W
  | true => (16 : ℝ) • t.first ((16⁻¹ : ℝ) • (W ⊔ 0))

variable {t W D}

theorem IsValid.gauge (v : t.IsValid m) (dW : W ∈ (whole P).Div) (one : ∀ p, |t.f p| ≤ 1) : ∀ b, t.gauge W b ∈ (whole P).Div ∧ ∀ p, 0 < W p → |t.gauge W b p| ≤ W p
  | false => ⟨inf_div v.3.1 dW, fun p q => (abs_of_nonneg (le_min (v.1 p) q.le)).trans_le (min_le_right ..)⟩
  | true => have pos : 0 ≤ (16⁻¹ : ℝ) • (W ⊔ 0) := smul_nonneg (by simp) le_sup_right
    ⟨Submodule.smul_mem _ _ (v.first (by divisor) pos), fun p q => by grw [Term.gauge, Pi.smul_apply, smul_eq_mul, abs_mul, v.abs_first one pos, min_le_left]; simp [q.le]⟩

end Term

set_option maxHeartbeats 800000 in
theorem eventually_piece {κ H H'} (v : t.IsValid m) (v' : t'.IsValid m) (dW : W ∈ (whole P).Div) (dD : D ∈ (whole P).Div) (dF : F ∈ (whole P).Div) (pD : 0 ≤ D) (pη : 0 ≤ η) (pε : ε ∈ Set.Ioc 0 64⁻¹)
    (one : ∀ p, |t.f p| ≤ 1 ∧ |t'.f p| ≤ 1) (on : ∀ p, 0 < F p → F p ≤ W p ∧ 2 * D p ≤ W p ∧ (t.f p ≠ 0 ∨ t'.f p ≠ 0 → |t.e p - t'.e p| ≤ W p / 8))
    (weight : ∀ p, 0 < t.e p → 0 < t'.e p → |t.f p - t'.f p| ≤ η) (narrow : ∀ b, Narrow W F (t.gauge W b) ε ∧ Narrow W F (t'.gauge W b) ε)
    (f : Thaws z W κ t.e t.f (t.inner W D ⊓ t.e) H) (f' : Thaws z W κ t'.e t'.f (t.inner W D ⊓ t'.e) H') :
    ∀ᶠ T in (whole P).rich, ∀ k : ℕ, Rules T κ.C κ.K → T.Dom 1 z → T.Dom (k + 1) H → T.Dom (k + 1) H' → ∀ᶠ l : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ {b B s χ χ' M},
      T.IsTest (fun _ => True) b χ → T.IsTest (fun _ => True) b χ' → T.LiesOn (F ⊓ (W - (l : ℝ) • z)) M → 0 ≤ s → |T.op (X D) χ M| ≤ B →
      ((∀ p, 0 < F p → t.f p ≠ 0 ∧ W p / 16 ≤ min (t.e p) (W p - t.e p)) → |T.op (X (t.inner W D)) χ M| ≤ B) →
      ((∀ p, 0 < F p → t'.f p ≠ 0 ∧ W p / 16 ≤ min (t'.e p) (W p - t'.e p)) → |T.op (X (t.inner W D)) χ' M| ≤ B) →
      ((∀ p, 0 < F p → F p / 16 ≤ min (t.e p) (t'.e p)) → |T.op (X (t.inner W D)) χ M - T.op (X (t.inner W D)) χ' M| ≤ s) →
      |T.op (X (t.first (t.inner W D))) χ M - T.op (X (t'.first (t.inner W D))) χ' M| ≤ η * B + s + 4 * ε * ((k + 1) * b * (T.mass M + Near.slope T δ M z)) := by
  obtain ⟨pε, small⟩ := pε
  have dE : t.inner W D ∈ (whole P).Div := by have := v.3.1; unfold Term.inner; divisor
  have pE : 0 ≤ t.inner W D := le_inf pD le_sup_right
  have pW {p} (q : 0 < F p) := q.trans_le (on p q).1
  have same {u v} (du : u ∈ (whole P).Div) (dv : v ∈ (whole P).Div) (c : ℝ) : ∀ᶠ T in (whole P).rich, (∀ p, 0 < F p → u p = c * v p) →
      ∀ {b χ M A}, T.IsTest (fun _ => True) b χ → T.LiesOn (F ⊓ A) M → T.op (X u) χ M = c * T.op (X v) χ M := eventually_imp_distrib_left.2 fun e =>
    ((Times.of (Θ := 1) du).op_eq ((Times.of dv).smul c) dF e).mono fun T h _ _ _ _ t on => by simpa using h t (on.mono fun _ _ => min_le_left ..)
  have tube {t : Term P} (n : Narrow W F (t.gauge W false) ε) {p q} (a : 0 < F p) (b : 0 < F q) (c : ℝ) (one : c ≤ 1) (le : c * W q ≤ t.e q) : (c - 64⁻¹) * W p ≤ t.e p := by
    have x : c ≤ t.gauge W false q / W q := (le_div_iff₀ (pW b)).2 (le_min le (mul_le_of_le_one_left (pW b).le one))
    exact ((le_div_iff₀ (pW a)).1 (show _ ≤ t.gauge W false p / W p by linarith [(abs_lt.1 (n a b)).1])).trans (min_le_left ..)
  have value {t : Term P} {p} (a : 0 < F p) (le : t.f p ≠ 0 → W p / 16 ≤ t.e p) : t.gauge W true p / W p = t.f p := by
    have := pW a
    by_cases z : t.f p = 0 <;> dsimp [Term.gauge, Term.first]
    · simp [z]
    rw [max_eq_left this.le, min_eq_left (by linarith [le z])]; field_simp
  have zero {t' : Term P} {H} (v : t'.IsValid m) (f : Thaws z W κ t'.e t'.f (t.inner W D ⊓ t'.e) H)
      (h : (∀ p, 0 < F p → t'.first (t.inner W D) p = 0) ∨ ∀ p, 0 < F p → F p ≤ 64 * t'.e p ∧ |t'.f p - 0| ≤ 2 * ε) :
      ∀ᶠ T in (whole P).rich, ∀ k : ℕ, Rules T κ.C κ.K → T.Dom 1 z → T.Dom (k + 1) H → ∀ᶠ l : ℕ in atTop, ∀ᶠ δ in 𝓝[>] 0, ∀ {b χ M}, T.IsTest (fun _ => True) b χ →
        T.LiesOn (F ⊓ (W - (l : ℝ) • z)) M → |T.op (X (t'.first (t.inner W D))) χ M| ≤ 2 * ε * ((k + 1) * b * (T.mass M + Near.slope T δ M z)) := h.elim
    (fun z => (same (v.first dE pE) dD 0).mono fun T h k _ _ _ => .of_forall fun _ => .of_forall fun δ b χ M t on => by
      have := t.2; grw [h (by simpa) t on, ← slope_nonneg, ← T.mass_nonneg M]; simp)
    fun h => by simpa only [zero_mul, sub_zero] using! f dF (by positivity) h
  have easy x y := ((zero v f x).and (zero v' f' y)).mono fun T h (k : ℕ) r z a b => ((h.1 k r z a).and (h.2 k r z b)).mono fun _ h => h.1.and h.2
  have sum {x y B s a : ℝ} (u : |x| ≤ 2 * ε * a) (v : |y| ≤ 2 * ε * a) (ps : 0 ≤ s) {c} (pB : |c| ≤ B) : |x - y| ≤ η * B + s + 4 * ε * a := by
    linarith [abs_sub x y, mul_nonneg pη ((abs_nonneg c).trans pB)]
  by_cases! out : ∀ p, 0 < F p → t.e p ≤ 4⁻¹ * W p
  · have null {t' : Term P} (v : t'.IsValid m) p (q : 0 < F p) : t'.first (t.inner W D) p = 0 := by
      simp [Term.first, Term.inner, (pW q).le, out p q, show 0 ≤ D p from pD p, show 0 ≤ t'.e p from v.1 p]
    exact (easy (.inl (null v)) (.inl (null v'))).mono fun T h k r z a b => (h k r z a b).mono fun _ h => h.mono fun _ h _ _ _ _ _ _ t t' on ps le _ _ _ => sum (h.1 t on) (h.2 t' on) ps le
  obtain ⟨o, po, lt⟩ := out
  have inside {p} (q : 0 < F p) := tube (narrow _).1 q po _ (by norm_num) lt.le
  have both {p} (q : 0 < F p) (ne : t.f p ≠ 0 ∨ t'.f p ≠ 0) : W p / 16 ≤ t'.e p := by linarith [inside q, pW q, (abs_le.1 ((on p q).2.2 ne)).2]
  have n₁ {p} (q : 0 < F p) : |t.f p - t.f o| < ε := by
    simpa only [value q fun _ => (by linarith [inside q, pW q] : W p / 16 ≤ t.e p), value po fun _ => (by linarith [pW po] : W o / 16 ≤ t.e o)] using (narrow true).1 q po
  have n₂ {p} (q : 0 < F p) : |t'.f p - t'.f o| < ε := by simpa only [value q (both q <| .inr ·), value po (both po <| .inr ·)] using (narrow true).2 q po
  have deep {p} (q : 0 < F p) : F p ≤ 64 * t.e p := by linarith [inside q, (on p q).1]
  by_cases! tiny : |t.f o| ≤ ε ∧ |t'.f o| ≤ ε
  · refine (easy (.inr fun p q => ⟨deep q, by linarith [abs_sub_le (t.f p) (t.f o) 0, n₁ q, (sub_zero (t.f o)).symm ▸ tiny.1]⟩) ?_).mono fun T h k r z a b =>
      (h k r z a b).mono fun _ h => h.mono fun _ h _ _ _ _ _ _ t t' on ps le _ _ _ => sum (h.1 t on) (h.2 t' on) ps le
    by_cases! z : ∀ p, 0 < F p → t'.f p = 0
    · exact .inl fun p q => by simp [Term.first, z p q]
    obtain ⟨u, pu, ne⟩ := z
    exact .inr fun p q => ⟨by linarith [tube (narrow _).2 q pu 16⁻¹ (by norm_num) (by linarith [both pu (.inr ne)]), (on p q).1],
      by linarith [abs_sub_le (t'.f p) (t'.f o) 0, n₂ q, (sub_zero (t'.f o)).symm ▸ tiny.2]⟩
  have alive : (∀ p, 0 < F p → t.f p ≠ 0) ∨ ∀ p, 0 < F p → t'.f p ≠ 0 := (lt_or_ge ε _).imp (fun lt p q z => lt.not_gt (by simpa [z] using n₁ q))
    fun le p q z => (tiny le).not_gt (by simpa [z] using n₂ q)
  have ne {p} (q : 0 < F p) := alive.imp (· p q) (· p q)
  have close {p} (q : 0 < F p) := abs_le.1 ((on p q).2.2 (ne q))
  filter_upwards [f dF pε fun p q => ⟨deep q, (n₁ q).le⟩, f' dF pε fun p q => ⟨by linarith [both q (ne q), (on p q).1], (n₂ q).le⟩, same (Space.inf_div dE v.3.1) dE 1,
    same (Space.inf_div dE v'.3.1) dE 1, same dE dD 1] with T x y e₁ e₂ e₃ k r z a b
  refine ((x k r z a).and (y k r z b)).mono fun l h => (h.1.and h.2).mono fun δ ⟨x, y⟩ b B s χ χ' M test test' lies ps core edge edge' form => ?_
  have below {e : ℝ} {p} (q : 0 < F p) (pe : 0 ≤ e) (le : t.e p - 4⁻¹ * W p ≤ e) : min (t.inner W D p) e = 1 * t.inner W D p :=
    (min_eq_left (min_le_of_right_le (max_le (by simpa [(pW q).le] using le) pe))).trans (one_mul _).symm
  replace x := x test lies; replace y := y test' lies
  rw [e₁ (fun p q => below q (v.1 p) (by linarith [pW q])) test lies, one_mul] at x
  rw [e₂ (fun p q => below q (v'.1 p) (by linarith [pW q, (close q).2])) test' lies, one_mul] at y
  replace form := form fun p q => le_min (by linarith [inside q, (on p q).1]) (by linarith [both q (ne q), (on p q).1])
  replace weight := weight o (by linarith [pW po]) (by linarith [pW po, both po (ne po)])
  have bound : |T.op (X (t.inner W D)) χ M| ≤ B ∨ |T.op (X (t.inner W D)) χ' M| ≤ B := by
    by_cases! all : ∀ p, 0 < F p → t.e p ≤ 13 / 16 * W p
    · exact alive.imp (fun h => edge fun p q => ⟨h p q, le_min (by linarith [inside q, pW q]) (by linarith [all p q, pW q])⟩)
        fun h => edge' fun p q => ⟨h p q, le_min (both q (ne q)) (by linarith [all p q, (close q).1])⟩
    obtain ⟨u, pu, lt⟩ := all
    rw [e₃ (fun p q => (min_eq_left (le_max_of_le_left (by
      dsimp; rw [max_eq_left (pW q).le]; linarith [tube (narrow _).1 q pu _ (by norm_num) lt.le, pW q, (on p q).2.1]))).trans (one_mul _).symm) test lies, one_mul]
    exact .inl core
  have main : |t.f o * T.op (X (t.inner W D)) χ M - t'.f o * T.op (X (t.inner W D)) χ' M| ≤ η * B + 1 * s := bound.elim
    (fun le => le_of_eq_of_le (congrArg _ (by ring)) (norm_add_le_of_le (norm_mul_le_of_le (α := ℝ) weight le) (norm_mul_le_of_le (α := ℝ) (one o).2 form)))
    fun le => le_of_eq_of_le (congrArg _ (by ring)) (norm_add_le_of_le (norm_mul_le_of_le (α := ℝ) weight le) (norm_mul_le_of_le (α := ℝ) (one o).1 form))
  rw [abs_le] at x y main ⊢; unfold Term.first; constructor <;> linarith

end FormsAsCovers.Summit.Exact
