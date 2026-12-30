import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.DeepNorm

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True (wider Sound Pointwise Level)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P Y : Type} {κ : TheoryConstantsCost} {m q I : ℕ} {z V W : P → ℝ} {σ : Y → P × ℝ} {C : Y → ℝ} {T : Sheaves Y} {ζ : Class P} {t : ℕ → Term P} {l : ℕ → ℕ}

theorem normLocal_of_one {θ a b} (h : ∀ {c χ M}, T.IsTest (fun _ => True) 1 χ → T.IsTest (T.LiesOn C) c χ → T.LiesOn C M → |T.op θ χ M| ≤ (a * c + b) * T.mass M) (pa : 0 ≤ a) :
    NormLocal T C θ a b := fun c c' χ M t n on => by
  obtain rfl | p := t.nonneg.eq_or_lt
  · simpa [show χ = 0 from funext fun M => by simpa using t.le (M := M) trivial] using mul_nonneg (mul_nonneg pa n.2) (T.mass_nonneg M)
  have := h ((t.smul c'⁻¹).of_le (by simp [abs_of_pos p, p.ne'])) (n.smul c'⁻¹) on
  rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀ p] at this
  exact this.trans_eq (by field_simp)

theorem abs_op_sum {c a : ℕ → ℝ} {θ : ℕ → Tests.Poly Y} {χ M} (h : ∀ i ∈ range I, c i ≠ 0 → |T.op (θ i) χ M| ≤ a i) : |T.op (∑ i ∈ range I, c i • θ i) χ M| ≤ ∑ i ∈ range I, |c i| * a i := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i m => by by_cases z : c i = 0 <;> [simp [z]; grw [abs_mul, h i m z]])

variable [Divisors P] [Divisors Y] {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)}

def Class.rest (ζ : Class P) (t : ℕ → Term P) (I : ℕ) : Class P := ζ + (-1 : ℝ) • ⟨fun _ => (Multiset.range I).map t⟩

variable (κ m q z V W ζ t l F Z τ Z' V' π) in
structure Stock : Prop where
  frames : Frames κ F Z τ z V W Z'
  sound : Sound q (wider F) Z τ V' (W ∘ down) (point (V ∘ down) coord) π κ.K
  pointwise : ∃ Φ, Pointwise m (wider F) Z τ V' (W ∘ down) π Φ
  built : ∃ Good : Norm.Term (wider F) (m + 1) → Prop, True.IsBuilt Good Z (W ∘ down) (point (V ∘ down) coord) π ((ζ.pull down).poly (point (V ∘ down) coord))
  mem (j) : (ζ.pull down).poly (point (V ∘ down) coord) j ∈ F.polys
  valid : ζ.IsValid (m + 1)
  terms (i) : (t i).IsValid (m + 1) ∧ patch π i = (t i).pull down
  good (i) : IsPatch (frames.data sound) π (m + 1) i
  fine (i) : IsFine (frames.data sound) π (point (V ∘ down) coord) i
  late (j) : j ≤ l j
  linear : (ζ.pull down).IsLinear F.z (W ∘ down) l
  tail : ∀ ε > 0, ∀ᶠ I in atTop, ∀ᶠ T in F.theories, ∀ r, IsLong F τ (W ∘ down) (point (V ∘ down) coord) (fun _ : Unit => Z.1) κ.K T r →
    ∀ᶠ j in atTop, NormOn T (T.LiesOn (W ∘ down - (l j : ℝ) • F.z)) ((ζ.pull down).poly (point (V ∘ down) coord) j - π.upto (point (V ∘ down) coord) I) (ε * r)

namespace Stock
variable (h : Stock κ m q z V W ζ t l F Z τ Z' V' π) (s : Pulls σ)
include h

theorem div : point (V ∘ Prod.fst) Prod.snd ∈ (whole (P × ℝ)).Div := point_div (Pulls.fst.div (div_of_concave h.frames.concave)) True.unit_snd

theorem inside {k : ℕ} {p c} (pos : 0 < c) (le : c ≤ V p - k * z p) : c ≤ W p ∧ 0 < V p := by
  constructor <;> linarith [h.frames.le p, mul_nonneg k.cast_nonneg (h.frames.nonneg p)]

include s

theorem op_line : ∀ᶠ T in (whole Y).rich, ∀ j {R c χ} (one : 1 ≤ R) (M), T.IsTest (fun _ => True) c χ →
    T.op (rename (· ∘ σ) (ζ.line V j)) χ M = R ^ (m + 1 + 1) * (Weighted.push ⟨T, R, one⟩ σ).sheaves.op ((ζ.pull down).poly (point (V ∘ down) coord) j) χ M :=
  (h.valid.push s h.div le_sup_right).mono fun T eq j R c χ one M t => by
    rw [← inv_mul_eq_iff_eq_mul₀ (by positivity), ← inv_pow, Class.line, ← Class.pull_poly, Class.pull_pull]; exact (congrFun (eq j _ t) M).symm

theorem cut (concavity : IsConvex (-C)) (le : ∀ y, 0 < C y → C y ≤ W (σ y).1) : ∀ᶠ T in (whole Y).rich, ∀ (k : ℕ) {R} (one : 1 ≤ R) {θ c χ a}, Fit κ T → 0 ≤ a →
    letI S := (Weighted.push ⟨T, R, one⟩ σ).sheaves
    T.IsTest (fun _ => True) c χ → (∀ M, T.LiesOn C M → S.LiesOn F.z M → |S.op θ χ M| ≤ κ.K * a * T.mass M) →
      (∀ M, T.LiesOn C M → S.LiesOn (W ∘ down - (k : ℝ) • F.z) M → |S.op θ χ M| ≤ (2 ^ κ.C * κ.K) ^ 2 * a * T.mass M) →
      ∀ {M}, T.LiesOn C M → |S.op θ χ M| ≤ (2 ^ κ.C) ^ 2 * ((2 ^ κ.C * κ.K) ^ 2 * a) * T.mass M := eventually_countable_forall.2 fun k => by
  have f := Pulls.fst.comp s; have up := Pulls.of.comp s; have := κ.one_le
  filter_upwards [eventually_local (Y := whole Y) concavity ![F.z ∘ Inert.of ∘ σ, (W ∘ down - (k : ℝ) • F.z) ∘ Inert.of ∘ σ] (Fin.forall_fin_two.2 ⟨up.div F.dom.div, up.div (h.sound.band.deep k)⟩)
    (c := k + 1) (by simp) fun y p => (le_total (W (σ y).1) ((k + 1) * F.z (.of (σ y)))).elim (⟨0, (le y p).trans ·⟩) fun _ =>
      ⟨1, show _ ≤ _ * (W (σ y).1 - k * F.z (.of (σ y))) by nlinarith [le y p, k.cast_nonneg (α := ℝ)]⟩] with T cut R one θ c χ a fit pa t x y M on
  rw [Objects.cost, mul_one, fit.rules.const] at cut
  rw [Push.liesOn_comp] at x y
  rw [h.frames.fibre] at x y cut
  refine cut _ _ (by positivity) (thick_top.additive_op ((Push.isTest (π := Weighted.push ⟨T, R, one⟩ σ)).2 t).1 θ) (Fin.forall_fin_two.2 ⟨fun N f => ?_, fun N f => ?_⟩) M on
  · exact (x N (f.mono inf_le_right).liesOn (f.mono inf_le_left).liesOn).trans (by
      have := T.mass_nonneg N; gcongr; grw [← one_le_pow₀ (n := κ.C) (one_le_two (α := ℝ))]; nlinarith)
  exact y N (f.mono inf_le_right).liesOn (f.mono inf_le_left).liesOn

theorem main {σ' : Y → P × ℝ} (s' : Pulls σ') (same : Prod.fst ∘ σ' = Prod.fst ∘ σ) (dC : C ∈ (whole Y).Div) (on : ∀ y, 0 < C y → (σ y).2 < V (σ y).1) :
    ∀ᶠ T in (whole Y).rich, ∀ i, Fit κ T → ∀ {R} (one : 1 ≤ R), ∀ R₀ ≥ (1 : ℝ), R₀ • T.H - (F.H ∘ Inert.of) ∘ σ' ∈ T.Nef → ∀ r > 0, T.Dom r (Line.pt ∘ σ) → ∀ {c c' χ},
      T.IsTest (fun _ => True) c' χ → T.IsTest (T.LiesOn C) c χ → π.c i ≠ 0 → ∀ M, T.LiesOn C M →
        |(Weighted.push ⟨T, R, one⟩ σ).sheaves.op (X (point (V ∘ down) coord) * π.Θ i) χ M| ≤ (i + 2) ^ q * (fee F * R₀ ^ (m + 1) * r * c / R ^ (m + 1 + 1)) * T.mass M :=
    eventually_countable_forall.2 fun i => by
  have dU := s.div (Space.mem_div ((whole (P × ℝ)).sup_mem (IsConvex.of_unit True.unit_snd) (zero_mem _)))
  have vars {θ} (m : θ ∈ F.polys) u (i : u ∈ θ.vars) := Setup.tame_div (MvPolynomial.mem_supported.1 m i)
  have mem : (patch π i).Θ ∈ F.polys := F.polys.smul_mem (h.sound.bounded i).mem _
  filter_upwards [s'.fits F h.frames.dim .zero ((price_eventually_theory_constants_eq F).and (True.Wall.theories_wider (F := F) (h.sound.bounded i).norm)), s'.op_eq (h.good i).valid.5 (vars mem),
    s.op_eq ((MvPolynomial.isHomogeneous_X ℝ _).mul (h.good i).valid.5) (vars (mul_mem (Setup.X_mem h.sound.tame) mem)),
    (Times.of (Θ := rename (· ∘ σ') (rename (· ∘ Inert.of) (patch π i).Θ)) (s.div h.div)).op_eq (.of dU) dC fun y p => congrArg (max · 0) (min_eq_left (on y p).le)]
    with T norm e₁ e₂ e₃ fit R one R₀ big nef r pr dom c c' χ test near ne M lies
  obtain ⟨⟨price, norm⟩, -⟩ := norm fit R₀ big nef 1 le_rfl (by convert T.nef; ext; simp)
  have q := thick_liesOn (T := T) C
  replace norm := ((Push.isTest.1 (norm (Q := T.LiesOn C) ⟨q.1, fun _ => q.2 _, q.3, q.4⟩ (Push.isTest.2 near))).smul (π.c i)).smul (R₀ ^ (m + 1))
  have p₀ := inv_pos.2 (one_pos.trans_le big)
  replace e₁ : (Push.inert T σ' p₀).sheaves.op (π.c i • π.Θ i) χ = _ := e₁ p₀ test
  rw [map_smul] at e₁
  replace norm := (congrArg (fun f => T.IsTest (T.LiesOn C) _ (R₀ ^ (m + 1) • f)) e₁).mp norm
  rw [inv_pow, smul_inv_smul₀ (by positivity), abs_of_pos (by positivity)] at norm
  refine le_of_mul_le_mul_left ?_ (abs_pos.2 ne)
  have e := congrFun (e₂ (inv_pos.2 (one_pos.trans_le one)) test) M
  conv_lhs at e => rw [show (patch π i).Θ = π.c i • π.Θ i from rfl, mul_smul_comm, map_smul]
  rw [map_mul (rename _), map_mul (rename _), MvPolynomial.rename_X, MvPolynomial.rename_X, show rename (· ∘ σ) (rename (· ∘ Inert.of) (patch π i).Θ) = rename (· ∘ σ') (rename (· ∘ Inert.of) (patch π i).Θ) by
    simp only [(h.terms i).2, Term.pull, MvPolynomial.rename_rename]; exact congrArg (fun f => rename (· ∘ f) _) same.symm] at e
  refine ((abs_mul ..).symm.trans (congrArg abs (e.trans (congrArg (_ * ·) (e₃ test lies))))).trans_le ?_
  grw [abs_mul, op_mul, (isTest_of_dom (u := (Prod.snd ⊔ 0) ∘ σ) q norm pr dom).le lies, show T.price 1 = fee F from price.1, abs_of_pos (by positivity), inv_pow]; apply le_of_eq; ring

omit s

set_option maxHeartbeats 400000 in
theorem fat : ∃ B, ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∃ s > 0, ∃ l : ℕ, ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ C : Y → ℝ, IsConvex (-C) →
    (∀ y, 0 < C y → (σ y).2 < V (σ y).1 ∧ C y ≤ V (σ y).1 - l * z (σ y).1) → ∀ᶠ T in (whole Y).rich, Fit κ T → R • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ ∈ T.Nef → T.Dom s (fun y => z (σ y).1) →
      ∀ R₀ ≥ (1 : ℝ), R₀ • T.H - (fun y => F.H (.of ((σ y).1, 0))) ∈ T.Nef → ∀ t > 0, T.Dom t (Near.Line.pt ∘ σ) →
        ∀ᶠ j in atTop, NormLocal T C (rename (· ∘ σ) (ζ.line V j)) (B * R₀ ^ (m + 1) * t) ε := by
  obtain ⟨⟨_, pt⟩, ⟨_, built⟩, S, pS, total⟩ := And.intro h.pointwise (And.intro h.built (h.sound.exists_sum q))
  have := κ.one_le; have := local_to_sheaf_const_pos F; have dD := Setup.tame_div h.sound.tame
  have sum I {a : ℝ} (p : 0 ≤ a) : ∑ i ∈ range I, |π.c i| * ((i + 2) ^ q * a) ≤ S * a := by simp only [← mul_assoc]; grw [← sum_mul, total]
  have pow (i : ℕ) : (1 : ℝ) ≤ (i + 2) ^ q := one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])
  refine ⟨(2 ^ κ.C) ^ 2 * (2 ^ κ.C * κ.K) ^ 2 * S * fee F, fun R one ε pε => ?_⟩
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (R ^ (m + 1 + 1) * (2 ^ κ.C) ^ 2 * (2 ^ κ.C * κ.K) ^ 2 * (6 * S + 4))
  obtain ⟨I, tail, l₀, fades⟩ := ((h.tail η pη).and (hasDecayingNorms_tail h.sound built pη)).exists
  obtain ⟨L, deep⟩ := eventually_atTop.1 ((eventually_ge_atTop l₀).and ((True.eventually_inv pη).and ((range I).eventually_all.2 fun i _ => eventually_multiple h.sound pt i 1)))
  choose a pa sharp using fun i => (h.good i).exists_sharp (h.fine i) dD le_sup_right h.frames.half pη
  obtain ⟨r, less, pr⟩ := (((range I).eventually_all.2 fun i _ => Ioc_mem_nhdsGT (pa i)).and self_mem_nhdsWithin).exists
  refine ⟨r, pr, L, fun Y _ σ s C concavity on => ?_⟩
  have top := eventually_fitted_eventually_atTop <| (fades.2 0 η pη).mono fun j k => h.frames.torsion s (𝒬 := (fun c : ℕ → ℝ => ∑ i ∈ range I, π.c i • c i • (X (point (V ∘ down) coord) * π.Θ i)) '' {c | ∀ i ∈ range I, |c i| ≤ 1})
    (Ω := {x | L * z x.1 < V x.1}) (a := η + η + S * η + η) (b := η / fee F) Z 0 (h.mem j) (zero_mem _) (by positivity) (by positivity) concavity
    (fun y p => sub_pos.1 (p.trans_le (on y p).2)) fun U fin on => by
      obtain ⟨n, le, level⟩ := (h.frames.data h.sound).level_of (l := L) h.frames.top fin (on.mono fun x p => sub_pos.2 (h.frames.deep p))
      choose! c one close using fun i m => (deep n le).2.2 i m U level
      have mem : ∑ i ∈ range I, π.c i • c i • (X (point (V ∘ down) coord) * π.Θ i) ∈ (wider F).polys :=
        sum_mem fun i _ => Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (mul_mem (Setup.X_mem h.sound.tame) (h.sound.bounded i).mem) _) _
      refine ⟨0, zero_mem _, by rw [map_zero, norm_zero]; positivity, _, ⟨c, one, rfl⟩, mem, lt_add_of_le_of_pos ?_ pη⟩
      rw [mul_zero, sub_zero, ← sub_add_sub_cancel _ (π.upto (point (V ∘ down) coord) I), map_add]
      refine norm_add_le_of_le ((k U n fin level (level.mono fun p x => x.1.trans_le' (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (deep n le).1) (F.nonneg p)))).trans (by simp))
        ((True.norm_long (sub_mem (sum_mem fun i _ => Subalgebra.smul_mem _ (h.sound.tidy.bounded_cycle i).mem _) mem)).trans ?_)
      rw [← sum_sub_distrib, map_sum]
      exact (norm_sum_le_of_le _ fun i m => by grw [← smul_sub, map_smul, norm_smul, show ‖(wider F).cls (F.near F.z U) _‖ ≤ _ from close i m, (deep n le).2.1, ← pow, one_mul]; rfl).trans (sum I pη.le)
  filter_upwards [fitted_iff.1 (top.and ((h.frames.unit s tail).and ((range I).eventually_all.2 fun i _ =>
    (h.frames.patch h.sound s pt (h.good i) (h.fine i) concavity).and (h.frames.late h.sound s (sharp i))))), h.op_line s, h.cut s concavity fun y p => (h.inside p (on y p).2).1,
    h.main s ((Pulls.fst.comp s).line (zero_mem _)) rfl (div_of_concave concavity) fun y p => (on y p).1] with T all eq cut main fit nef fibre R₀ big free t pt dom
  obtain ⟨top, ⟨tail, long⟩, each⟩ := all fit R one nef
  filter_upwards [top, tail 1 long, (tendsto_atTop_mono h.late tendsto_id).eventually ((range I).eventually_all.2 fun i m => ((each i m).1 η pη).and ((each i m).2 long))] with j top tail each
  refine normLocal_of_one (fun {c χ M} test near lies => ?_) (by positivity)
  replace main i := main i fit one R₀ big free t pt dom test near
  have := near.nonneg; have := T.mass_nonneg M
  obtain ⟨b, pb, eb⟩ : ∃ b ≥ 0, fee F * R₀ ^ (m + 1) * t * c / R ^ (m + 1 + 1) = b := ⟨_, by positivity, rfl⟩
  rw [eb] at main
  grw [eq j one M test, abs_mul, abs_of_pos (by positivity), ← small, cut (l j) one (a := S * b + (6 * S + 4) * η) fit (by positivity) test (fun N on z => ?_) (fun N on deep => ?_) lies]
  · apply le_of_eq; rw [← eb]; field_simp
  all_goals have := T.mass_nonneg N
  · refine (top 1 (by simp) (by simpa using (long.base ()).2) 1 one_pos (dom_nef (zero_mem _) (by rw [sub_zero]; exact (Weighted.push ⟨T, R, one⟩ σ).sheaves.nef)) test (test.mono (by simp)) (mul_nonneg pS pb) ?_ on z).trans
      (by rw [one_mul, mul_div_cancel₀ _ (local_to_sheaf_const_pos F).ne']; gcongr _ * ?_ * _; nlinarith)
    rintro _ ⟨c, le, rfl⟩ N on
    refine (abs_op_sum fun i m ne => ?_).trans ((sum I (mul_nonneg pb (T.mass_nonneg N))).trans_eq (mul_assoc ..).symm)
    grw [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, le i m, main i ne N on, one_mul, mul_assoc]
  have first := (abs_op_sum (T := (Weighted.push ⟨T, R, one⟩ σ).sheaves) (θ := π.cycle (point (V ∘ down) coord)) (χ := χ) (M := N) fun i m ne => by
    obtain ⟨patch, -⟩ := each i m
    have := patch (μ := 0) (a := (i + 2) ^ q * b + η) test (by positivity) (fun N on => (main i ne N on).trans (by have := T.mass_nonneg N; gcongr; linarith))
      (fun N _ => by simpa using mul_nonneg pη.le (T.mass_nonneg N)) (by simp) (fun N _ deep edge => by
        rw [sub_zero]
        exact ((each i m).2 (Push.dom.2 (h.frames.fibre ▸ (fibre.smul ((abs_of_pos (by positivity)).trans_le (inv_le_one_of_one_le₀ one))).mono ((one_mul r).trans_le (less i m).2)))
          (Push.isTest.2 test) edge deep).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (T.mass_nonneg N))) N on deep
    rw [sub_zero] at this
    exact this.trans (by nth_grw 1 2 [le_mul_of_one_le_left pη.le (pow i)]; apply le_of_eq; ring)).trans (sum I (a := (2 ^ κ.C * κ.K) ^ 2 * (b + 6 * η) * T.mass N) (by positivity))
  have rest : _ ≤ η * 1 * 1 * T.mass N := tail (Push.isTest.2 test) deep
  rw [← sub_add_cancel ((ζ.pull down).poly _ j) (π.upto (point (V ∘ down) coord) I), map_add]
  refine (norm_add_le_of_le (E := ℝ) rest first).trans ?_
  nth_grw 1 [one_le_pow₀ (n := 2) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := κ.C) one_le_two) κ.one_le)]; rw [← sub_nonneg]; ring_nf; positivity

theorem thin : ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ R ≥ (1 : ℝ), ∀ ε > 0, ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich, Fit κ T →
    R • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ ∈ T.Nef → R • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ Exact.thin δ ∘ σ ∈ T.Nef → ∀ᶠ j in atTop,
      Near.NormOn T (fun M => T.LiesOn ((δ • V ∘ Prod.fst - Near.Line.pt) ∘ σ) M ∧ T.LiesOn (fun y => z (σ y).1) M)
        (rename (· ∘ σ) (ζ.line V j) - δ • rename (· ∘ Exact.thin δ ∘ σ) (ζ.line V j)) ε := fun δ mem R one ε pε Y _ σ s => by
  have pδ := mem.1; have pR := inv_pos.2 (one_pos.trans_le one); have s' := (pulls_thin δ).comp s; have le := h.frames.le
  have cU : IsConvex (coord (P := P) ⊔ 0) := (IsConvex.of_unit unit_coord).max .zero
  have top p := (le_mul_of_one_le_left (le_max_right ..) one_le_two).trans (h.frames.half p)
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (R ^ (m + 1 + 1) * ((2 ^ κ.C) ^ 2 + 1))
  obtain ⟨I, tail⟩ := (h.tail _ (half_pos pη)).exists
  obtain ⟨_, -, main⟩ := exists_slope (S := h.frames.data h.sound) (D := point (V ∘ down) coord) (E := point (V ∘ Prod.fst) Prod.snd ∘ Exact.thin δ ∘ Inert.out) (G := δ • V ∘ down - coord ⊔ 0) mem
    ⟨Pulls.out.div h.div, le_sup_right, top⟩ ⟨((pulls_thin δ).comp .out).div h.div, fun _ => le_max_right .., fun x => top (.of (Exact.thin δ x.out))⟩ (Space.mem_div cU)
    (fun x => (le_inv_mul_iff₀ pδ).1 (max_le (min_le_of_left_le (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))) (mul_nonneg (by positivity) (le_max_right ..))))
    h.linear h.late h.good (((pulls_down h.frames.concave).const_mul pδ.le |>.add cU).congr fun _ => by dsimp; ring) (fun x (q : 0 < δ * V (down x) - max (coord x) 0) => by
      have pos : 0 < V (down x) := pos_of_mul_pos_right (q.trans_le (sub_le_self _ (le_max_right ..))) pδ.le
      have := And.intro (le (down x)) (mul_le_of_le_one_left pos.le mem.2)
      show δ * V (down x) - max (coord x) 0 ≤ W (down x) ∧ max (min (coord x) (V (down x))) 0 = δ * max (min (δ⁻¹ * coord x) (V (down x))) 0
      rw [mul_max_of_nonneg _ _ pδ.le, mul_min_of_nonneg _ _ pδ.le, mul_inv_cancel_left₀ pδ.ne', mul_zero]
      generalize δ * V (down x) = y at q this; clear * - q this pos; grind only [= min_def, = max_def]) I pη
  have valid : (ζ.rest t I).IsValid (m + 1) := h.valid.add (.smul (fun _ _ m => by obtain ⟨i, -, rfl⟩ := (Multiset.mem_map (f := t) (s := .range I)).1 m; exact (h.terms i).1) _)
  have rest D j : ((ζ.rest t I).pull down).poly D j = (ζ.pull down).poly D j - π.upto D I := by
    rw [Class.rest, Class.pull_add, Class.pull_smul, Class.add_poly, Class.smul_poly, neg_one_smul, ← sub_eq_add_neg]
    simp only [Class.poly, Class.pull, Multiset.map_map, Function.comp_def, ← (h.terms _).2, patch_poly]; rfl
  filter_upwards [fitted_iff.1 (h.frames.unit s (tail.and (True.Wall.theories_wider (F := F) main))), fitted_iff.1 (h.frames.unit s' tail), h.op_line s, valid.push s' h.div le_sup_right,
    valid.push s ((pulls_thin δ).div h.div) fun _ => le_max_right .., h.valid.push s ((pulls_thin δ).div h.div) fun _ => le_max_right ..] with T x y e₀ e₁ e₂ e₃ fit a b
  obtain ⟨⟨⟨x, main⟩, long⟩, y⟩ := And.intro (x fit R one a) (y fit R one b)
  filter_upwards [x 1 long, y.1 1 y.2, main 1 ⟨long.1, long.2, long.3, long.4, long.5, long.6, long.7, nofun⟩ (Push.layered fit.layered)] with j x y main
  obtain ⟨_, main⟩ := (main ((normOn_sub x (b := η / 2 * 1) (fun c χ t M on => by
    replace t := Push.isTest.1 t
    rw [← rest] at y ⊢; rw [Push.liesOn_comp, h.frames.fibre] at on
    exact (congrArg (|· M|) ((e₂ j pR t).trans (e₁ j pR t).symm)).trans_le (y (Push.isTest.2 t) (by rw [Push.liesOn_comp, h.frames.fibre]; exact on))) pδ.le).mono
    (by grw [mem.2]; linarith))).exists
  refine normOn_of_one fun χ t M on => ?_
  have := T.mass_nonneg M
  have := mul_le_mul_of_nonneg_left ((main χ (Push.isTest.2 t) M (Push.liesOn_comp ▸ on.1)).2 (by rw [Push.liesOn_comp, show (h.frames.data h.sound).F.z = _ from h.frames.fibre]; exact on.2))
    (abs_nonneg (R ^ (m + 1 + 1)))
  rw [← abs_mul, abs_of_pos (a := R ^ _) (by positivity)] at this
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  refine le_of_eq_of_le (congrArg _ ?_) (this.trans ?_)
  · rw [e₀ j one M t, mul_sub, Class.line, ← Class.pull_poly, Class.pull_pull, mul_left_comm]
    exact congrArg (_ - δ * ·) ((inv_mul_eq_iff_eq_mul₀ (by positivity)).1 (inv_pow R _ ▸ (congrFun (e₃ j pR t) M).symm))
  grw [← small, ← fit.rules.const]; apply le_of_eq; dsimp [Objects.cost]; ring

end Stock
end FormsAsCovers.Summit.Exact
