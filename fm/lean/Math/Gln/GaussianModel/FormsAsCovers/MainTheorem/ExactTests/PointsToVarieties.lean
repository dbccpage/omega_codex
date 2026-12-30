import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Homogeneity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ExponentialDecay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Statement

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True (wider long Level)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P Y : Type} [Divisors P] [Divisors Y] {κ : TheoryConstantsCost} {d : ℕ} {a b : ℝ}

theorem inert_div {u : Inert P → ℝ} (m : u ∈ (whole _).Div) : (u ∘ Inert.of) ∘ Inert.out = u := by
  obtain ⟨_, ⟨v, -, rfl⟩, w, -, e⟩ := mem_span_cone.1 m
  rw [← sub_eq_of_eq_add' e]; rfl

theorem Pulls.op_eq {σ : Y → P} (s : Pulls σ) {θ : Tests.Poly (Inert P)} (deg : θ.IsHomogeneous d) (m : ∀ u ∈ θ.vars, u ∈ (whole _).Div) : ∀ᶠ T in (whole Y).rich,
    ∀ {c a χ} (pos : 0 < c), T.IsTest (fun _ => True) a χ → (Push.inert T σ pos).sheaves.op θ χ = c ^ d • T.op (rename (· ∘ σ) (rename (· ∘ Inert.of) θ)) χ := by
  filter_upwards [(eventually_all_finset _).2 fun u i => eventually_div (s.div (Pulls.of.div (m u i)))] with T div c a χ pos t
  have same u i : u ∘ (Push.inert T σ pos).φ = (u ∘ Inert.of) ∘ σ := congrArg (· ∘ (Push.inert T σ pos).φ) (inert_div (m u i)).symm
  rw [Push.op_homogeneous deg (fun u i => same u i ▸ div u i) t, MvPolynomial.rename_rename]
  congr 3
  exact MvPolynomial.hom_congr_vars (f₁ := (rename _).toRingHom) (f₂ := (rename _).toRingHom) (by ext1; simp) (fun u i _ => by simp [same u i]) rfl

theorem Pulls.fits {ρ : Y → P} (h : Pulls ρ) (F : Setup (whole (Inert P))) (dim : F.C = κ.C) {Z : Inert P → ℝ} (cZ : IsConvex Z) {Φ : _ → Prop} (k : ∀ᶠ T in F.theories, Φ T) :
    ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ (R : ℝ) (one : 1 ≤ R), R • T.H - (F.H ∘ Inert.of) ∘ ρ ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • (Z ∘ Inert.of) ∘ ρ ∈ T.Nef →
      letI S := (Push.inert T ρ (inv_pos.2 (one_pos.trans_le one))).sheaves
      Φ S ∧ S.H - N • Z ∈ S.Nef := by
  obtain ⟨Z, cZ, rfl⟩ := cZ
  obtain ⟨H, -, eH⟩ := F.dom.convex
  filter_upwards [h.rich ((eventually_inf_principal.1 k).and (eventually_div F.dom.div)), eventually_nef (Y := whole Y) (h cZ)] with T all nef fit R one a N big b
  have pR := inv_pos.2 (one_pos.trans_le one)
  obtain ⟨k, z⟩ := all _ pR
  replace fit := (Push.inert T ρ pR).fit_directImage fit
  refine ⟨k ⟨fit.rules.const.trans dim.symm, ?_, (fit.thick ⟨z, F.nonneg⟩).1⟩, ?_⟩ <;> show (Push.inert T ρ pR).map _ ∈ T.Nef <;> rw [map_sub, map_smul, Push.map_H]
  · convert add_mem (T.Nef.smul_mem pR.le a) (T.Nef.smul_mem (sub_nonneg.2 F.one_le) T.nef) using 1
    rw [← eH]; ext q; show F.R * T.H q - R⁻¹ * H (ρ q) = R⁻¹ * (R * T.H q - H (ρ q)) + (F.R - 1) * T.H q; field_simp; ring
  convert add_mem b (T.Nef.smul_mem (mul_nonneg (zero_le_one.trans big) (sub_nonneg.2 (inv_le_one_of_one_le₀ one))) nef) using 1
  ext q; show T.H q - N * (R⁻¹ * Z (ρ q)) = T.H q - N * Z (ρ q) + N * (1 - R⁻¹) * Z (ρ q); ring

omit [Divisors P] in
theorem eventually_rich_subtheory {S : Space P} {Φ : Sheaves P → Prop} (h : ∀ᶠ T in S.rich, Φ T) : ∀ᶠ T in S.rich, ∀ {Q} (q : Infinity.Thickness.Subtheory T Q), Φ q.sheaves :=
  let ⟨_, sub, count, k⟩ := Space.exists_countable_of_eventually_rich h
  ((eventually_countable_ball count).2 fun _ m => eventually_nef (sub m)).mono fun _ rich _ q => k q.sheaves rich

theorem eventually_sub {C : Y → ℝ} (concavity : IsConvex (-C)) : ∀ᶠ T in (whole Y).rich, Fit κ T → Infinity.Thickness.Subtheory T (T.LiesOn C) :=
  ((eventually_nef (Y := whole Y) concavity).and (eventually_nef ((whole Y).sup_mem concavity (zero_mem _)))).mono fun T h fit => by
    have zero M : T.mass (T.cone 0 M) = 0 := T.kills_zero.1 (by simpa using T.kills_cone (D := 0) ⟨zero_mem _, le_rfl⟩ M)
    simpa [zero] using fit.sub h le_rfl (zero_mem _) (by simpa using T.nef)

theorem Pulls.based {σ : Y → P} (s : Pulls σ) {F : Setup (whole (Inert P))} {Z : (whole _).Convex} {τ u θ} {Ω : Set P} {C : Y → ℝ} {k : ℕ} {𝒬 : Set _} (dim : F.C = κ.C) (dτ : τ ∈ (whole _).Div)
    (mem : θ ∈ F.polys) (tame : u ∈ F.Tame) (pa : 0 ≤ a) (pb : 0 ≤ b) (concavity : IsConvex (-C)) (on : ∀ y, 0 < C y → C y ≤ F.z (.of (σ y)) ∧ σ y ∈ Ω)
    (h : ∀ U, IsFinite F τ U → (∀ᶠ x : Inert P in U, x.out ∈ Ω) → ∃ Q ∈ F.polys, ‖(wider F).cls (F.near F.z U) Q‖ < b ∧
      ∃ ξ ∈ 𝒬, ξ ∈ F.polys ∧ ‖(True.long k (wider F) Z).cls (F.near F.z U) (θ - ξ - X u * Q)‖ < a) :
    ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ (R : ℝ) (one : 1 ≤ R), R • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef → 
      letI S := (Push.inert T σ (inv_pos.2 (one_pos.trans_le one))).sheaves
      ∀ N : ℝ, S.H - N • Z.1 ∈ S.Nef → k + 1 ≤ N → ∀ t > 0, S.Dom t u → ∀ {c c' e χ}, T.IsTest (fun _ => True) c' χ → T.IsTest (T.LiesOn C) c χ → 0 ≤ e → (∀ ξ ∈ 𝒬, ∀ M, T.LiesOn C M → |S.op ξ χ M| ≤ e * T.mass M) →
        ∀ {M}, T.LiesOn C M → |S.op θ χ M| ≤ κ.K * ((a + t * fee F * b) * c + e) * T.mass M := by
  have cover (l : ℕ) := exists_finite (F := F) (S := fun x => x.out ∈ Ω ∧ 0 < F.z x ∧ τ x < (l + 1 : ℕ) * F.z x) (Q := fun E => E ∈ (whole _).Div ∧ ∃ ξ ∈ 𝒬,
      ∀ᶠ T in (True.long k (wider F) Z).theories, ∀ t > 0, T.Dom t u → ∀ c χ, T.IsTest (T.LiesOn (F.z ⊓ E)) c χ →
        T.IsTest (T.LiesOn (F.z ⊓ E)) ((a + t * fee F * b) * c) (T.op (θ - ξ) χ)) fun U on => by
    obtain ⟨Q, m, x, ξ, good, poly, y⟩ := h U ⟨on.mono fun _ h => h.2.1, _, on.mono fun _ h => h.2.2⟩ (on.mono fun _ => And.left)
    obtain ⟨S, i, x⟩ := Setup.exists_of_norm (F := wider F) m x
    obtain ⟨S', j, y⟩ := Setup.exists_of_norm (True.polys_long (F := wider F) (sub_mem (sub_mem mem poly) (mul_mem (Setup.X_mem tame) m))) y
    obtain ⟨E, d, le, sub⟩ := inter_mem i j
    replace sub p (x : 0 < (F.z ⊓ E) p) := sub p (lt_min_iff.1 x).1 (lt_min_iff.1 x).1 (lt_min_iff.1 x).2
    refine ⟨E, ⟨d, ξ, good, ?_⟩, le⟩
    filter_upwards [True.theories_long (x.2 _ (inf_div F.dom.div d) fun p q => ⟨min_le_left .., (sub p q).1⟩), y.2 _ (inf_div F.dom.div d) fun p q => ⟨min_le_left .., (sub p q).2⟩,
      price_eventually_theory_constants_eq _] with T x y price t pt dom c χ test
    convert (y c χ test).add (isTest_of_dom (thick_liesOn _) (x c χ test) pt dom) using 1
    · rw [show T.price 1 = fee F from price.1]; ring
    · simp
  choose ι _ E good cover using cover
  choose ξ among bound using fun l i => (good l i).2
  have up := Pulls.of.comp s; have dC := div_of_concave concavity; have dτ' := up.div dτ
  have parts (l : ℕ) := exists_parts (Y := whole Y) (D := (C - (l + 1 : ℝ)⁻¹ • (τ ∘ Inert.of ∘ σ ⊔ 0)) ⊔ 0) (F := fun i => E l i ∘ Inert.of ∘ σ ⊔ 0) univ
    (fun i => sup_div (up.div (good l i).1) (zero_mem _)) (fun _ => le_sup_right) (by divisor) le_sup_right fun y => by
      have sum : 0 ≤ ∑ i, max (E l i (.of (σ y))) 0 := by positivity
      have p : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ (.of (σ y))) 0 := by positivity
      rw [Finset.sum_apply]
      refine max_le ((le_or_gt _ 0).elim (·.trans sum) fun (q : 0 < C y - (l + 1 : ℝ)⁻¹ * max (τ (.of (σ y))) 0) => ?_) sum
      obtain ⟨le, mem⟩ := on y (by linarith)
      exact (sub_le_self _ p).trans (le.trans (cover l (.of (σ y)) ⟨mem, by linarith, (le_max_left _ 0).trans_lt (by rw [Nat.cast_succ, ← inv_mul_lt_iff₀ (by positivity)]; linarith)⟩))
  choose B hB sum using parts
  filter_upwards [s.fits F dim .zero (F.fits.and (F.rich ((eventually_nef Z.2).and (eventually_countable_forall.2 fun l => eventually_all.2 fun i => eventually_rich_subtheory (eventually_inf_principal.1 (bound l i)))))),
    eventually_sub (κ := κ) concavity, eventually_nef (Y := whole Y) concavity, eventually_nef ((whole Y).sup_mem concavity (zero_mem _)),
    eventually_eff dτ', eventually_countable_forall.2 fun l => eventually_all.2 fun i => eventually_div (hB l i).1] with T all sub n₁ n₂ eff div fit R one x N long scale t pt dom c c' r χ test near pr rest M lies
  obtain ⟨⟨fits, nef, all⟩, -⟩ := all fit R one x 1 le_rfl (by convert T.nef; ext; simp)
  have := near.nonneg; have := local_to_sheaf_const_pos F; have shallow := (fit.thick eff).2; have pR := inv_pos.2 (one_pos.trans_le one)
  refine shallow n₁ n₂ lies (Push.isTest.1 (thick_top.exists_op (T := (Push.inert T σ pR).sheaves) (Push.isTest.2 test) θ).choose_spec) (by positivity) fun l =>
    ⟨_, inferInstance, B l, fun i => ⟨div l i, (hB l i).2.1⟩, ?_, fun y => ?_, fun i L e _ => ?_⟩
  · rw [sum]; exact sup_le_sup_right (sub_le_self _ (smul_nonneg (by positivity) le_sup_right)) _
  · have : 0 ≤ (l + 1 : ℝ)⁻¹ * max (τ (.of (σ y))) 0 := by positivity
    rw [sum]
    calc _ ≤ l * ((l + 1 : ℝ)⁻¹ * max (τ (.of (σ y))) 0) := mul_le_mul_of_nonneg_left (by dsimp; generalize _ * max (τ _) 0 = y at this; clear * - this; grind only [= max_def]) l.cast_nonneg
      _ ≤ max (τ (.of (σ y))) 0 := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by simp) (mul_inv_le_one_of_le₀ (by simp) (by positivity))
  have le y (q : 0 < B l i y) : B l i y ≤ C y ∧ B l i y ≤ E l i (.of (σ y)) := (le_min_iff.1 ((hB l i).2.2 y)).imp
    (fun u => ((le_max_iff.1 u).resolve_right q.not_ge).trans (sub_le_self (C y) (by dsimp; positivity))) fun v => (le_max_iff.1 v).resolve_right q.not_ge
  grw [← sub_add_cancel θ (ξ l i), map_add, LinearMap.add_apply, Pi.add_apply, abs_add_le, rest _ (among l i) L (e.mono (le · · |>.1)), add_mul _ r]
  rw [add_le_add_iff_right, ← ((Push.inert T σ pR).subtheory (sub fit)).op _ χ ⟨L, e.mono (le · · |>.1)⟩]
  refine (all l i ((Push.inert T σ pR).subtheory (sub fit)) ⟨fits.dim, ?_, fun M => fits.thick M.1⟩ t pt dom c (χ ·.1)
    ⟨fun A B C e _ _ _ => near.1 e A.2 B.2 C.2, near.2, fun {M} _ => near.le M.2⟩).le (M := ⟨L, e.mono (le · · |>.1)⟩) (show (Push.inert T σ pR).sheaves.LiesOn _ L from ?_)
  · show _ ∈ (Push.inert T σ pR).sheaves.Nef
    convert add_mem (add_mem fits.nef long) (PointedCone.smul_mem _ (sub_nonneg.2 scale) nef) using 1
    change (F.R + 1) • (Push.inert T σ pR).sheaves.H - (F.H + (k + 1 : ℝ) • Z.1) = _; module
  rw [Push.liesOn_comp]
  exact e.mono fun y q => (le_min ((le y q).1.trans (on y (q.trans_le (le y q).1)).1) (le y q).2).trans_eq (congrFun (inert_div (inf_div F.dom.div (good l i).1)) ((Push.inert T σ pR).φ y))

theorem HasDecayingNorms.isSlim {F : Setup (whole (Up P))} {Z τ W Ω θ} {Q : P → ℝ} (h : HasDecayingNorms (wider F) Z τ W a b (Inert.out ⁻¹' Ω) θ) (deg : ∀ j, (θ j).IsHomogeneous d) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (dim : F.C = κ.C) (dτ : τ ∈ (whole _).Div) (top : W ≤ τ) (_ : Q ∈ (whole P).Div) (low : ∀ x, 0 < Q (down x) → Q (down x) ≤ F.z x ∧ 0 < W x) :
    IsSlim Q Ω (fun j => rename (· ∘ Inert.of) (θ j)) (F.H ∘ Inert.of) (Z.1 ∘ Inert.of) κ d (κ.K * (2 * a)) (κ.K * b) := fun Y _ σ s C concavity on => by
  have one (k n : ℕ) : ∀ᶠ j in atTop, ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ), R • T.H - (F.H ∘ Inert.of) ∘ σ ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • (Z.1 ∘ Inert.of) ∘ σ ∈ T.Nef →
      k + 1 ≤ N → NormNear T C C (rename (· ∘ σ) (rename (· ∘ Inert.of) (θ j))) (κ.K * R ^ d * (a / (k + 1) + b + 1 / (n + 1))) := by
    obtain ⟨ε, pε, e⟩ : ∃ ε > (0 : ℝ), 1 / (n + 1) = 3 * ε := ⟨1 / (n + 1) / 3, by positivity, by ring⟩
    have := local_to_sheaf_const_pos F
    filter_upwards [h.2 k ε pε] with j small
    filter_upwards [s.based (F := F) (Z := Z) (k := k) (a := a / (k + 1) + b + ε + ε) (b := ε / fee F) (Ω := {x ∈ Ω | 0 < Q x.1}) (𝒬 := {0}) dim dτ (h.1 j) (zero_mem _) (by positivity) (by positivity) concavity
      (fun y p => have q := p.trans_le (on y p).1; ⟨(on y p).1.trans (low (.of (σ y)) q).1, (on y p).2, q⟩) fun U fin on => by
        obtain ⟨i, -, -, level⟩ := True.exists_level (F := wider F) (W := W) (l := 0) ((on.and fin.2.choose_spec).mono fun x h => ⟨by simpa using (low x h.1.2).2, (top x).trans h.2.le⟩)
        exact ⟨0, zero_mem _, by rw [map_zero, norm_zero]; positivity, 0, rfl, zero_mem _, by
          rw [mul_zero, sub_zero, sub_zero]; exact lt_add_of_le_of_pos (small U i fin level (on.mono fun _ => And.left)) pε⟩,
      s.op_eq (deg j) fun u i => Setup.tame_div (MvPolynomial.mem_supported.1 (h.1 j) i), s.fits F dim Z.2 F.fits] with T based eq fits fit R one x N big y scale c c' χ t near
    have := near.nonneg; have := κ.one_le; have pR := inv_pos.2 (one_pos.trans_le one)
    refine ⟨thick_top.additive_op t.1 _ |>.mono (by simp), by positivity, fun {M} lies => ?_⟩
    have := (congrArg (|· M|) (eq pR t)).ge.trans (based fit R one x N (fits fit R one x N big y).2 scale 1 one_pos (dom_nef (zero_mem _) (by rw [sub_zero]; exact (Push.inert T σ pR).sheaves.nef))
      t near le_rfl (by simp) lies)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, inv_pow, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at this
    exact this.trans_eq (by rw [e]; field_simp; ring)
  filter_upwards [eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun n => eventually_rich_atTop_swap (one k n)] with T all fit R one x N big y ε pε
  have := κ.one_le
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (show 0 < ε / (κ.K * R ^ d) by positivity)
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' ((Nat.one_le_floor_iff N).2 big)
  have lo := Nat.floor_le (zero_le_one.trans big); have hi := Nat.lt_floor_add_one N
  rw [e, Nat.cast_succ] at lo hi
  refine (all k n).mono fun j h c c' χ t near => (h fit R one x N big y lo t near).of_le (mul_le_mul_of_nonneg_right ?_ near.nonneg)
  grw [small, ← show N / 2 ≤ k + 1 by linarith [k.cast_nonneg (α := ℝ)]]; apply le_of_eq; field_simp

end FormsAsCovers.Summit.Exact
