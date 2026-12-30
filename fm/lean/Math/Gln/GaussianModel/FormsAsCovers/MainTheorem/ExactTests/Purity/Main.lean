import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.EdgeVanishing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.InvertibleLocus

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves Exact.Pure
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P Y : Type} [Divisors P] [Divisors Y] {κ : TheoryConstantsCost} {n m q : ℕ} {z V W : P → ℝ} {ζ : Class P} {σ : Y → P × ℝ}

variable (ζ z V) in
structure Class.Purity (H Z : P × ℝ → ℝ) (κ : TheoryConstantsCost) (m : ℕ) where
  ν : ℕ → Tests.Poly (P × ℝ)
  Z₀ : P × ℝ → ℝ
  fibre : z ∘ Prod.fst ∈ (whole (P × ℝ)).Div ∧ 0 ≤ z
  base : IsPureBase z V Z₀
  valid (j) : (ν j).IsHomogeneous m ∧ ν j ∈ MvPolynomial.supported ℝ (whole (P × ℝ)).Div
  pole (Y : Type) [Divisors Y] (σ : Y → P × ℝ) : Pulls σ → ∀ j, rename (· ∘ σ) (ν j) ∈ (whole Y).null (-Prod.snd ∘ σ)
  norm : ∃ B ≥ 0, ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ), R • T.H - (H + Z) ∘ σ ∈ T.Nef →
    ∀ j, NormOn T (fun _ => True) (rename (· ∘ σ) (ν j)) (B * R ^ m)
  lean : ∃ B > 0, ∀ (l : ℕ) (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → ∀ C : Y → ℝ, IsConvex (-C) →
    (∀ y, 0 < C y → (σ y).2 + z (σ y).1 < V (σ y).1 ∧ C y ≤ V (σ y).1 - l * z (σ y).1) → ∀ᶠ T in (whole Y).rich, Fit κ T →
      ∀ R ≥ (1 : ℝ), ∀ n ≥ (1 : ℝ), R • T.H - (H + Z + n • Z₀) ∘ σ ∈ T.Nef → ∀ R₀ ≥ (1 : ℝ), R₀ • T.H - (fun y => H ((σ y).1, 0)) ∈ T.Nef →
        ∀ t > 0, T.Dom t (Line.pt ∘ σ) → ∀ ε > 0, ∀ᶠ j in atTop,
          NormLocal T C (rename (· ∘ σ) (ζ.line V j - X (z ∘ Prod.fst) * ν j)) (B * (R₀ ^ m * t + R ^ (m + 1) * Real.exp (-l / 4) / n)) ε

def Class.Purity.mono {H H' Z Z'} (x : IsConvex (H' - H)) (y : IsConvex (Z' - Z)) (h : ζ.Purity z V H Z κ m) : ζ.Purity z V H' Z' κ m :=
  { h with
    norm := h.norm.imp fun _ => .imp_right fun k Y _ σ s => by
      filter_upwards [k Y σ s, eventually_nef (Y := whole Y) (s (x.add y))] with T k u fit R one a
      exact k fit R one (by convert add_mem a u using 1; ext; dsimp; ring)
    lean := h.lean.imp fun _ => .imp_right fun k l Y _ σ s C concavity on => by
      filter_upwards [k l Y σ s C concavity on, eventually_nef (Y := whole Y) (s (x.add y)), eventually_nef (Y := whole Y) ((Pulls.fst.comp s).line (zero_mem _) x)] with T k u v fit R one n big a R₀ two b
      exact k fit R one n big (by convert add_mem a u using 1; ext; dsimp; ring) R₀ two (by convert add_mem b v using 1; ext; dsimp; ring) }

theorem Class.Purity.small {H Z} (h : ζ.Purity z V H Z κ m) : ∃ B ≥ 0, ∀ ⦃Y : Type⦄ [Divisors Y] ⦃σ : Y → P × ℝ⦄, Pulls σ → ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ),
    R • T.H - (H + Z) ∘ σ ∈ T.Nef → ∀ r > 0, T.Dom r (fun y => z (σ y).1) → ∀ j, NormOn T (fun _ => True) (rename (· ∘ σ) (X (z ∘ Prod.fst) * h.ν j)) (B * R ^ m * r) := by
  obtain ⟨⟨B, pB, norm⟩, n, price⟩ := And.intro h.norm (price_exists_degreeNormBound_eq_pow κ.C)
  refine ⟨(2 * 1) ^ n * B, by positivity, fun Y _ σ s => (norm Y σ s).mono fun T k fit R one nef r pr dom j c χ t M _ => ?_⟩
  have := t.nonneg
  rw [map_mul (rename _), op_mul, MvPolynomial.rename_X]
  exact ((isTest_of_dom (c := B * R ^ m * c) thick_top ⟨thick_top.additive_op t.1 _, by positivity, fun _ => k fit R one nef j t trivial⟩ pr dom).le trivial).trans
    (by rw [price T fit.rules.const]; linarith)

theorem fibre_away {T : Sheaves Y} {z : Y → ℝ} {c χ M} (fit : Fit κ T) (e : T.Eff z) (t : T.IsTest (fun _ => True) c χ) (h : T.mass (T.cone z M) = 0) (θ) : T.op (X z * θ) χ M = 0 := by
  obtain ⟨⟨R, one, dom⟩, a, norm⟩ := And.intro (Sheaves.exists_dom e.1) (exists_normLE (MvPolynomial.aeval T.log θ))
  obtain ⟨δ, zero, pδ, le⟩ := (Eventually.and (isAway_of fit e h) (Ioc_mem_nhdsGT (inv_pos.2 (one_pos.trans_le one)))).exists
  refine abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right ((abs_mul_le_cone (Q := fun _ => True) (Θ := θ) (fun _ _ t _ m => (norm thick_top t).le m) e pδ
    ((dom.smul ((abs_of_pos pδ).trans_le le)).mono inv_mul_le_one) t trivial).trans_eq (by rw [zero, mul_zero])) pδ)

theorem fibre_null {u : P → ℝ} (up : IsConvex u) (dn : IsConvex (-u)) (θ) : X (u ⊔ 0) * θ ∈ (whole P).null (u ⊔ 0) := Ideal.mul_mem_right _ _ <| cls_eq_zero.1 <|
  (cls_congr (Y := whole P) (D := u ⊔ 0) (u := u ⊔ 0) (v := u) (fun _ p => max_eq_left (le_of_lt (by simpa using p))) (Space.mem_div (up.max .zero)) (Space.mem_div up)).trans
    (cls_flat ⟨⟨u, up, fun _ _ => rfl⟩, -u, dn, fun _ _ => rfl⟩ (Space.mem_div up))

theorem Class.IsValid.pole (v : ζ.IsValid m) (concavity : IsConvex (-V)) (s : Pulls σ) (j) : rename (· ∘ σ) (ζ.line V j) ∈ (whole Y).null (-Prod.snd ∘ σ) := by
  rw [Class.line, ← Class.pull_poly]
  refine multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun t i => Ideal.mul_mem_right _ _ (cls_eq_zero.1 ?_))
  have valid := (v.pull Pulls.fst).pull s j t i
  exact (cls_congr (v := 0) (fun y (p : 0 < -(σ y).2) => mul_eq_zero_of_right _ ((congrArg (min · _) (max_eq_right (min_le_of_left_le (neg_pos.1 p).le))).trans (min_eq_left (valid.1 y))))
    (valid.first (s.div (point_div (Pulls.fst.div (div_of_concave concavity)) True.unit_snd)) fun _ => le_max_right ..) (zero_mem _)).trans cls_zero

variable {t : ℕ → Term P} {l : ℕ → ℕ} {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)}

set_option maxHeartbeats 400000 in
theorem Stock.purity (h : Stock κ m q z V W ζ t l F Z τ Z' V' π) (ν : Series n m F.z (W ∘ down) (point (V ∘ down) coord) π (origin ∘ down)) {Z₀} (base : IsPureBase z V Z₀)
    (low : ζ.IsPureLow z V (F.H ∘ Inert.of) (Z' ∘ Inert.of) Z₀ κ (m + 1)) : ∃ p : ζ.Purity z V (F.H ∘ Inert.of + ν.H ∘ Inert.of) (Z' ∘ Inert.of) κ (m + 1), p.Z₀ = Z₀ := by
  have := κ.one_le; have := local_to_sheaf_const_pos F
  have cH := Pulls.of F.dom.convex; have cν := Pulls.of ν.convex; have cZ := Pulls.of (h.frames.dom _ (.inl rfl)).convex
  refine ⟨⟨fun j => rename (· ∘ Inert.of) (ν.upto j), Z₀, ⟨by have := Pulls.of.div F.dom.div; rwa [h.frames.fibre] at this, h.frames.nonneg⟩, base,
    fun j => ⟨(ν.homogeneous j).rename_isHomogeneous, MvPolynomial.mem_supported.2 fun _ x => ?_⟩, fun Y _ σ s j => ?_, ?_, ?_⟩, rfl⟩
  · classical
    obtain ⟨u, i, rfl⟩ := MvPolynomial.mem_vars_rename _ _ x; exact Pulls.of.div (MvPolynomial.mem_supported.1 (ν.mem j) i)
  · simp only [Series.upto, Series.term, map_sum, map_smul, map_mul, MvPolynomial.rename_X]
    exact sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ <| sum_mem fun d _ => Ideal.mul_mem_right _ _ <| cls_eq_zero.1 <| (cls_congr (v := 0) (fun y (p : 0 < -(σ y).2) =>
      mul_eq_zero_of_right _ ((congrArg (min · _) (max_eq_right (min_le_of_left_le (neg_pos.1 p).le))).trans (min_eq_left ((h.good i).valid.1 _))))
      (s.div (Pulls.of.div (div_of_dominates (ν.first i d)))) (zero_mem _)).trans cls_zero
  · obtain ⟨⟨B, pB, norms⟩, S, pS, total⟩ := And.intro ν.exists_norms (h.sound.exists_sum (ν.q * (m + 1)))
    refine ⟨S * (B * fee F ^ (m + 1)), by positivity, fun Y _ σ s => ?_⟩
    have pos (i : ℕ) : (0 : ℝ) < (i + 2) ^ ν.q := by positivity
    filter_upwards [fitted_iff.1 (h.frames.unit s (price_eventually_theory_constants_eq F)), eventually_nef (Y := whole Y) (s cν), eventually_nef (Y := whole Y) (s (cH.add cZ)),
      eventually_countable_forall.2 fun j => s.op_eq (ν.homogeneous j) fun _ i => MvPolynomial.mem_supported.1 (ν.mem j) i, eventually_countable_forall.2 fun i =>
        (eventually_all.2 fun d => push_dom s (pos i).le (ν.first i d) rfl).and (eventually_all.2 fun b => push_dom s (pos i).le (ν.slot i b) rfl)] with T price x y eq dom fit R one nef j c χ test M _
    obtain ⟨⟨price, -⟩, -⟩ := price fit R one (by convert add_mem nef x using 1; ext; dsimp; ring)
    replace nef : R • T.H - ν.H ∘ Inert.of ∘ σ ∈ T.Nef := by convert add_mem nef y using 1; ext; dsimp; ring
    have pR := one_pos.trans_le one
    have norm {i : ℕ} {u} (d : (Weighted.push ⟨T, R, one⟩ σ).sheaves.Dom ((i + 2) ^ ν.q * (R / R)) u) := price ▸ norms_X (by positivity) d
    have le := ((norms_sum (s := range j) fun i _ => ((norms (by positivity) fun b => norm ((dom i).2 b one nef)).2 fun d => norm ((dom i).1 d one nef)).smul (π.c i)).mono
      (b := S * (B * fee F ^ (m + 1))) (by grw [← total (range j), sum_mul, div_self pR.ne']; exact (sum_congr rfl fun _ _ => by rw [pow_mul]; ring).le) thick_top (Push.isTest.2 test)).le (M := M) trivial
    replace le := (congrArg (|· M|) (eq j (inv_pos.2 pR) test)).symm.trans_le le
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity), inv_pow, inv_mul_le_iff₀ (by positivity)] at le
    exact le.trans_eq (show _ * (_ * _ * T.mass M) = _ by ring)
  obtain ⟨⟨A, pA, low⟩, B, pB, deep⟩ := And.intro low (exists_deep h ν)
  refine ⟨(2 ^ κ.C) ^ 2 * (2 ^ κ.C * κ.K) ^ 2 * (A + B + 1), by positivity, fun L Y _ σ s C concavity on => ?_⟩
  obtain ⟨u, up, dn, eu⟩ := F.unit
  have s₀ := (Pulls.fst.comp s).line (zero_mem _)
  filter_upwards [low L Y σ s C concavity fun y p => (on y p).imp_right fun le => sub_pos.1 (p.trans_le le),
    deep s concavity fun y p => ⟨(on y p).1.trans_le' (le_add_of_nonneg_right (h.frames.nonneg _)), (h.inside p (on y p).2).1⟩, h.op_line s,
    eventually_countable_forall.2 fun j => s.op_eq ((MvPolynomial.isHomogeneous_X ℝ F.z).mul (ν.homogeneous j)) fun _ i =>
      MvPolynomial.mem_supported.1 (mul_mem (MvPolynomial.X_mem_supported.2 F.dom.div) (ν.mem j)) i,
    fitted_iff.1 (h.frames.unit s (F.rich (eventually_countable_forall.2 fun j => eventually_null (eu ▸ fibre_null up dn (ν.upto j)) F.dom.div))),
    (eventually_nef (Y := whole Y) (s cν)).and ((eventually_nef (Y := whole Y) (s (cH.add cZ))).and (eventually_nef (Y := whole Y) (s base.convex))),
    (eventually_nef (Y := whole Y) (s₀ cν)).and (eventually_nef (Y := whole Y) (s₀ cH))] with T low deep e₁ e₂ null ⟨x₁, x₂, x₃⟩ ⟨y₁, y₂⟩ fit R one N big nef R₀ large free r pr dom ε pε
  have pR := one_pos.trans_le one
  replace x₃ := T.Nef.smul_mem (zero_le_one.trans big) x₃
  have n₁ : R • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ ∈ T.Nef := by convert add_mem (add_mem nef x₁) x₃ using 1; ext; dsimp; ring
  have n₂ : R₀ • T.H - (fun y => F.H (.of ((σ y).1, 0))) ∈ T.Nef := by convert add_mem free y₁ using 1; ext; dsimp; ring
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (R ^ (m + 1 + 1) * (2 ^ κ.C) ^ 2 * (2 ^ κ.C * κ.K) ^ 2 * 3)
  filter_upwards [low fit R one N big (by convert add_mem nef x₁ using 1; ext; dsimp; ring) R₀ large n₂ r pr dom (R₀ ^ (m + 1) * r) (by positivity),
    deep fit one n₁ (by convert add_mem (add_mem nef x₂) x₃ using 1; ext; dsimp; ring) large n₂ (by convert add_mem free y₂ using 1; ext; dsimp; ring) pr dom η pη] with j low deep
  refine normLocal_of_one (fun {c χ M} test near lies => ?_) (by positivity)
  have := near.nonneg; have := T.mass_nonneg M
  have eq : T.op (rename (· ∘ σ) (ζ.line V j - X (z ∘ Prod.fst) * rename (· ∘ Inert.of) (ν.upto j))) χ M =
      R ^ (m + 1 + 1) * (Weighted.push ⟨T, R, one⟩ σ).sheaves.op ((ζ.pull down).poly (point (V ∘ down) coord) j - X F.z * ν.upto j) χ M := by
    have := congrFun (e₂ j (inv_pos.2 pR) test) M
    simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply]
    rw [e₁ j one M test, mul_sub]
    refine congrArg _ ((inv_mul_eq_iff_eq_mul₀ (by positivity)).1 (Eq.trans ?_ this.symm))
    rw [add_comm 1, inv_pow, map_mul (rename (· ∘ Inert.of)), MvPolynomial.rename_X, show F.z ∘ Inert.of = z ∘ Prod.fst from congrArg (· ∘ Inert.of) h.frames.fibre]; rfl
  grw [eq, abs_mul, abs_of_pos (by positivity), ← small, deep (a := (A * (R₀ ^ (m + 1) * r + R ^ (m + 1 + 1) * Real.exp (-L / 4) / N) + R₀ ^ (m + 1) * r) * c / R ^ (m + 1 + 1))
    test near (by positivity) (fun M on top => ?_) lies]
  · rw [← sub_nonneg]; field_simp; ring_nf; positivity
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, (null fit R one n₁).1 j ((Push.isTest.2 test).mono (by simp)) top, sub_zero, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  have := low test near on (by rw [Push.liesOn_comp, h.frames.fibre] at top; exact top)
  rwa [e₁ j one M test, abs_mul, abs_of_pos (by positivity)] at this

end FormsAsCovers.Summit.Exact
