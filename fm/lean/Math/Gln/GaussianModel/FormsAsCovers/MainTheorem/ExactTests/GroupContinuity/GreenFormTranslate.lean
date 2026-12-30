import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.SmallConstantBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.LongComplexes

noncomputable section
namespace FormsAsCovers.Summit.Exact.Slope
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True (wider Sound Level Freezes frozen)
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
open Steady (Weak Twin back big)
variable {P Y : Type} [Divisors P] [Divisors Y] {n m q N : ℕ} [Grand.HasField n] {pr : P → Graph.Pair n} {κ : TheoryConstantsCost} {z V W : P → ℝ} {ρ σ : Y → P × ℝ} {R ε : ℝ}
  {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ Z' V' : Up P → ℝ} {π : Patches (Up P)}

structure Moved (pr : P → Graph.Pair n) (g : GL (Fin n) Grand.𝔸) (ρ σ : Y → P × ℝ) : Prop where
  left : Pulls ρ
  right : Pulls σ
  takes (y) : Takes pr g (ρ y).1 (σ y).1
  line (y) : (σ y).2 = (ρ y).2

variable (κ R F Z' ρ σ) in
def paired : Filter (Sheaves Y) :=
  (whole Y).rich ⊓ 𝓟 {T | Fit κ T ∧ R • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ ρ ∈ T.Nef ∧ R • T.H - (F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ ∈ T.Nef}

instance : CountableInterFilter (paired κ ρ σ R F Z') := inferInstanceAs (CountableInterFilter (_ ⊓ _))

theorem paired_le_whole_rich : paired κ ρ σ R F Z' ≤ (whole Y).rich := inf_le_left

theorem eventually_fit_paired : ∀ᶠ T in paired κ ρ σ R F Z', Fit κ T := eventually_inf_principal.2 (.of_forall fun _ => And.left)

theorem paired_both {Φ : _ → Prop} (one : 1 ≤ R) (h : ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ ρ) ⊓ fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ), Φ x) :
    ∀ᶠ T in paired κ ρ σ R F Z', Φ ⟨T, R, one⟩ := eventually_inf_principal.2 ((fitted_both h).mono fun _ h k => h k.1 R one k.2.1 k.2.2)

theorem paired_left {Φ : _ → Prop} (one : 1 ≤ R) (h : ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ ρ), Φ x) : ∀ᶠ T in paired κ ρ σ R F Z', Φ ⟨T, R, one⟩ :=
  paired_both one (h.filter_mono inf_le_left)

theorem paired_right {Φ : _ → Prop} (one : 1 ≤ R) (h : ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ), Φ x) : ∀ᶠ T in paired κ ρ σ R F Z', Φ ⟨T, R, one⟩ :=
  paired_both one (h.filter_mono inf_le_right)

variable (h : Frames κ F Z τ z V W Z')
include h

theorem exists_twin {U : Ultrafilter Y} (r : Pulls ρ) (s : Pulls σ) (pR : 0 < R) (ez : ∀ y, F.z (.of (σ y)) = F.z (.of (ρ y))) (pos : ∀ᶠ y in U, 0 < F.z (.of (ρ y))) :
    ∃ B : Twin (big (wider F) Z 0) U (Inert.of ∘ ρ) (Inert.of ∘ σ),
      ∀ {θ ξ a}, B.Close θ ξ a → Weak a (paired κ ρ σ R F Z') U (F.z ∘ Inert.of ∘ ρ) (F.z ∘ Inert.of ∘ ρ) (back R ρ θ - back R σ ξ) :=
  (Steady.exists_twin (F := big (wider F) Z 0) (Q := F.z ∘ Inert.of) (𝓣 := paired κ ρ σ R F Z') h.dim pR (Pulls.of.div F.dom.div) (fun _ _ => le_rfl) paired_le_whole_rich r s ez (funext ez) (by
    have more := Pulls.of (h.dom _ (.inl rfl)).2
    refine eventually_inf_principal.2 (((eventually_nef (Y := whole Y) (r more)).and (eventually_nef (Y := whole Y) (s more))).mono fun T x k => ?_)
    exact ⟨k.1, by convert add_mem k.2.1 x.1 using 1; ext; simp; ring, by convert add_mem k.2.2 x.2 using 1; ext; simp; ring⟩) pos).imp fun _ e _ _ _ => (congrFun₃ e _ _ _).mp

theorem normOn_back {θ A} (s : Pulls σ) (b : Bounded (wider F) θ A) : ∀ᶠ x in fitted κ ((F.H ∘ Inert.of + Z' ∘ Inert.of) ∘ σ), NormOn x.T (fun _ => True) (back x.R σ θ) A :=
  (h.unit s (True.Wall.theories_wider (F := F) b.norm)).mono fun x k c χ t M _ => by
    rw [← back_eq (T := x.T) (F := F) (p := inv_pos.2 (one_pos.trans_le x.one)) b.mem, ← Push.op_eq]; exact (k.1 thick_top (Push.isTest.2 t)).le trivial

variable {r : Up P → Up P} {Det : Up P → ℂ → ℝ → Prop} {full : Prop} (leaf : Leaf (wider F) Z τ V' (W ∘ down) π N m r Det full)
  (steady : (Steady.Moves leaf.L N fun x => (pr (down x)).chain) ∧ Steady.Rounds leaf.L π F.H ∧ F.z = leaf.L.z) (sound : Sound q (wider F) Z τ V' (W ∘ down) (point (V ∘ down) coord) π κ.K)
  (wide : (2 : ℝ) • V ∘ down + F.z ≤ V') (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q)
include steady sound wide same

theorem exists_close (pε : 0 < ε) : ∃ δ > 0, ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ {Y : Type} [Divisors Y] {ρ σ : Y → P × ℝ}, Moved pr g ρ σ →
    ∀ {U : Ultrafilter Y} (B : Twin (big (wider F) Z 0) U (Inert.of ∘ ρ) (Inert.of ∘ σ)) {i η} {G : List (Norm.Term (wider F) (m + 1))}, η ≤ δ →
      Level (wider F) (W ∘ down) i (U.map (Inert.of ∘ ρ)) → (∀ᶠ y in U, 0 < V (ρ y).1) →
      (∀ U, Level (wider F) (W ∘ down) i U → (∀ᶠ p in U, F.z p ≤ 2 * V' p) → Freezes leaf.A leaf.ω U η G) →
        B.Close (frozen (U.map (Inert.of ∘ ρ)) G) (frozen (U.map (Inert.of ∘ σ)) G) ε := by
  let := leaf.finite; have := rate_pos (F := wider F)
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, ε = δ * (4 * rate (wider F) ^ (m + 1) + 3) := ⟨ε / (4 * rate (wider F) ^ (m + 1) + 3), by positivity, by field_simp⟩
  obtain ⟨_, covers⟩ := leaf.tubed.covers
  refine ⟨_, half_pos pδ, (steady.1 _ (Eventually.and Steady.eventually_slight (eventually_all.2 fun k => Steady.eventually_bandForm_continuous (H := 0) (leaf.charted.slender k) (leaf.charted.fit k)
    leaf.charted.one (leaf.shape k).choose_spec sound.toRapid (by rintro x _ ⟨γ, i, _, _, -, rfl⟩; exact leaf.fixes k γ i x.1) (covers k) (leaf.atlas k).domain (leaf.uniform k)
    (fun x i => (((leaf.f k).smooth i.2).continuousAt.comp continuousAt_fst).continuousWithinAt) (steady.2.1 (F := big (wider F) Z 0) steady.2.2 (by simp)) pδ))).mono
    fun g near mem Y _ ρ σ moved U twin i η G late level on freezes => ?_⟩
  obtain ⟨a, ⟨slight, close⟩, turns⟩ := near mem
  replace turns := turns (ρ := Inert.of ∘ ρ) (σ := Inert.of ∘ σ) (moved.takes · |>.1)
  replace same y := same _ _ (moved.takes y).2
  have ez y : F.z (.of (σ y)) = F.z (.of (ρ y)) := by rw [h.fibre]; exact (same y).1
  have carries k : Steady.Carries (leaf.A k) (Inert.of ∘ ρ) (Inert.of ∘ σ) a ∧ Steady.Carries (leaf.A k) (Inert.of ∘ σ) (Inert.of ∘ ρ) a⁻¹ := by
    simp only [Steady.Carries, (leaf.atlas k).labels]; exact ⟨(turns.2 _ · · |>.1), (turns.2 _ · · |>.2)⟩
  have level' : Level (wider F) (W ∘ down) i (U.map (Inert.of ∘ σ)) := (eventually_map.1 level).mono fun y p => by
    show _ * F.z (.of (σ y)) < W (σ y).1 ∧ W (σ y).1 ≤ _ * F.z (.of (σ y))
    rw [ez, (same y).2.2]; exact p
  have below (x : Up P) (p : 0 < V (down x)) : F.z x ≤ 2 * V' x ∧ 0 < V' x := by
    have a : 2 * V (down x) + F.z x ≤ V' x := wide x; have b : 0 ≤ F.z x := F.nonneg x
    constructor <;> linarith
  obtain ⟨a₁, b₁⟩ := eventually_and.1 (show ∀ᶠ p in U.map (Inert.of ∘ ρ), F.z p ≤ 2 * V' p ∧ 0 < V' p from on.mono fun y => below (.of (ρ y)))
  obtain ⟨a₂, b₂⟩ := eventually_and.1 (show ∀ᶠ p in U.map (Inert.of ∘ σ), F.z p ≤ 2 * V' p ∧ 0 < V' p from on.mono fun y p => below (.of (σ y)) (p.trans_eq (same y).2.1.symm))
  obtain ⟨⟨-, z₁, f₁⟩, -, z₂, f₂⟩ := And.intro (freezes _ level a₁) (freezes _ level' a₂)
  by_cases! e : ∃ k, ∃ x ∈ (leaf.A k).Ω, (leaf.A k).Converges (U.map (Inert.of ∘ ρ)) x
  · obtain ⟨k, x, inΩ, conv⟩ := e
    exact close k twin (carries k).1 turns.1 conv inΩ ⟨level, b₁⟩ ⟨level', b₂⟩ (fun y i c => (f₁ k y i c).imp fun _ => .imp_right (·.of_le late))
      fun y i c => (f₂ k y i c).imp fun _ => .imp_right (·.of_le late)
  rw [z₁ (⟨level.pos, e ·⟩), z₂ fun k => ⟨level'.pos, fun x i conv =>
    e k _ ((leaf.atlas k).domain ▸ Steady.move_mem (a.isUnit_nonsing_inv_det slight.unit) ((leaf.atlas k).domain ▸ i)) ((carries k).2.converges conv)⟩]
  exact twin.of_norm (zero_mem _) (zero_mem _) (by simp only [map_zero, norm_zero, add_zero]; positivity)

set_option maxHeartbeats 400000 in
theorem eventually_green (pε : 0 < ε) : ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ᶠ l : ℕ in atTop, ∀ {c : (wider F).coords} {G : List (Norm.Term (wider F) (m + 1))},
    F.z * c.1 = trim F.z (W ∘ down) (point (V ∘ down) coord) l →
      (∀ k < 2 * l + 5, ∀ U, Level (wider F) (W ∘ down) k U → (∀ᶠ p in U, F.z p ≤ 2 * V' p) → Freezes leaf.A leaf.ω U (1 / (l + 2)) G) →
      ∀ {Y : Type} [Divisors Y] {ρ σ : Y → P × ℝ}, Moved pr g ρ σ → ∀ R ≥ 1,
        ∀ᶠ T in paired κ ρ σ R F Z', IsBoundedBySlope T (W ∘ Prod.fst ∘ ρ ⊔ 0) (back R ρ (Norm.poly c G) - back R σ (Norm.poly c G)) (3 * ε) := by
  obtain ⟨δ, pδ, close⟩ := exists_close h leaf steady sound wide same pε
  refine close.mono fun g close mem => (True.eventually_inv pδ).mono fun l late c G eq freezes Y _ ρ σ moved R one => ?_
  rw [pow_one] at late
  replace same y := same _ _ (moved.takes y).2
  have ez y : F.z (.of (σ y)) = F.z (.of (ρ y)) := by rw [h.fibre]; exact (same y).1
  have pR := inv_pos.2 (one_pos.trans_le one); have u₁ := Pulls.of.comp moved.left; have u₂ := Pulls.of.comp moved.right
  obtain ⟨v, dv, e₁⟩ : ∃ v ∈ (whole Y).Div, ∀ y, v y = R⁻¹ * (F.z * c.1) (.of (ρ y)) := ⟨_, Submodule.smul_mem _ R⁻¹ (u₁.div (Setup.tame_div c.2.one)), fun _ => rfl⟩
  have e₂ y : v y = R⁻¹ * (F.z * c.1) (.of (σ y)) := by
    rw [e₁, eq]; exact congr(R⁻¹ * min (max (min $(moved.line y) $((same y).2.1)) 0) (max ((2 * l + 4) * $(ez y) - $((same y).2.2)) 0)).symm
  obtain ⟨ι, _, f, Q, polys, poly, value⟩ : ∃ (ι : Type) (_ : Fintype ι) (f : ι → (wider F).coords) (Q : ι → Tests.Poly (Up P)), (∀ k, Q k ∈ (wider F).polys) ∧
      Norm.poly c G = ∑ k, X ((wider F).z * (c * f k).1) * Q k ∧ ∀ U, frozen U G = ∑ k, Near.Arch.value U (f k) • Q k :=
    ⟨Fin G.length, inferInstance, (G[·.1].f), fun k => ∏ i, X (G[k.1].u i).1, fun _ => prod_mem fun _ _ => Setup.X_mem (Subtype.prop _), by rw [Norm.poly, ← Fin.sum_univ_fun_getElem],
      fun U => by rw [frozen, ← Fin.sum_univ_fun_getElem]⟩
  have first {φ : Y → P × ℝ} (s : Pulls φ) (e : ∀ y, v y = R⁻¹ * (F.z * c.1) (.of (φ y))) (k) :
      v * (f k).1 ∘ Inert.of ∘ φ ∈ (whole Y).Div ∧ back R φ (X ((wider F).z * (c * f k).1)) = X (v * (f k).1 ∘ Inert.of ∘ φ) := by
    rw [show v * (f k).1 ∘ Inert.of ∘ φ = R⁻¹ • ((wider F).z * (c * f k).1) ∘ Inert.of ∘ φ from funext fun y => by rw [Pi.mul_apply, e, mul_assoc]; exact congrArg (R⁻¹ * ·) (mul_assoc ..)]
    exact ⟨Submodule.smul_mem _ _ ((Pulls.of.comp s).div (Setup.tame_div (c * f k).2.one)), MvPolynomial.rename_X ..⟩
  have pos : 0 ≤ F.z * c.1 := eq ▸ sound.tidy.trim_nonneg l
  have less y : v y ≤ (F.z * c.1) (.of (ρ y)) := (e₁ y).trans_le (mul_le_of_le_one_left (pos _) (inv_le_one_of_one_le₀ one))
  obtain ⟨B, pB, bdd⟩ := c.2.bdd
  choose A norm using fun k => bounded_of_mem (polys k)
  have := slants_of_weak (𝓣 := paired κ ρ σ R F Z') (z := F.z ∘ Inert.of ∘ ρ) (Z := W ∘ Prod.fst ∘ ρ ⊔ 0)
    (f := Sum.elim (fun k => (f k).1 ∘ Inert.of ∘ ρ) fun k => (f k).1 ∘ Inert.of ∘ σ) (Q := Sum.elim (fun k => back R ρ (Q k)) fun k => -back R σ (Q k))
    paired_le_whole_rich eventually_fit_paired pε dv (sup_div (u₁.div sound.band.dW) (zero_mem _)) (fun y => (mul_nonneg pR.le (pos _)).trans (e₁ y).ge)
    (fun y => (less y).trans (eq.trans_le (inf_le_left.trans sound.tidy.le) _)) pB
    (fun y => (less y).trans ((mul_le_mul_of_nonneg_left (le_of_abs_le (bdd _)) (F.nonneg _)).trans (mul_comm ..).le))
    (Sum.rec (first moved.left e₁ · |>.1) (first moved.right e₂ · |>.1)) ?_ fun U on => ?_
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_neg, sum_neg_distrib, ← sub_eq_add_neg, poly, map_sum, map_mul (back _ _), (first moved.left e₁ _).2,
      (first moved.right e₂ _).2] using this
  · rintro (k | k)
    exacts [⟨_, (norm k).nonneg, paired_left one (normOn_back h moved.left (norm k))⟩,
      ⟨_, (norm k).nonneg, (paired_right one (normOn_back h moved.right (norm k))).mono fun _ h _ _ t _ i => by simpa using h t i⟩]
  replace on := on.mono fun y p => show 0 < V (ρ y).1 ∧ W (ρ y).1 < (2 * l + 4) * F.z (.of (ρ y)) by
    have := p.trans_le (less y); rw [eq] at this; simp only [trim, point, Pi.inf_apply, Pi.sup_apply, Pi.zero_apply, lt_min_iff, lt_max_iff, lt_irrefl, or_false] at this
    exact ⟨this.1.2, sub_pos.1 this.2⟩
  refine ⟨Sum.elim (fun k => Near.Arch.value (U.map (Inert.of ∘ ρ)) (f k)) fun k => Near.Arch.value (U.map (Inert.of ∘ σ)) (f k), ?_, fun η pη => ?_⟩
  · obtain ⟨i, -, lt, level⟩ := True.exists_level (F := wider F) (W := W ∘ down) (U := U.map (Inert.of ∘ ρ)) (l := 0) (L := 2 * l + 4) (on.mono fun y p =>
      ⟨by simpa using! (mul_pos two_pos p.1).trans_le (h.le _), mod_cast p.2.le⟩)
    obtain ⟨twin, weak⟩ := exists_twin h (U := U) moved.left moved.right (one_pos.trans_le one) ez level.pos
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_neg, sum_neg_distrib, ← sub_eq_add_neg, value, map_sum, map_smul] using
      weak (close mem moved twin late level (on.mono fun _ => And.left) (freezes i (by omega)))
  have near (U : Ultrafilter (Up P)) : ∀ᶠ p in (wider F).near (wider F).z U, ∀ k, |(f k).1 p - Near.Arch.value U (f k)| ≤ η :=
    eventually_all.2 fun k => tendsto_value U (f k) (Metric.closedBall_mem_nhds _ pη)
  obtain ⟨⟨E, d, le, sub⟩, E', d', le', sub'⟩ := And.intro (near (U.map (Inert.of ∘ ρ))) (near (U.map (Inert.of ∘ σ)))
  refine ⟨_, Space.inf_div (u₁.div d) (u₂.div d'), ((eventually_map.1 le).and (eventually_map.1 le')).mono fun y p => le_min p.1 ((ez y).ge.trans p.2), fun y p q => ?_⟩
  rintro (k | k)
  exacts [sub _ p p (lt_min_iff.1 q).1 k, sub' _ (p.trans_eq (ez y).symm) (p.trans_eq (ez y).symm) (lt_min_iff.1 q).2 k]

end FormsAsCovers.Summit.Exact.Slope
