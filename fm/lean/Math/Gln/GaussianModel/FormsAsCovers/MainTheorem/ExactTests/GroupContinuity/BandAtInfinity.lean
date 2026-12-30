import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.AlmostContinuity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.Remainder

noncomputable section
namespace FormsAsCovers.Summit.Exact.Steady
open Finset Filter Topology FormsAsCovers.Infinity FormsAsCovers.Infinity.Norm.Setup FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Infinity.True hiding Fit Pulls HasNormsOnClassAndDivisor
open FormsAsCovers.Infinity.True.Single
open Real (exp)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Near.Copy (whole)
open MvPolynomial (X)
variable {P : Type} [Divisors P] {n m q N : ℕ}

theorem cls_built {F : Setup (whole P)} {Z τ V W D π K ζ L} {Good : Norm.Term F (m + 1) → Prop} (sound : Sound q F Z τ V W D π K) (built : IsBuilt Good Z W D π ζ) (e : D =ᶠ[L] 0) (j) :
    F.cls L (ζ j) = 0 := by
  obtain ⟨l, -, _, -, eq, ⟨g, G, eg, -, rfl⟩, -⟩ := built.choose_spec.2 j
  obtain ⟨d, ed, -, dom⟩ := sound.cutoff l
  have zero : F.z * g.1 =ᶠ[L] 0 := eg ▸ e.mono fun p e => by simp [Near.Arch.trim, e]
  rw [ed, ← eg] at dom
  rw [eq, map_add, map_sub, Norm.cls_poly, List.sum_eq_zero (List.forall_mem_map.2 fun a _ => by
    rw [← co_apply, Near.Arch.cls_zero (v := F.z * (g * a.f).1) (zero.mono fun p e => (mul_assoc ..).symm.trans (mul_eq_zero_of_left e _)) (g * a.f).2.one, zero_mul])]
  simp [Patches.upto, sound.cycle_zero e (sound.tidy.tame_patch _), sound.cycle_zero zero (MvPolynomial.X_mem_supported.1 (dom _).mem)]

variable [Grand.HasField n] {pr : P → Graph.Pair n} {κ : TheoryConstantsCost} {F : Setup (whole (Up P))} {Z : (whole (Up P)).Convex} {τ V' Z' : Up P → ℝ} {z V W : P → ℝ}

set_option maxHeartbeats 800000 in
theorem exists_shallow {π r Det full ζ} {Good : Norm.Term (wider F) (m + 1) → Prop} (h : Frames κ F Z τ z V W Z') (leaf : Leaf (wider F) Z τ V' (W ∘ down) π N m r Det full) (all : full)
    (steady : (Moves leaf.L N fun x => (pr (down x)).chain) ∧ Rounds leaf.L π F.H ∧ F.z = leaf.L.z) (sound : Sound q (wider F) Z τ V' (W ∘ down) (point (V ∘ down) coord) π κ.K)
    (built : IsBuilt Good Z (W ∘ down) (point (V ∘ down) coord) π ζ) (computes : Computes m leaf.A τ V' (W ∘ down) (point (V ∘ down) coord) leaf.ω ζ) (polys : ∀ j, ζ j ∈ (wider F).polys)
    (wide : (2 : ℝ) • V ∘ down + (2 : ℝ) • F.z ≤ V') (same : ∀ p q, (pr p).det = (pr q).det → z p = z q ∧ V p = V q ∧ W p = W q) {ε} (pε : 0 < ε) :
    ∀ᶠ g in 𝓝 1, g ∈ Grand.linearGL n → ∀ (Y : Type) [Divisors Y] (ρ σ : Y → P × ℝ), Exact.Pulls ρ → Exact.Pulls σ → (∀ y, Takes pr g (ρ y).1 (σ y).1 ∧ (σ y).2 = (ρ y).2) →
      ∀ C : Y → ℝ, IsConvex (-C) → (∀ y, 0 < C y → C y ≤ F.z (.of (ρ y))) → ∀ R > 0, ∀ k : ℕ, ∀ᶠ j in atTop, ∀ᶠ T in (whole Y).rich,
        Exact.Fit κ T ∧ T.Dom (1 / (k + 1)) (R⁻¹ • point (V ∘ down) coord ∘ Inert.of ∘ ρ) ∧ (∀ φ ∈ ({ρ, σ} : Set _), R • T.H - ((F.H + (k + 2 : ℝ) • Z.1) ∘ Inert.of) ∘ φ ∈ T.Nef) →
          NormNear T (F.z ∘ Inert.of ∘ ρ) C (back R ρ (ζ j) - back R σ (ζ j)) (ε / (k + 1)) := by
  let := leaf.finite; have := κ.one_le; have := local_to_sheaf_const_pos F; have := rate_pos (F := wider F); have := (wider F).K_pos
  have dear : 0 < linearApproxConst m (wider F) := by unfold linearApproxConst; positivity
  obtain ⟨B, pB, value⟩ := eventually_value leaf.charted leaf.shape sound built computes polys
  obtain ⟨δ, pδ, rfl⟩ : ∃ δ > 0, ε = δ * (2 * κ.K * (fee F * (4 * rate (wider F) ^ (m + 1) + 3) + 12)) := ⟨ε / _, by positivity, (div_mul_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨⟨L, deep⟩, _, covers⟩ := And.intro (((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const four_pos)).const_mul B).eventually_le_const
    (u := δ) (by rwa [mul_zero])).exists leaf.tubed.covers
  obtain ⟨d, ed, base, -⟩ := sound.cutoff L
  choose Δ expands parts using leaf.shifts all
  refine (steady.1 _ (Eventually.and eventually_slight (eventually_all.2 fun k => (eventually_bandForm_continuous (H := 0) (leaf.charted.slender k) (leaf.charted.fit k) leaf.charted.one (leaf.shape k).choose_spec
    sound.toRapid (by rintro x _ ⟨γ, i, _, _, -, rfl⟩; exact leaf.fixes k γ i x.1) (covers k) (leaf.atlas k).domain (leaf.uniform k)
    (fun x i => (((leaf.f k).smooth i.2).continuousAt.comp continuousAt_fst).continuousWithinAt) (steady.2.1 (F := big (wider F) Z 0) steady.2.2 (by simp)) pδ).and
    (eventually_rest (H := 0) (leaf.charted.slender k) (leaf.charted.fit k) leaf.charted.one (leaf.charted.narrow k) base sound.tame (expands k) (leaf.atlas k).domain (leaf.uniform k)
      leaf.charted.unique (parts k ((leaf.charted.slender k).inside (leaf.charted.fit k) leaf.pos)) pδ)))).mono fun g near mem Y _ ρ σ r s moved C concavity on R pR k => ?_
  obtain ⟨a, ⟨slight, close⟩, turns⟩ := near mem
  replace turns := turns (ρ := Inert.of ∘ ρ) (σ := Inert.of ∘ σ) (moved · |>.1.1)
  replace same y := same _ _ (moved y).1.2
  have ez y : F.z (.of (σ y)) = F.z (.of (ρ y)) := by rw [h.fibre]; exact (same y).1
  have eD : point (V ∘ down) coord ∘ Inert.of ∘ σ = point (V ∘ down) coord ∘ Inert.of ∘ ρ := funext fun y => congr(max (min $((moved y).2) $((same y).2.1)) 0)
  have carries k : Carries (leaf.A k) (Inert.of ∘ ρ) (Inert.of ∘ σ) a ∧ Carries (leaf.A k) (Inert.of ∘ σ) (Inert.of ∘ ρ) a⁻¹ := by
    simp only [Carries, (leaf.atlas k).labels]; exact ⟨(turns.2 _ · · |>.1), (turns.2 _ · · |>.2)⟩
  have pk : 0 < δ / (k + 1) := by positivity
  obtain ⟨η, pη, half, tiny⟩ := ((eventually_le_nhds (half_pos pδ)).and
    ((Continuous.tendsto' (f := fun η : ℝ => 4 * η * ((L + 2) ^ q * linearApproxConst m (wider F))) (by fun_prop) 0 0 (by simp)).eventually_le_const pk)).exists_gt
  refine ((value k _ pk).and (computes L η pη)).mono fun j ⟨value, green⟩ => eventually_inf_principal (s := {T : Tests.Sheaves Y | _}).1 ?_
  generalize e : (whole Y).rich ⊓ 𝓟 _ = 𝓣
  have : CountableInterFilter 𝓣 := e ▸ inferInstance
  obtain ⟨rich, above⟩ := (le_inf_iff.1 e.ge).imp_right le_principal_iff.1
  rw [show δ * _ / (k + 1) = letI b := 1 / (k + 1) * fee F * (δ * (4 * rate (wider F) ^ (m + 1) + 3)) + 12 * (δ / (k + 1)); κ.K * (b + b) by ring]
  refine normNear_of_weak rich (Eventually.mono above fun _ => And.left) (by positivity) (Tests.Space.sup_div ((Exact.Pulls.of.comp r).div h.div) ((Exact.Pulls.of.comp s).div h.div)) concavity on
    fun U l all => ?_
  have pos := all.mono fun y p => p.1.trans_le (on y p.1)
  obtain ⟨B₀, e₀⟩ := exists_twin (F := big (wider F) Z 0) (Q := F.z ∘ Inert.of) (U := U) h.dim pR (Exact.Pulls.of.div F.dom.div) (fun _ _ => le_rfl) rich r s ez (funext ez) (by
    filter_upwards [above, rich (Tests.Space.eventually_nef (r (Exact.Pulls.of Z.2))), rich (Tests.Space.eventually_nef (s (Exact.Pulls.of Z.2)))] with T h x y
    have p := (Nat.cast_add_one_pos (α := ℝ) k).le
    exact ⟨h.1, by convert add_mem (h.2.2 ρ (.inl rfl)) (T.Nef.smul_mem p x) using 1; ext; simp; ring, by convert add_mem (h.2.2 σ (.inr rfl)) (T.Nef.smul_mem p y) using 1; ext; simp; ring⟩) pos
  have scales : B₀.Scales k := (exists_twin (F := long k (big (wider F) Z 0) Z) (Q := F.z ∘ Inert.of) (U := U) h.dim pR (Exact.Pulls.of.div F.dom.div) (fun _ _ => le_rfl) rich r s ez (funext ez)
    (Eventually.mono above fun T h => ⟨h.1, by convert h.2.2 ρ (.inl rfl) using 1; ext; simp; ring, by convert h.2.2 σ (.inr rfl) using 1; ext; simp; ring⟩) pos).imp fun _ e => e.trans e₀.symm
  refine (congrFun₃ e₀ _ _ _).mp ?_
  obtain off | pV := U.em fun y => F.z (.of (ρ y)) ≤ -2 * V (ρ y).1
  · have zero {U : Ultrafilter (Up P)} (off : ∀ᶠ x in U, F.z x ≤ -2 * V (down x)) : ‖(long k (wider F) Z).cls (F.near F.z U) (ζ j)‖ ≤ 0 := (norm_long (polys j)).trans <| norm_le_zero_iff.2 <|
      cls_built sound built ((near_of (F := F) (Submodule.smul_mem _ (-2) (pulls_down.div (div_of_concave h.concave))) off).mono fun x (p : 0 < -2 * V (down x)) =>
        max_eq_right (min_le_of_right_le (show V (down x) ≤ 0 by linarith))) j
    exact scales.of_norm (polys j) (polys j) ((add_le_add (zero (U := U.map (Inert.of ∘ ρ)) off)
      (zero (U := U.map (Inert.of ∘ σ)) (off.mono fun y p => (ez y).trans_le (p.trans_eq (congrArg _ (same y).2.1.symm))))).trans (by rw [add_zero]; positivity))
  have below (x : Up P) (p : ¬F.z x ≤ -2 * V (down x)) : F.z x < V' x := by have := wide x; dsimp at this; linarith
  have in₁ : ∀ᶠ p in U.map (Inert.of ∘ ρ), F.z p < V' p := pV.mono fun y => below (.of (ρ y))
  have in₂ : ∀ᶠ p in U.map (Inert.of ∘ σ), F.z p < V' p := pV.mono fun y p => below (.of (σ y)) fun q => p ((ez y).ge.trans (q.trans_eq (congrArg _ (same y).2.1)))
  obtain ⟨i, -, -, level⟩ := exists_level (F := wider F) (W := W ∘ down) (U := U.map (Inert.of ∘ ρ)) (l := 0) (L := l) ((all.and in₁).mono fun y p =>
    ⟨by simpa using (F.nonneg _).trans_lt (lt_of_lt_of_le p.2 (sound.depth.1 _)), (h.top _).trans (max_lt_iff.1 p.1.2).1.le⟩)
  have level' : Level (wider F) (W ∘ down) i (U.map (Inert.of ∘ σ)) := (eventually_map.1 level).mono fun y p => by
    show _ * F.z (.of (σ y)) < W (σ y).1 ∧ W (σ y).1 ≤ _ * F.z (.of (σ y))
    rw [ez, (same y).2.2]; exact p
  have fin : IsFinite (wider F) τ (U.map (Inert.of ∘ ρ)) := ⟨level.pos, l, all.mono fun _ h => (max_lt_iff.1 h.2).1⟩
  have fin' : IsFinite (wider F) τ (U.map (Inert.of ∘ σ)) := ⟨level'.pos, l, all.mono fun y h => (max_lt_iff.1 h.2).2.trans_eq (congrArg _ (ez y).symm)⟩
  have one := value fin level in₁; have two := value fin' level' in₂
  by_cases! e : ∃ k, ∃ x ∈ (leaf.A k).Ω, (leaf.A k).Converges (U.map (Inert.of ∘ ρ)) x
  swap
  · exact scales.of_norm (polys j) (polys j) ((add_le_add (one.1 (⟨level.pos, e ·⟩)) (two.1 fun k => ⟨level'.pos, fun x i conv =>
      e k _ ((leaf.atlas k).domain ▸ move_mem (a.isUnit_nonsing_inv_det slight.unit) ((leaf.atlas k).domain ▸ i)) ((carries k).2.converges conv)⟩)).trans
      (le_add_of_nonneg_of_le (by positivity) (by linarith)))
  obtain ⟨c, x, inΩ, conv⟩ := e
  obtain ⟨⟨θ, m₁, f₁, n₁⟩, ξ, m₂, f₂, n₂⟩ := And.intro (one.2 c x inΩ conv _ pη)
    (two.2 c _ ((leaf.atlas c).domain ▸ move_mem slight.unit ((leaf.atlas c).domain ▸ inΩ)) ((carries c).1.converges conv) _ pη)
  refine (congrArg₂ (B₀.Close · · _) (add_sub_cancel (X (point (V ∘ down) coord) * θ) _) (add_sub_cancel (X (point (V ∘ down) coord) * ξ) _)).mp (B₀.add ((congrFun₃ e₀ _ _ _).mpr ?_) ?_ le_rfl)
  · rw [map_mul, map_mul, show back R σ (X (point (V ∘ down) coord)) = back R ρ (X (point (V ∘ down) coord)) by simp only [back, MvPolynomial.rename_X, eD], ← mul_sub]
    refine Weak.mul ((congrFun₃ e₀ _ _ _).mp ((close c).1 B₀ (carries c).1 turns.1 conv inΩ ⟨level, in₁.mono fun p => (F.nonneg p).trans_lt⟩ ⟨level', in₂.mono fun p => (F.nonneg p).trans_lt⟩
      (f₁.mono half) (f₂.mono half))) (by positivity) (Eventually.mono above fun T p c χ t => ?_)
    rw [back, MvPolynomial.rename_X, mul_assoc, ← show T.price 1 = fee F from (Near.exists_bound _).choose_spec.2 T (p.1.rules.const.trans h.dim.symm)]
    exact Near.isTest_of_dom (Tests.Sheaves.thick_liesOn _) t (by positivity) p.2.1
  obtain far | lt := le_or_gt L i
  · have rest {θ} (a : θ ∈ (wider F).polys) := sub_mem (polys j) (mul_mem (X_mem sound.tame) a)
    exact scales.of_norm (rest m₁) (rest m₂) ((add_le_add n₁ n₂).trans (by dsimp at deep; grw [show -(i : ℝ) ≤ -L by gcongr, neg_div, deep]; linarith))
  have ready {U θ} (fin : IsFinite (wider F) τ U) (level : Level (wider F) (W ∘ down) i U) (on : ∀ᶠ p in U, F.z p < V' p) has :
      IsValue i (ζ j) θ η V' (W ∘ down) (point (V ∘ down) coord) (leaf.A c) (leaf.ω c) d U :=
    have top {L : ℕ} (lt : i < L) := level.mono fun p h => h.2.trans (mul_le_mul_of_nonneg_right (show (i + 1 : ℝ) ≤ L from mod_cast lt) (F.nonneg p))
    ⟨level, on.mono fun p => (F.nonneg p).trans_lt, ed ▸ sound.tidy.trim_eq (by simpa using top (lt.trans L.lt_succ_self)), has, (green U fin ((on.mono fun _ => le_of_lt).and (top lt))).2 c⟩
  exact B₀.mono ((close c).2 scales (carries c).1 conv inΩ eD (polys j) (ready fin level in₁ f₁) (ready fin' level' in₂ f₂)) (by linarith)

end FormsAsCovers.Summit.Exact.Steady
