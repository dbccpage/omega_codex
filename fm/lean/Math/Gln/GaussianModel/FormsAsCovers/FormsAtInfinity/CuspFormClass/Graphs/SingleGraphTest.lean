import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.PointClasses
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.FiniteDepthBounds
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Statement

namespace FormsAsCovers.Infinity.True.Single

open Tests Space Sheaves Filter Topology FormsAsCovers.Infinity.Norm Setup Near.Arch
open Near (Shallow Inherits)
open MvPolynomial (X)

variable {P ι : Type} {Y : Space P} {m n q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V V' W D C G S υ : P → ℝ} {a b c K : ℝ} {ζ ξ : ℕ → Tests.Poly P} {T : Sheaves P}

def Along (A : ι → Norm.Atlas n F.toFibre) (b : Finset ℂ) (δ : ℝ) (G : P → ℝ) : Prop :=
  ∀ p, 0 < G p → ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → ∃ c ∈ b, ‖detAt x - c‖ ≤ δ

def IsDeep (z υ V W S : P → ℝ) (l : ℕ) (G : P → ℝ) : Prop := ∀ p, 0 < G p → G p ≤ S p ∧ υ p < V p - z p ∧ l * z p < W p

structure HasGraph (F : Setup Y) (A : ι → Norm.Atlas n F.toFibre) (Long : Sheaves P → ℝ → Prop) (υ V W S : P → ℝ) (b : Finset ℂ) (ζ ξ : ℕ → Tests.Poly P) : Prop where
  exist : ∃ B, ∀ᶠ T in F.theories, ∀ s, Long T s → ∀ χ, T.IsTest (fun _ => True) 1 χ →
    ∃ t, IsGraph T F.z υ S ζ ξ χ t ∧ T.IsTest (T.LiesOn (F.z ⊓ S)) (B * s) t
  close : ∀ ε > 0, ∃ δ > 0, ∃ l, ∀ G, IsConcaveAtInfinity F.toFibre G → Along A b δ G → IsDeep F.z υ V W S l G → ∀ᶠ T in F.theories, ∀ s, Long T s → ∀ χ, T.IsTest (fun _ => True) 1 χ →
    ∀ t, IsGraph T F.z υ S ζ ξ χ t → T.IsTest (T.LiesOn (F.z ⊓ G)) (ε * s) (t - nearTest T ζ χ)

theorem ultra {x : ℕ → ℝ} (h : ∀ i : ℕ, |x i| ≤ a * (b + 1 / (i + 1)) * c) :
    Tendsto x (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) x)) ∧ |limUnder (hyperfilter ℕ) x| ≤ a * b * c := by
  have top := (((tendsto_one_div_add_atTop_nhds_zero_nat.const_add b).const_mul a).mul_const c).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at top
  have lim := tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map x)
    ((top.eventually_le_const (lt_add_one _)).mono fun i l => abs_le.1 ((h i).trans l))).imp fun _ => And.right)
  exact ⟨lim, le_of_tendsto_of_tendsto' lim.abs top h⟩

theorem le_of_errors {x : ℝ} (h : ∀ i : ℕ, |x| ≤ a * (b + 1 / (i + 1)) * c) : |x| ≤ a * b * c := by simpa only [tendsto_const_nhds.limUnder_eq] using (ultra h).2

theorem IsConcaveAtInfinity.abs_le_mul_mass_of_liesOn (h : IsConcaveAtInfinity F.toFibre C) (cτ : τ ∈ Y.Convex) (le : W ≤ τ) (pK : 0 ≤ K) (one : 1 ≤ c) (dG : G ∈ Y.Div) (mem : ∀ j, ζ j ∈ F.polys) (pa : 0 ≤ a) (i l₀ : ℕ)
    (deep : ∀ p, 0 < F.z p → 0 < G p → l₀ * F.z p < W p)
    (k : ∀ L : ℕ, ∀ᶠ j in atTop, ∀ l ≥ l₀, l < L → ∀ U, IsFinite F τ U → Level F W l U → (∀ᶠ p in U, 0 < F.z p ∧ 0 < G p) → HasScaleNormBound (wider F) Z U (ζ j) a (1 / (i + 1))) :
    ∀ᶠ T in F.theories, ∀ {s}, IsLong F τ W D (fun _ : _root_.Unit => c • Z.1) K T s → ∀ {χ t}, T.IsTest (fun _ => True) 1 χ → (∃ c, T.IsTest (fun _ => True) c t) →
      (∀ M, Tendsto (fun j => T.op (ζ j) χ M) (hyperfilter ℕ) (𝓝 (t M))) → ∀ {M}, T.LiesOn (F.z ⊓ C) M →
      (∀ N, Inherits T M N → T.LiesOn (F.z ⊓ C) N → T.LiesOn (F.z ⊓ G) N) → |t M| ≤ 2 * K ^ 2 * (a * (2 * s) + 1 / (i + 1)) * T.mass M := by
  filter_upwards [of_long fun N => IsConcaveAtInfinity.abs_le (F := long N (wider F) Z) (a := a / (N + 1) + 1 / (i + 1)) ⟨h.1, h.2⟩ cτ dG (fun j => polys_long (F := wider F) (mem j))
    (by positivity) pK fun L => (k L).mono fun j k U fin on =>
      let ⟨l, a, b, level⟩ := exists_level (F := F) ((fin.1.and on).mono fun p h => ⟨deep p h.1 h.2.1, (le p).trans h.2.2⟩)
      k l a b U fin level (fin.1.and (on.mono fun _ => And.left)) N] with T h s long χ t test ⟨_, bound⟩ lim M on cuts
  have pc := one_pos.trans_le one; have := T.mass_nonneg M
  obtain ⟨N, le, h⟩ := h s long.pos long.le_one (by simpa [pc.ne'] using (long.base ()).smul (c := c⁻¹) (a := 1) (by simpa [abs_of_pos pc] using inv_le_one_of_one_le₀ one))
  grw [h long.shallow test bound lim M on fun N i on => (cuts N i on).mono fun _ _ => min_le_right .., div_eq_mul_one_div a, le]

set_option maxHeartbeats 1600000 in
theorem IsShifted.hasGraph {A : ι → Norm.Atlas (m + 2) F.toFibre} {g : F.coords} {b B B₀ ω π} (h : IsShifted (F := wider F) Z τ W D S g ζ A b B ξ)
    (s : Sound q (wider F) Z τ V' W D π K) (pt : Pointwise m (wider F) Z τ V' W π (Follows A ω)) (computes : Computes (F := wider F) m A τ V' W D ω ζ) (part : V + F.z ≤ V')
    (near : IsNear F τ W D (fun _ : _root_.Unit => c • Z.1) π K B₀ ζ) (one : 1 ≤ c) (pK : 0 < K) (dom : Y.Dominates Z.1 D) (cτ : τ ∈ Y.Convex) (dV : V ∈ Y.Div)
    (cS : IsConcaveAtInfinity F.toFibre S) (below : S ≤ V - (2 : ℝ) • F.z) (unit : υ ∈ Y.Convex ∧ -υ ∈ Y.Convex) (eD : D = (υ ⊓ V) ⊔ 0) (eg : F.z * g.1 = D ⊓ F.z) :
    HasGraph F A (IsLong F τ W D (fun _ : _root_.Unit => c • Z.1) K) υ V W S b ζ ξ := by
  obtain ⟨B', pB', band⟩ := hasScaleNormBound_band s pt computes near.mem dom
  have pB := h.pos
  have cI : IsConcaveAtInfinity F.toFibre (inner F.z υ) := by
    convert isConcaveAtInfinity_sub_smul (F := F) (C := -((3 : ℝ) • υ)) (by simpa using Y.Convex.smul_mem three_pos.le unit.1) (-2) using 1; unfold inner; module
  have cO : IsConcaveAtInfinity F.toFibre (outer F.z υ) := by simpa [outer] using isConcaveAtInfinity_sub_smul (F := F) (C := (3 : ℝ) • υ) (by simpa using Y.Convex.smul_mem three_pos.le unit.2) 1
  have dz := F.dom.div; have dυ := Space.mem_div unit.1; have dI := cI.div; have dO := cO.div
  have top {p} (z : 0 < F.z p) (on : 0 < S p) : (0 : ℕ) * F.z p < W p ∧ F.z p ≤ V' p := by
    have := s.depth.1 p; have := part p
    replace on := on.trans_le (below p)
    dsimp at on this ⊢; push_cast; constructor <;> linarith
  have flat {U : Ultrafilter P} (out : ∀ᶠ p in U, 0 < outer F.z υ p ∧ υ p < V p - F.z p) : (wider F).cls (F.near F.z U) (X D) = 0 := by
    refine Flat.cls (F := wider F) (.congr ⟨semi_of_convex unit.1, semi_of_convex unit.2⟩ ?_) s.tame
    filter_upwards [near_of (F := F) (E := (3 : ℝ) • υ) (by divisor) (out.mono fun p h => (sub_pos.1 h.1).le),
      near_of (F := F) (E := V - υ) (by divisor) (out.mono fun p h => le_sub_comm.1 h.2.le)] with p a b
    rw [eD]; dsimp at a b ⊢; clear * - a b; grind
  have wrap {C G ζ a} (h : IsConcaveAtInfinity F.toFibre C) := h.abs_le_mul_mass_of_liesOn (Z := Z) (D := D) (G := G) (ζ := ζ) (a := a) cτ s.depth.2 pK.le one
  have key {ε} (pε : 0 < ε) : ∃ δ > 0, ∃ l, ∀ {C G}, IsConcaveAtInfinity F.toFibre C → G ∈ Y.Div → Along A b δ G → IsDeep F.z υ V W S l G → ∀ᶠ T in F.theories,
      ∀ {s}, IsLong F τ W D (fun _ : _root_.Unit => c • Z.1) K T s → ∀ {χ t M}, T.IsTest (fun _ => True) 1 χ → IsGraph T F.z υ S ζ ξ χ t →
      ∀ E ∈ ({inner F.z υ, outer F.z υ} : Set _), T.LiesOn (F.z ⊓ (C ⊓ E)) M → (∀ N, Inherits T M N → T.LiesOn (F.z ⊓ (C ⊓ E)) N → T.LiesOn (F.z ⊓ (G ⊓ E)) N) →
        |t M - nearTest T ζ χ M| ≤ ε * s * T.mass M := by
    have p : 0 < ε / (4 * K ^ 2) := by positivity
    obtain ⟨δ, pδ, small⟩ := h.small _ p
    obtain ⟨l, late⟩ := eventually_atTop.1 (small.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (B' / (ε / (4 * K ^ 2)))))
    refine ⟨δ, pδ, l, fun {C G} cC dG along deep => ?_⟩
    have on {E p} (h : 0 < F.z p ∧ 0 < (G ⊓ E) p) := deep p (lt_min_iff.1 h.2).1
    have inV {E} (p) (h : 0 < F.z p ∧ 0 < (G ⊓ E) p) := (top h.1 ((lt_min_iff.1 h.2).1.trans_le (on h).1)).2
    filter_upwards [near.isTest_nearTest,
      eventually_countable_forall.2 fun i => wrap (cC.inf cI) (inf_div dG dI) (fun _ => h.mem i) p.le i l (fun p z g => (on ⟨z, g⟩).2.2)
        fun L => .of_forall fun _ k le _ U _ level g => (late k le).1 i U level (g.mono fun _ h => (lt_min_iff.1 h.2).1.trans_le (on h).1)
          (g.mono fun p g => along p (lt_min_iff.1 g.2).1),
      eventually_countable_forall.2 fun i => wrap (cC.inf cO) (inf_div dG dO) near.mem p.le i l (fun p z g => (on ⟨z, g⟩).2.2)
        fun L => (band L (1 / (i + 1)) (by positivity)).mono fun j band k le lt U fin level g => ((band k lt U fin level (g.mono inV)).2
          (flat (g.mono fun _ g => ⟨(lt_min_iff.1 g.2).2, (on g).2.1⟩))).mono ((div_le_comm₀ p (by positivity)).1 (by linarith [(late k le).2])) le_rfl]
      with T near inside outside s long χ t M test graph E part lies cuts
    have sub : T.LiesOn (F.z ⊓ (S ⊓ E)) M := (cuts M (fun _ _ _ => id) lies).mono fun p g =>
      min_le_min_left _ (min_le_min_right _ (on (E := E) (lt_min_iff.1 g)).1)
    refine le_of_le_of_eq (b := 2 * K ^ 2 * (ε / (4 * K ^ 2) * (2 * s)) * T.mass M) (le_of_errors fun i => ?_) (by field_simp; ring)
    obtain rfl | rfl := part
    · rw [graph.inner sub, add_sub_cancel_left]
      have := T.mass_nonneg M
      exact (ultra fun i => inside i long test (thick_top.exists_op test _) (fun _ => tendsto_const_nhds) lies cuts).2.trans
        (by gcongr _ * ?_ * _; exact le_add_of_nonneg_right (by positivity))
    rw [graph.outer sub, zero_sub, abs_neg]
    exact outside i long test ⟨_, (near s long χ test).2⟩ (near s long χ test).1 lies cuts
  have sum p : inner F.z υ p + outer F.z υ p = F.z p := by dsimp [inner, outer]; ring
  refine ⟨⟨4 * K ^ 2 * (B' + B) * (2 ^ F.C) ^ 2, ?_⟩, fun ε pε => ?_⟩
  · filter_upwards [near.isTest_nearTest, cS.isTest dI sum, F.rich (eventually_eff (inf_div dz (cS.inf cI).div)), F.rich (eventually_eff (inf_div dz (cS.inf cO).div)),
      F.rich (eventually_inf (inf_div dz (cS.inf cI).div) (inf_div dz (cS.inf cO).div)),
      eventually_countable_forall.2 fun i => wrap cS cS.div (fun _ => h.mem i) pB.le i 0 (fun _ z g => (top z g).1)
        fun L => .of_forall fun _ k _ _ U _ level g => h.bound i level (g.mono fun _ => And.right),
      eventually_countable_forall.2 fun i => wrap cS cS.div near.mem pB'.le i 0 (fun _ z g => (top z g).1)
        fun L => (band L (1 / (i + 1)) (by positivity)).mono fun j band k _ lt U fin level g => (band k lt U fin level (g.mono fun _ g => (top g.1 g.2).2)).1,
      eventually_countable_forall.2 fun i => wrap (cS.inf (cI.inf cO)) (cS.inf (cI.inf cO)).div (fun j => add_mem (near.mem j) (h.mem i)) le_rfl i 0
        (fun _ z g => (top z (lt_min_iff.1 g).1).1) fun L => (h.closed i L).mono fun j closed k _ lt U fin level on => by
          have inside := on.mono fun _ h => (lt_min_iff.1 h.2).1
          replace on : ∀ᶠ p in U, 0 < F.z p ∧ 2 * F.z p < V p ∧ 3 * υ p < 2 * F.z p ∧ F.z p < 3 * υ p := by
            simpa [inner, outer] using on.mono fun p h => h.imp_right (·.trans_le (inf_le_inf_right _ below p))
          have same : F.z * g.1 =ᶠ[F.near F.z U] D := (near_of (F := F) (E := (3 : ℝ) • (F.z - υ)) (by divisor) (on.mono fun p h => by dsimp; linarith [h.2.2.1])).mono fun p a => by
            have := F.nonneg p
            rw [eg, eD]; dsimp at a this ⊢; clear * - a this; grind
          exact slim_of_norm_cls_le (F := wider F) (add_mem (near.mem j) (h.mem i)) (closed k lt U fin level inside same
            ((Near.Arch.cls_congr (F := wider F) same g.2.one s.tame).trans (flat (on.mono fun p ⟨a, b, c, d⟩ => ⟨sub_pos.2 d, by linarith⟩))))]
      with T near cut e₁ e₂ meet shift band overlap s long χ test
    obtain ⟨lim, bound⟩ := near s long χ test
    replace shift {M} (on) := ultra fun i => shift i long test (thick_top.exists_op test _) (fun _ => tendsto_const_nhds) (M := M) on fun _ _ => id
    obtain ⟨t, add, inside, outside⟩ := T.glue (t := fun M => nearTest T ζ χ M + nearTest T ξ χ M) (t' := 0) e₁ e₂ (fun _ _ _ e a b c => by
        have sub {M} (on : T.LiesOn ((F.z ⊓ (S ⊓ inner F.z υ)) ⊔ 0) M) := (shift (liesOn_mono (liesOn_sup_zero ▸ on) inf_le_left)).1
        exact (congrArg₂ (· + ·) (bound.additive e trivial trivial trivial) (tendsto_nhds_unique (sub b)
          (((sub a).add (sub c)).congr fun _ => (thick_top.additive_op test.additive _ e trivial trivial trivial).symm))).trans (add_add_add_comm ..))
      (fun _ _ _ _ _ _ _ => (add_zero _).symm) fun M a b => by
        rw [liesOn_sup_zero] at a b
        have := ultra fun i => overlap i long test ⟨_, bound.add (thick_top.exists_op test (ξ i)).choose_spec⟩ (fun M => by simpa using (lim M).add_const _)
          ((meet M a b).mono fun p _ => by simp only [Pi.inf_apply]; clear * -; grind) fun _ _ => id
        simpa [show limUnder (hyperfilter ℕ) (fun i => nearTest T ζ χ M + T.op (ξ i) χ M) = _ + nearTest T ξ χ M from
          ((shift (liesOn_mono a inf_le_left)).1.const_add _).limUnder_eq] using this.2
    rw [liesOn_sup_zero] at inside outside
    replace add : T.Additive (T.LiesOn (F.z ⊓ S)) t := add.mono fun M on => on.mono fun p => by have := sum p; dsimp; clear * - this; grind
    have := long.pos
    refine ⟨t, ⟨add, inside _, outside _⟩, (cut t (4 * K ^ 2 * (B' + B) * s) (by positivity) add fun M on => ?_).of_le (by linarith)⟩
    obtain on | on := on
    · have sub := liesOn_mono on inf_le_left
      grw [inside M on, abs_add_le, le_of_errors fun i => band i long test ⟨_, bound⟩ lim sub fun _ _ => id, nearTest, (shift sub).2]; linarith
    have := T.mass_nonneg M
    rw [outside M on, Pi.zero_apply, abs_zero]; positivity
  · obtain ⟨δ, pδ, l, key⟩ := key (show 0 < ε / (2 ^ F.C) ^ 2 by positivity)
    refine ⟨δ, pδ, l, fun G cG along deep => ?_⟩
    filter_upwards [near.isTest_nearTest, cG.isTest dI sum, key cG cG.div along deep] with T near cut key s long χ test t graph
    have := long.pos
    exact (cut _ (ε / (2 ^ F.C) ^ 2 * s) (by positivity) ((graph.additive.mono fun M on => on.mono fun p g => min_le_min_left _ (deep p (lt_min_iff.1 g).2).1).sub
      ((near s long χ test).2.additive.mono fun _ _ => trivial)) fun M on =>
        on.elim (key long test graph _ (.inl rfl) · fun _ _ => id) (key long test graph _ (.inr rfl) · fun _ _ => id)).of_le (le_of_eq (by field_simp))

end FormsAsCovers.Infinity.True.Single
