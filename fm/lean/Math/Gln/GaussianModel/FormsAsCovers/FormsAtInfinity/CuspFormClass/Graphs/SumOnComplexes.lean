import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.PointwiseSum
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.CutsAlongGraphs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.FinitePlaces

namespace FormsAsCovers.Infinity.True.Single

open Tests Space Sheaves Filter Topology FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)

variable {P ι : Type} {Y : Space P} {m q L : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V W D C E υ : P → ℝ} {a c K y₀ η R : ℝ} {ζ ξ : ℕ → Tests.Poly P}

theorem Tends.limit (h : Tends (wider F) Z τ W C L ξ a) (pa : 0 ≤ a) (concavity : IsConcaveAtInfinity F.toFibre C) (low : C ≤ W) (cτ : τ ∈ Y.Convex) (le : W ≤ τ) (pK : 0 ≤ K) (one : 1 ≤ c) :
    ∀ᶠ T in F.theories, ∀ {s χ}, IsLong F τ W D (fun _ : _root_.Unit => c • Z.1) K T s → T.IsTest (fun _ => True) 1 χ → ∀ M, T.LiesOn (F.z ⊓ (C ⊓ ((L : ℝ) • F.z - τ))) M →
      Tendsto (fun i => T.op (ξ i) χ M) (hyperfilter ℕ) (𝓝 (nearTest T ξ χ M)) ∧ |nearTest T ξ χ M| ≤ 4 * K ^ 2 * a * s * T.mass M := by
  have top : IsConcaveAtInfinity F.toFibre ((L : ℝ) • F.z - τ) := by convert isConcaveAtInfinity_sub_smul (F := F) (C := -τ) (by simpa) (-L) using 1; module
  filter_upwards [eventually_countable_forall.2 fun k : ℕ => eventually_countable_forall.2 fun i => eventually_imp_distrib_left.2
    fun slim : ∀ U, Spot (wider F) τ W C L U → HasScaleNormBound (wider F) Z U (ξ i) a (1 / (k + 1)) =>
      (concavity.inf top).abs_le_mul_mass_of_liesOn (Z := Z) (D := D) cτ le pK one (concavity.inf top).div (fun _ => h.mem i) pa k 0 (fun p _ on => by simpa using (lt_min_iff.1 on).1.trans_le (low p))
        fun _ => .of_forall fun _ l _ _ U fin level on => slim U ⟨fin, ⟨l, by
          obtain ⟨p, ⟨z, on⟩, deep, -⟩ := (on.and level).exists
          exact_mod_cast lt_of_mul_lt_mul_right (deep.trans ((le p).trans_lt (sub_pos.1 (lt_min_iff.1 on).2))) z.le, level⟩, on.mono fun _ h => (lt_min_iff.1 h.2).1⟩]
    with T bound s χ long test M on
  have late (k : ℕ) := ((h.slim _ (show (0 : ℝ) < 1 / (k + 1) by positivity)).filter_mono Nat.hyperfilter_le_atTop).mono fun i slim =>
    bound k i slim long test (thick_top.exists_op test _) (fun _ => tendsto_const_nhds) on fun _ _ => id
  have lim := tendsto_nhds_limUnder ((isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map fun i => T.op (ξ i) χ M) ((late 0).mono fun _ => abs_le.1)).imp fun _ => And.right)
  exact ⟨lim, (le_of_errors fun k => le_of_tendsto lim.abs (late k)).trans_eq (by ring)⟩

def scaled (F : Setup Y) (Long : Sheaves P → ℝ → Prop) : Filter (Sheaves P × ℝ) := comap Prod.fst F.theories ⊓ 𝓟 {x | Long x.1 x.2}

theorem eventually_scaled {Long} {Q : Sheaves P × ℝ → Prop} : (∀ᶠ x in scaled F Long, Q x) ↔ ∀ᶠ T in F.theories, ∀ s, Long T s → Q (T, s) := by
  simp only [scaled, eventually_inf_principal, eventually_comap]
  exact eventually_congr (.of_forall fun T => ⟨fun h s => h (T, s) rfl, by rintro h ⟨_, s⟩ rfl; exact h s⟩)

noncomputable def seriesOf (G : ℕ → List (Term F m)) : Series P := fun i => (G i).map fun a => (a.f.1, ∏ j, X (a.u j).1)

theorem onCone_eq (G : ℕ → List (Term F m)) (g : F.coords) : onCone (seriesOf G) (F.z * g.1) = fun i => poly g (G i) := by
  funext i; simp [onCone, seriesOf, poly, mul_assoc, Function.comp_def]

set_option maxHeartbeats 3200000 in
theorem Charted.hasGraphs [Fintype ι] {A : ι → Norm.Atlas (m + 2) F.toFibre} {g : F.coords} {f : ι → _} {Δ : ι → _} {ω π B₀ Det} {Strip : ℂ → (P → ℝ) → Prop}
    (h : Charted (F := wider F) Z τ (V + F.z) W y₀ η A) (py : 0 < y₀) (s : Sound q (wider F) Z τ (V + F.z) W D π K)
    (pt : Pointwise m (wider F) Z τ (V + F.z) W π (Follows A ω)) (computes : Computes (F := wider F) m A τ (V + F.z) W D ω ζ)
    (near : IsNear F τ W D (fun _ : _root_.Unit => c • Z.1) π K B₀ ζ) (one : 1 ≤ c) (pK : 0 < K) (dom : Y.Dominates Z.1 D) (above : F.H - Z ∈ Y.Convex) (cτ : τ ∈ Y.Convex)
    (cV : -V ∈ Y.Convex) (cE : -E ∈ Y.Convex) (part : E ≤ V) (unit : υ ∈ Y.Convex ∧ -υ ∈ Y.Convex) (eD : D = (υ ⊓ E) ⊔ 0) (eg : F.z * g.1 = D ⊓ F.z)
    (base : OnBase (F := wider F) Z g R) (shape : ∀ k, ∃ e, IsShape y₀ (A k) (f k) (ω k) e) (expands : ∀ k, Expands (F := wider F) (A k) (ω k) (Δ k))
    (parts : ∀ k {S}, Thom.Inside (A k) y₀ S → ∀ c ≠ 0, IsPart (F := wider F) (A k) S (ω k) (Δ k c) c) (det : IsDet (F := wider F) Z (V + F.z) W A Det)
    (strips : ∀ b, 2⁻¹ < ‖b‖ → ∀ δ > 0, ∀ l : ℕ, ∃ S, (Strip b S ∧ Splits A E b S) ∧ IsConcaveAtInfinity F.toFibre S ∧ S ≤ E - (l + 2 : ℝ) • F.z ∧ Along A (roots b) δ S)
    (inf : ∀ {b S S'}, Strip b S → Strip b S' → Strip b (S ⊓ S')) :
    Data.HasGraphs (Y := Y) ⟨F.z, υ, V, E, τ, Z, Det, Strip, ζ, scaled F (IsLong F τ W D (fun _ : _root_.Unit => c • Z.1) K)⟩ := by
  choose! B ξ G shifted series same using fun b (big : 2⁻¹ < ‖b‖) =>
    h.exists_series (V₀ := V) (b := b) py le_rfl pt computes shape base parts (norm_pos_iff.1 (lt_trans (by simp) big))
  have concavity {C} (c : -C ∈ Y.Convex) : IsConcaveAtInfinity F.toFibre C := by simpa using isConcaveAtInfinity_sub_smul (F := F) c 0
  have limit {C L ξ a} (h : Tends (wider F) Z τ W C L ξ a) pa concavity (le : C ≤ V) :=
    h.limit (D := D) pa concavity (le.trans ((le_add_of_nonneg_right F.nonneg).trans s.depth.1)) cτ s.depth.2 pK.le one
  have cone b (g : (wider F).coords) : onCone (seriesOf (G b)) (F.z * g.1) = _ := onCone_eq (G b) g
  let d : Data Y := ⟨F.z, υ, V, E, τ, Z, Det, Strip, ζ, scaled F (IsLong F τ W D (fun _ : _root_.Unit => c • Z.1) K)⟩
  have cU : IsConcaveAtInfinity F.toFibre (E - υ - F.z) := by simpa using isConcaveAtInfinity_sub_smul (F := F) (C := E - υ) (by simpa [sub_eq_add_neg] using add_mem unit.1 cE) 1
  suffices each : ∀ b, 2⁻¹ < ‖b‖ → ∃ S ξ, d.HasTest b S ξ ∧ (∀ ε > 0, ∃ S' ≤ S, S' ∈ Y.Div ∧ Splits A E b S' ∧ d.Holds fun T s χ => ∀ t, IsGraph T F.z υ S ζ ξ χ t →
      T.IsTest (T.LiesOn (F.z ⊓ (S' ⊓ (E - υ - F.z)))) (ε * s) (t - nearTest T ζ χ)) ∧ d.HasCones b S ξ (seriesOf (G b))
  · choose! S ξ test close cones using each
    refine ⟨S, ξ, (seriesOf <| G ·), fun L ε pε => ?_, fun ε pε => ?_, fun b big => ⟨test b big, cones b big⟩⟩
    swap
    · choose! S' le div splits close using (close · · ε pε)
      obtain ⟨B, big, cases⟩ := exists_strips splits (concavity cE) fun p on k x m has =>
        ((det.range 0).choose_spec.2 (det.label has m) (add_pos_of_pos_of_nonneg (on.trans_le (part p)) (F.nonneg p))).1
      have zero {C} (concavity : IsConcaveAtInfinity F.toFibre C) (le : C ≤ V) (bare : ∀ p, 0 < C p → ∀ k, ∀ x ∈ (A k).Ω, ¬(A k).At p x) :
          d.Holds fun T _ χ => ∀ M, T.LiesOn (F.z ⊓ C) M → nearTest T ζ χ M = 0 := by
        refine eventually_scaled.2 ((near.isTest_nearTest.and (eventually_countable_forall.2 fun i => concavity.abs_le_mul_mass_of_liesOn (Z := Z) (D := D) cτ s.depth.2 pK.le one concavity.div near.mem
          le_rfl i 0 (fun p z on => by simpa using (add_pos (on.trans_le (le p)) z).trans_le (s.depth.1 p)) fun L => (computes L 1 one_pos).mono fun j k l _ lt U fin level on =>
            slim_of_norm_cls_le (near.mem j) ?_)).mono fun T k r long χ test M on => by
              simpa using le_of_errors fun i => k.2 i long test ⟨_, (k.1 r long χ test).2⟩ (k.1 r long χ test).1 on fun _ _ => id)
        rw [(k U fin ((on.mono fun p on => le_add_of_nonneg_left (on.2.le.trans (le p))).and (level.mono fun p h => h.2.trans
          (mul_le_mul_of_nonneg_right (mod_cast lt) (F.nonneg p))))).1 fun k => ⟨fin.1, fun x m conv =>
            let ⟨p, on, y, m, has⟩ := (on.and (conv _ ((A k).isOpen.mem_nhds m))).exists; bare p on.2 k y m has⟩, norm_zero]
        positivity
      obtain ⟨I, _, C, good, cut⟩ := exists_pieces (F := F) (Q := fun C => ∀ᶠ l : ℝ in atTop, d.Holds fun T s χ => ∀ N, T.LiesOn (F.z ⊓ ((E - l • F.z) ⊓ (E - υ - F.z)) ⊓ C) N →
          nearTest T ζ χ N = 0 ∨ ∃ b ∈ B, T.LiesOn (F.z ⊓ S b) N ∧ ∀ t, IsGraph T F.z υ (S b) ζ (ξ b) χ t → |t N - nearTest T ζ χ N| ≤ ε * s * T.mass N) fun U => by
        obtain ⟨k, on⟩ | ⟨b, m, on⟩ | ⟨C, low, concavity, on, bare⟩ := cases U
        · refine ⟨_, ⟨sub_mem (Y.Div.smul_mem _ F.dom.div) (concavity cE).div, (eventually_ge_atTop k).mono fun l large =>
            (zero ((concavity cV).inf (concavity (C := 0) (by simp))) inf_le_left (by simp)).mono fun _ h χ t N on => .inl (h χ t N (on.mono fun p on => ?_))⟩, on⟩
          simp only [Pi.inf_apply, lt_min_iff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at on
          linarith only [on.1.2.1, on.2, mul_le_mul_of_nonneg_right large (show 0 ≤ F.z p from F.nonneg p)]
        · refine ⟨_, ⟨div b (big b m), .of_forall fun l => (close b (big b m)).mono fun x h χ t N on => ?_⟩, on⟩
          replace on : x.1.LiesOn (F.z ⊓ (S' b ⊓ (E - υ - F.z))) N := on.mono fun p _ => by dsimp; clear * -; grind
          exact .inr ⟨b, m, liesOn_mono on (inf_le_left.trans (le b (big b m))), fun _ graph => (h χ t _ graph).le on⟩
        exact ⟨C, ⟨concavity.div, .of_forall fun l => (zero concavity (low.trans part) bare).mono fun _ h χ t N on =>
          .inl (h χ t N (on.mono fun _ _ => min_le_min_right _ (min_le_left ..)))⟩, on⟩
      obtain ⟨l, good⟩ := (eventually_all.2 good).exists
      exact ⟨l, B, big, ((eventually_all.2 good).and (((F.rich (cut _ ((isConcaveAtInfinity_sub_smul cE l).inf cU))).comap Prod.fst).filter_mono inf_le_left)).mono
        fun _ h χ t M on => (h.2 M on).mono fun N ⟨i, on⟩ => h.1 i χ t N on⟩
    obtain ⟨J, _, b, g, good, sum⟩ := h.exists_sum (G := G) s above le_rfl computes near.mem det expands series L (show 0 < ε / (4 * K ^ 2) by positivity)
    have each j : ∃ B ≥ 0, ∀ L, Tends (wider F) Z τ W V L (poly (g j) <| G (b j) ·) B := let ⟨u, _, on, e⟩ := (good j).2.1.onBase base.fibre above
      (series _ (good j).1).bound ((Subtype.ext e : u = g j) ▸ on) fun k p x m has => (good j).2.2 p _ _ (det.label has m)
    choose B pB each using each
    refine ⟨J, ‹_›, b, fun j => F.z * (g j).1, fun j => ⟨(good j).1, ⟨_, (good j).2.1, rfl⟩, (good j).2.2⟩, eventually_scaled.2 ?_⟩
    filter_upwards [near.isTest_nearTest, limit sum (by positivity) (concavity cV) le_rfl, eventually_all.2 fun j => limit (each j L) (pB j) (concavity cV) le_rfl]
      with T near sum each t long χ test M on
    obtain ⟨lim, le⟩ := sum long test M on
    simp only [cone]
    rw [tendsto_nhds_unique (((near t long χ test).1 M).sub (tendsto_finsetSum _ fun j _ => (each j long test M on).1)) (lim.congr (by simp))]
    exact le.trans_eq (by rw [mul_div_cancel₀ _ (by positivity)])
  intro b big
  have pb : 0 < ‖b‖ / 8 := by linarith
  obtain ⟨S, strip, cS, below, along⟩ := strips b big _ pb 0
  rw [Nat.cast_zero, zero_add] at below
  have SV : S ≤ V := below.trans ((sub_le_self _ (smul_nonneg two_pos.le F.nonneg)).trans part)
  have sub {U : Ultrafilter P} (on : ∀ᶠ p in U, 0 < S p) : ∀ᶠ p in U, 0 < sector (F := wider F) A b V p :=
    on.mono fun p on => (on.trans_le (SV p)).trans_eq (Set.indicator_of_mem (by exact along p on) _).symm
  specialize shifted b big; specialize series b big
  have graph := IsShifted.hasGraph (S := S) (ξ := ξ b) ⟨shifted.pos, shifted.mem, fun i _ _ level on => shifted.bound i level (sub on),
    fun ε p => (shifted.small ε p).imp fun _ => .imp_right (·.mono fun _ h i U level on => h i U level (sub on)),
    fun i L => (shifted.closed i L).mono fun _ h l lt U fin level on => h l lt U fin level (sub on)⟩ s pt computes (add_le_add_left part _) near one pK dom cτ (concavity cE).div cS
    below unit eD eg
  have close ε (pε : 0 < ε) : ∃ S' ≤ S, Strip b S' ∧ S' ∈ Y.Div ∧ Splits A E b S' ∧ d.Holds fun T s χ => ∀ t, IsGraph T F.z υ S ζ (ξ b) χ t →
      T.IsTest (T.LiesOn (F.z ⊓ (S' ⊓ (E - υ - F.z)))) (ε * s) (t - nearTest T ζ χ) := by
    obtain ⟨δ, pδ, l, close⟩ := graph.close ε pε
    obtain ⟨S', strip', cS', deep, along⟩ := strips b big δ pδ l
    refine ⟨_, inf_le_left, inf strip.1 strip'.1, (cS.inf cS').div, strip.2.inf strip'.2, eventually_scaled.2 (close _ ((cS.inf cS').inf cU)
      (fun p on => along p (lt_min_iff.1 (lt_min_iff.1 on).1).2) fun p on => ?_)⟩
    have a := deep p; have b := part p; have c := s.depth.1 p; have d := F.nonneg p
    dsimp at on a b c d ⊢; clear * - on a b c d; grind
  refine ⟨S, ξ b, ⟨strip.1, graph.exist.imp fun _ h => eventually_scaled.2 h, fun ε p => (close ε p).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2.2⟩⟩,
    fun ε p => (close ε p).imp fun _ => .imp_right And.right, ?_⟩
  have cut {Γ} (h : d.IsCut b Γ) :
      ∃ (u : F.coords) (R : _), OnBase (F := wider F) Z u R ∧ Lives (F := wider F) A b (F.z * u.1) ∧ F.z * u.1 = Γ := by
    obtain ⟨⟨_, factor, rfl⟩, near⟩ := h
    obtain ⟨u, R, on, rfl⟩ := IsFactor.onBase (F := wider F) factor base.fibre above
    exact ⟨u, R, on, fun k p x m has => near p _ _ (det.label has m), rfl⟩
  have conv {u R} (on : OnBase (F := wider F) Z u R) lives := (series.bound on lives).imp fun _ h =>
    And.intro h.1 (eventually_countable_forall.2 fun L => limit (h.2 L) h.1 (concavity cV) le_rfl)
  have act {T : Sheaves P} {ξ : ℕ → _} {t : T.Ob → ℝ} {C χ M} (u) (h : ∀ M, T.LiesOn C M → Tendsto (fun i : ℕ => T.op (ξ i) χ M) (hyperfilter ℕ) (𝓝 (t M))) (on : T.LiesOn C M) :
      Tendsto (fun i => T.op (X u * ξ i) χ M) (hyperfilter ℕ) (𝓝 (T.op (X u) t M)) := by simpa only [op_mul, op_X] using tendsto_act (T.thick_liesOn C) h _ on
  refine ⟨fun Γ k => ?_, fun Γ C k cC flat => ?_, fun Γ Γ' k k' => ?_, fun Γ k => ?_⟩
  all_goals obtain ⟨u, R', on, lives, rfl⟩ := cut k; obtain ⟨B, pB, first⟩ := conv on lives; simp only [d, Data.Holds, eventually_scaled, cone]
  · refine ⟨4 * K ^ 2 * B, first.mono fun T h t long χ test L => ?_⟩
    replace h := h L long test; have := long.pos
    exact ⟨⟨fun _ _ _ e a b c => tendsto_nhds_unique (h _ b).1 (((h _ a).1.add (h _ c).1).congr fun _ => (thick_top.additive_op test.additive _ e trivial trivial trivial).symm),
      by positivity, fun on => (h _ on).2⟩, fun M on => (h M on).1⟩
  · refine (eventually_countable_forall.2 fun L => limit (.of_norm (L := L) (fun i => poly_mem (F := wider F) u (G b i)) (R' * linearApproxConst m (wider F)) fun ε p =>
      (series.factor L p).mono fun i h U spot => ?_) le_rfl ((concavity cV).inf (concavity cC)) inf_le_left).mono fun T h t long χ test L M on => ?_
    · have mem : {p | 0 < F.z p ∧ 0 < C p + F.z p} ∈ F.near F.z U :=
        ⟨_, add_mem (concavity cC).div F.dom.div, spot.on.mono fun _ h => le_add_of_nonneg_left (lt_min_iff.1 h).2.le, fun _ a _ b => ⟨a, b⟩⟩
      have semi {v} (h : Y.ConvexOn {p | 0 < F.z p ∧ 0 < C p + F.z p} v) : (wider F).Semi (F.near F.z U) v := fun _ p => ⟨_, mem, on_add (on_of_mem (Y.Convex.smul_mem p.le F.convex)) h⟩
      have le := (h U (spot.mono inf_le_left)).choose_spec on.toSized (.inl lives)
      rwa [show (wider F).co ((wider F).near (wider F).z U) u = 0 from Flat.cls (F := wider F) ⟨semi flat.1, semi flat.2⟩ u.2.one, zero_mul, sub_zero] at le
    simpa using (h L long test M (on.mono fun p _ => by dsimp [Data.layer]; clear * -; grind)).2
  · obtain ⟨v, _, on', lives', rfl⟩ := cut k'
    filter_upwards [first, (conv on' lives').choose_spec.2, eventually_countable_forall.2 fun L => limit (.of_norm (fun i =>
      sub_mem (mul_mem (X_mem v.2.one) (poly_mem _ _)) (mul_mem (X_mem u.2.one) (poly_mem _ _))) _ fun ε p =>
        (series.cross on.toSized on'.toSized lives L p).mono fun _ h U spot => h U spot (.inl lives')) le_rfl (concavity cV) le_rfl] with T x y zero t long χ test L M lies
    obtain ⟨lim, le⟩ := zero L long test M lies
    rw [cone, ← sub_eq_zero, tendsto_nhds_unique ((act _ (x L long test · · |>.1) lies).sub (act _ (y L long test · · |>.1) lies)) (lim.congr (by simp))]
    simpa using le
  have cI : IsConcaveAtInfinity F.toFibre (inner F.z υ) := by
    convert isConcaveAtInfinity_sub_smul (F := F) (C := -((3 : ℝ) • υ)) (by simpa using Y.Convex.smul_mem three_pos.le unit.1) (-2) using 1; unfold inner; module
  have shift L : Tends (wider F) Z τ W (S ⊓ inner F.z υ) L (ξ b) _ := ⟨shifted.mem, fun ε p => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono
    fun i le U spot => (shifted.bound i spot.level.choose_spec.2 (sub (spot.mono inf_le_left).on)).mono le_rfl le⟩
  have zero L : Tends (wider F) Z τ W (S ⊓ inner F.z υ) L (fun i => X D * poly (F := wider F) u (G b i) - X (F.z * u.1) * (ζ i + ξ b i)) 0 := by
    refine .of_norm (fun i => sub_mem (mul_mem (X_mem s.tame) (poly_mem _ _)) (mul_mem (X_mem u.2.one) (add_mem (near.mem i) (shifted.mem i))))
      (4 * R' * R * (wider F).K * linearApproxConst m (wider F)) fun ε p => ?_
    filter_upwards [series.cross on.toSized base.toSized lives L p, same b big L ε p] with i cross same U spot
    have := F.dom.div; have := Space.mem_div unit.1
    have e : F.z * g.1 =ᶠ[F.near F.z U] D := (near_of (F := F) (E := (3 : ℝ) • (F.z - υ)) (by divisor)
      (spot.on.mono fun p h => by have := (lt_min_iff.1 h).2; dsimp [inner] at this ⊢; linarith only [this])).mono fun p a => by
        have := F.nonneg p
        rw [eg, eD]; dsimp at a this ⊢; clear * - a this; grind
    convert norm_add_le_of_le (cross U (spot.mono (inf_le_left.trans SV)) (.inr (sub (spot.mono inf_le_left).on)))
      (norm_mul_le_of_le (norm_co_le on.toSized _) (same U (spot.mono (inf_le_left.trans SV)) e)) using 1
    · have eq : (wider F).cls ((wider F).near (wider F).z U) (X D) = (wider F).cls _ (X ((wider F).z * g.1)) := (Near.Arch.cls_congr (F := wider F) e g.2.one s.tame).symm
      simp only [map_sub, map_mul, ← co_apply, eq]; congr 1; ring
    ring
  filter_upwards [near.isTest_nearTest, first, eventually_countable_forall.2 fun L => limit (shift L) shifted.pos.le (cS.inf cI) (inf_le_left.trans SV),
    eventually_countable_forall.2 fun L => limit (zero L) le_rfl (cS.inf cI) (inf_le_left.trans SV)] with T near x y zero r long χ test t graph L M lies
  have inside : T.LiesOn (F.z ⊓ (S ⊓ inner F.z υ ⊓ ((L : ℝ) • F.z - τ))) M := lies.mono fun p _ => by dsimp [Data.layer]; clear * -; grind
  obtain ⟨lim, le⟩ := zero L long test M inside
  rw [Data.D, ← eD, ← sub_eq_zero, tendsto_nhds_unique ((act D (x L long test · · |>.1) (lies.mono fun _ _ => min_le_left ..)).sub (act (ξ := fun i => ζ i + ξ b i) (t := t) _
    (fun M on => by simpa [graph.inner (liesOn_mono on inf_le_left)] using ((near r long χ test).1 M).add (y L long test M on).1) inside)) (lim.congr (by simp))]
  simpa using le

end FormsAsCovers.Infinity.True.Single
