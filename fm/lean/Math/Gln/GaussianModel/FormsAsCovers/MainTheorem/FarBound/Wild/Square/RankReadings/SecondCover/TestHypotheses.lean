import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.HodgeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.TestRayHypotheses

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Polytopes Fine
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Transport (cost cost_twist_constant_pos AreSmall IsAmple Dom)
open Robustness.Inner (Slight)
open Robustness.InteriorAlongRays (Degs)
open Robustness.Whole.Data (deep_cast small_cast Feeds mem_special low_add)
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} (D : Data X c) {𝒰 : Ultrafilter ι} {C₀ C : ι → Inner.Cover X} {Z : P → ℝ} {term : ι → ℕ} {j : ℕ} {l x : ℝ}

theorem turn_base (m : Z ∈ D.bases) (g) : Z ∘ D.turn g = Z := D.turns_eq g ▸ m.1.fixed _

variable (𝒰 C₀ C Z term j l) in
structure Widens : Prop where
  polar : ∃ o idx, InteriorAlongRays.IsPolar D.χ c.Θ D.π 𝒰 C₀ j o Z term idx
  base : Z ∈ D.bases
  e (i : ι) : (C i).e.1 = (C₀ i).e.1 + l • D.rest
  above : ∃ k > (0 : ℝ), ∀ i, (C₀ i).q.1 ≤ k • (C i).q.1

variable {D} in
theorem Widens.effective (s : D.Widens 𝒰 C₀ C Z term j l) {u : ι → P → ℝ} (h : ∀ θ > (0 : ℝ), ∀ᶠ i in 𝒰, X.Effective (θ • (C₀ i).q.1 - u i)) :
    ∀ θ > (0 : ℝ), ∀ᶠ i in 𝒰, X.Effective (θ • (C i).q.1 - u i) := fun θ z => let ⟨k, p, le⟩ := s.above
  (h _ (div_pos z p)).mono fun i e => e.mono (sub_le_sub_right ((smul_le_smul_of_nonneg_left (le i) (div_pos z p).le).trans_eq (by rw [smul_smul, div_mul_cancel₀ _ p.ne'])) _)

variable {D} in
theorem exists_tail {o idx θ} (s : InteriorAlongRays.IsPolar D.χ c.Θ D.π 𝒰 C j o Z term idx) (edge : Slight 𝒰 C fun i => -(C i).e.1) (pos : (0 : ℝ) < θ) :
    ∃ k, ∀ᶠ i in 𝒰, X.Effective (θ • (C i).q.1 - |D.π (c.Θ.div D.χ j k) ⊔ 0 - (C i).e.1|) := by
  obtain ⟨U, z, base, big, grows⟩ := s.grows
  obtain ⟨k, tail⟩ := (eventually_comap.1 (((D.shtukas.cauchy c.Θ (one_mem _)).pull D.toModel).base base (fun _ => legs_nonneg D.χ _) z (big.smul (half_pos pos)))).exists
  choose N eff using fun a => (tail (k, a) rfl).exists
  refine ⟨k, ?_⟩
  filter_upwards [grows fun a _ => (θ / 2)⁻¹ * N a, edge _ (half_pos pos), s.runs.eventually_ge_atTop k] with i le edge late
  replace le := smul_le_smul_of_nonneg_left le (half_pos pos).le
  rw [smul_add, smul_smul, mul_inv_cancel_left₀ (half_pos pos).ne'] at le
  refine (((eff (term i)).mono (sub_le_sub_right le _)).add edge).mono fun p => ?_
  simp only [s.e, LinearMap.funLeft_apply, max_eq_right late, one_smul, map_sub, Polytopes.hull, posPart_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.sup_apply,
    Pi.abs_apply, Pi.zero_apply, smul_eq_mul]
  clear * -; grind

theorem close_of {v : Degs C} (cv : ∀ i, IsConvex (v i).1) (s : Slight 𝒰 C fun i => |(v i).1 - (C i).q.1| - x • (C i).e.1) : InteriorAlongRays.Close 𝒰 C x (C · |>.q) v := by
  refine ⟨.of_forall cv, ?_, ?_⟩ <;> refine s.le fun i p => ?_ <;> dsimp <;> linarith only [le_abs_self ((v i).1 p - (C i).q.1 p), neg_abs_le ((v i).1 p - (C i).q.1 p)]

theorem exists_slight : ∃ β ∈ D.small, ∀ l > (0 : ℝ), ∀ x > (0 : ℝ), ∃ w > (0 : ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C₀ C : ι → Inner.Cover X} {Z term},
    D.Widens 𝒰 C₀ C Z term j l → ∀ g ∈ β, ∀ A ∈ [fun _ => c.Θ.Q D.χ j, fun i => c.Θ.polar D.χ (resGL n g.toGL) j κ 0 (term i)], ∀ v : ι → P → ℝ,
    (∀ i p, |v i p - (A i (D.pr p) - c.Θ.Q D.χ j (D.pr p))| ≤ w * (majorant p + majorant (D.turn g p) + D.rest p) + Z p) → Slight 𝒰 C fun i => |v i| - x • (C i).e.1 := by
  obtain ⟨M, M0, low⟩ := D.low (A := majorant) (IsConvex.isDivisor Divisors.majorant_mem)
  obtain ⟨⟨B, B0, β, near, ray⟩, B', B0', slight⟩ := And.intro (InteriorAlongRays.exists_isRay (Θ := c.Θ) D.shtukas D.toModel) (InteriorAlongRays.exists_slight (Θ := c.Θ) D.shtukas D.toModel)
  refine ⟨_, mem_inf_of_left (preimage_mem_comap (inter_mem near low)), fun l l0 x x0 => ⟨min (x / 2 / B' / (2 * M)) (x * l / 3), by positivity, ?_⟩⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (div_pos (half_pos x0) B0)] with κ m₁ m₂
  filter_upwards [ray _ (half_pos x0), slight] with j ray slight ι 𝒰 C₀ C Z term wide g ⟨mg, low'⟩ A mem v k
  obtain ⟨_, _, s⟩ := wide.polar
  have w0 : 0 < x / 2 / B' / (2 * M) := by positivity
  generalize hw : x / 2 / B' / (2 * M) = w at k w0
  obtain ⟨y0, y₁, y₂⟩ : 0 < min w (x * l / 3) ∧ min w (x * l / 3) ≤ w ∧ min w (x * l / 3) ≤ x * l / 3 := ⟨by positivity, min_le_left .., min_le_right ..⟩
  generalize min w (x * l / 3) = y at k y0 y₁ y₂
  have cM : IsConvex (majorant : D.P₀ → ℝ) := Divisors.majorant_mem
  replace slight := slight _ (half_pos x0) (w • majorant + w • majorant ∘ (g⁻¹ • ·)) ((cM.const_mul w0.le).add ((D.convex_smul _ cM).const_mul w0.le))
    (fun _ => (add_pos (mul_pos w0 (majorant_pos _)) (mul_pos w0 (majorant_pos _))).le)
    ((show w * M + w * M = x / 2 / B' by rw [← hw]; field_simp; ring) ▸ low_add (by simpa [Function.comp_def] using low.self_of_nhds 1 (by simp) w w0.le) (low' g rfl w w0.le)) s
  have first : Slight 𝒰 C₀ fun i => D.π |A i - c.Θ.Q D.χ j| - (x / 2) • (C₀ i).e.1 := by
    obtain rfl | rfl := List.mem_pair.1 mem
    · exact slight.le fun _ _ => by simp
    exact ((ray κ m₁ ((le_div_iff₀' B0).1 m₂.2) 0 (convex D.P₀).Convex.zero_mem le_rfl (.mono (div_mul_cancel₀ (κ / B) M0.ne' ▸ low' g rfl (κ / B / M) (by have := m₁.1; positivity))
      fun _ => (le_trans (mul_nonneg (by have := m₁.1; positivity) (majorant_pos _).le))) s).2 _ mg (mem_special g)).2.2
  have rest : Slight 𝒰 C₀ fun _ => (2 * y) • D.footed.size + Z := fun θ pos => by
    obtain ⟨⟨U, -, -, big, grows⟩, a, -, l⟩ := And.intro s.grows wide.base.2
    refine (grows fun _ _ => θ⁻¹ * (2 * y * a + 1)).mono fun i e => .of_nonneg (sub_nonneg.2 (sup_le ?_ (smul_nonneg pos.le (C₀ i).nonneg)))
    beta_reduce
    grw [l, ← (le_add_of_nonneg_left big.nonneg).trans e, smul_smul, smul_smul, mul_inv_cancel_left₀ pos.ne', add_smul, one_smul]
  refine Slight.le (wide.effective ((first.add slight).add rest)) fun i p => ?_
  have k₁ := D.majorant_le p; have k₂ := D.majorant_le (D.turn g p); have k₃ := (abs_sub_abs_le_abs_sub ..).trans (k i p)
  have k₄ := congrFun (D.turn_base D.size_mem g) p; have k₅ := congrFun (D.rest_turn g) p
  simp only [wide.e, Pi.add_apply, Pi.sub_apply, Pi.abs_apply, Function.comp_apply, D.pr_action, Pi.smul_apply, smul_eq_mul, LinearMap.funLeft_apply] at k₁ k₂ k₄ k₅ ⊢
  grw [k₁, k₂, k₄, k₅] at k₃
  linarith only [k₃, mul_le_mul_of_nonneg_right y₂ (D.rest_nonneg p), mul_le_mul_of_nonneg_right y₁ (add_pos (majorant_pos (D.pr p)) (majorant_pos (g⁻¹ • D.pr p))).le,
    le_abs_self (w * majorant (D.pr p) + w * majorant (g⁻¹ • D.pr p))]

theorem hull_sub (γ γ' Φ) (t : ℝ) : IsConvex (t • (D.π (hull D.χ γ Φ) - D.π (hull D.χ γ' Φ))) :=
  (D.toModel.isPull.convex (.of_unit (Submodule.smul_mem _ t (D.shtukas.units.unit (γ - γ'))))).congr fun _ => by simp [Polytopes.hull]

def polytope (j : ℕ) (g : Special n) : P → ℝ := D.π (hull D.χ (resGL n g.toGL • c.Θ.γ 0) (resGL n g.toGL • c.Θ.Φ j))

theorem polytope_one (j) : D.polytope j 1 = D.π (c.Θ.Q D.χ j) := by simp [polytope, Thetas.Q, Thetas.div]

theorem convex_polytope (j g) : IsConvex (D.polytope j g) := D.toModel.isPull.convex (isHull_hull D.shtukas.units (c.Θ.finite _).smul_set (c.Θ.nonempty _).smul_set _).convex

theorem polytope_nonneg (j g) : 0 ≤ D.polytope j g := fun _ =>
  sub_nonneg.2 (csInf_le ((c.Θ.finite j).smul_set.image _).bddBelow (mem_image_of_mem _ (smul_mem_smul_set (c.Θ.mono zero_le c.Θ.origin))))

variable [NeZero d] {m a : ℝ}

def fastFactor (slack : ℝ) : Factor X := { D.slowFactor slack with }

theorem good_faster {I : Type} {S : Robustness.Scale I H} {h Z : Deg H} {slack β Δ ε} (k : (D.slowFactor slack).IsGood S h Z β a Δ ε)
    (am : IsAmple (X.self.all.rich H) h) (am' : ∀ ρ ∈ β, IsAmple (X.self.all.rich H) (ExactTestTheory.relabel ρ h)) (cZ : IsConvex Z.1) : (D.fastFactor slack).IsGood S h Z β a Δ ε := by
  have key {h : Deg H} (am : IsAmple (X.self.all.rich H) h) : ∀ᶠ i in S.l, IsAmple (D.slow.self.all.rich H) (h + S.N i • Z) ∧ ∀ z ∈ S.𝒵 i, 0 ≤ z :=
    (k.small.and (S.top.eventually_ge_atTop 0)).mono fun _ e => ⟨am.add (cZ.const_mul e.2), (e.1.2 · · |>.1)⟩
  have bounded {h t} (am : IsAmple (X.self.all.rich H) h) (b : (D.slowFactor slack).IsBounded S h Z t a Δ) : (D.fastFactor slack).IsBounded S h Z t a Δ :=
    ⟨Summit.Fibres.Polytope.deep_faster D.toFast b.1 (key am), fun W m y z u cu dom => Summit.Fibres.Polytope.deep_faster D.toFast (b.2 W m y z u cu dom)
      ((key (am.add cu)).mono fun _ => .imp_right fun e => forall_mem_insert.2 ⟨smul_nonneg z.le m.2, e⟩)⟩
  have one : ExactTestTheory.relabel (H := H) id = id := funext fun g => dite_eq_left g.2
  exact { k with
    full := k.full.imp fun _ b => by simpa only [ExactTestTheory.moved, one] using! D.same.full (fun _ => ⟨((convex P).polar H).2, ExactTestTheory.ample_polar (Y := X.self)⟩) b
    own := bounded am k.own, moved := fun ρ m => bounded (am' ρ m) (k.moved ρ m)
    steady := fun ρ m => Summit.Fibres.Polytope.deep_faster D.toFast (k.steady ρ m) (key (am.add (am' ρ m).nef)) }

set_option maxHeartbeats 3200000 in
theorem exists_feeds (slack : ℝ) : ∀ N > (0 : ℕ), ∀ᶠ K : ℕ in atTop, ∀ m > (0 : ℝ), ∀ a > (0 : ℝ), ∀ᶠ w : ℝ in 𝓝[>] 0, ∀ δ > (0 : ℝ), ∀ᶠ ε in 𝓝[>] 0, ∃ β ∈ D.small, ∀ l > (0 : ℝ),
    ∀ x > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop, ∀ᶠ H in Summit.Fibres.polars P, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᶠ Δ in 𝓝[>] 0,
    ∀ {I : Type} {S : Robustness.Scale I H} {h Z : Deg H} {β' r}, (D.fastFactor slack).IsGood S h Z β' a Δ ε → X.IsBig H → IsAmple (X.self.all.rich H) h → h.1 ∈ Icc 0 (m • majorant) →
    r ∈ Icc 0 r₀ → ∀ g ∈ β, D.turn g ∈ β' → h.1 ∘ D.turn g ∈ Deg H → IsAmple (X.self.all.rich H) (ExactTestTheory.relabel (D.turn g) h) →
    ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C₀ C : ι → Inner.Cover X} {s term} {t t' : Fine.Tests C} {v u : Degs C}, Tendsto s 𝒰 S.l → D.Widens 𝒰 C₀ C Z term j l →
    (∀ i, (C i).H = H) → (∀ i, t i ≍ w • S.t (s i)) → (∀ i, t' i ≍ w • ExactTestTheory.moved (D.turn g) (S.t (s i))) →
    (∀ i, 1 ≤ S.N (s i) ∧ (C i).q = (C i).p ∧ (C i).p.1 = D.π (c.Θ.Q D.χ j) + y • h.1 + D.rest + S.N (s i) • Z.1 ∧ Dom (C i).A 0 (v i - u i) ∧
      (u i).1 = D.π (c.Θ.polar D.χ (resGL n g.toGL) j κ 0 (term i)) + ((1 - κ) * y) • h.1 ∘ D.turn g + (1 - r) • D.rest + (S.N (s i) - 1) • Z.1) →
      ∃ u', Feeds 𝒰 C (S.𝒵 <| s ·) N K δ x t t' v u u' := by
  intro N N0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop slack, tendsto_natCast_atTop_atTop.eventually_ge_atTop (Hecke.supportFrameCostConst d)] with K K₁ K₂ m m0 a a0
  obtain ⟨B, B0, B', β₁, near₁, has⟩ := D.exists_has D.toModel (D.fastFactor slack) (fun _ => And.intro) m0 one_half_pos
  obtain ⟨β₂, near₂, close⟩ := D.exists_slight
  have c₁ := cost_twist_constant_pos d 1; have c₂ := one_pos.trans_le (Hecke.one_le_supportFrameCostConst d)
  have tiny (f : ℝ → ℝ) (b) (l : f 0 < b) (k : Continuous f := by fun_prop) : ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ f x < b :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((k.tendsto 0).eventually_lt_const l))
  filter_upwards [tiny (· * cost d 1 * (B * (2 * (cost d 1 * a)))) 1 (by simp)] with w ⟨w0, w₁⟩ δ δ0
  filter_upwards [tiny (fun ε => w * cost d 1 * (B * (2 * (cost d 1 * ε)))) δ (by simpa), Ioc_mem_nhdsGT (half_pos (inv_pos.2 c₂)), Ioc_mem_nhdsGT (show 0 < (N : ℝ)⁻¹ / 2 by positivity)]
    with ε ⟨ε0, ε₁⟩ ⟨_, ε₂⟩ ⟨_, ε₃⟩
  refine ⟨_, inter_mem (inter_mem near₁ near₂) (mem_inf_of_right (mem_principal_self _)), fun l l0 x x0 => ?_⟩
  obtain ⟨r₀, pos, close⟩ := close l l0 x x0
  refine ⟨_, lt_min pos one_half_pos, ?_⟩
  filter_upwards [close, Ioc_mem_nhdsGT one_half_pos] with κ close mκ
  filter_upwards [close, has, InteriorAlongRays.eventually_edge (Θ := c.Θ) D.shtukas D.toModel] with j close has edge
  have cQ := D.convex_polytope j; have cR := D.half.convex D.rest_mem; have := D.countable
  have cV (k) : IsConvex (D.π (c.Θ.div D.χ j k) ⊔ 0 + l • D.rest) :=
    Divisors.add_mem (Divisors.sup_mem (D.toModel.isPull.convex (c.Θ.isHull D.shtukas.units j).convex) (convex P).Convex.zero_mem) (Divisors.smul_mem l0.le cR)
  have inside {u} (k : IsConvex u) := Summit.Fibres.polars_mem (P := P) (u := u) (Submodule.subset_span k)
  filter_upwards [has, eventually_countable_forall.2 fun g : D.labels => inside (cQ g), eventually_countable_forall.2 (inside <| cV ·), inside cR] with H has dQ dV dR
  filter_upwards [Ioc_mem_nhdsGT one_pos, tiny (· * m) r₀ (by simpa)] with y ⟨y0, y1⟩ ⟨_, y₂⟩
  filter_upwards [tiny (fun Δ => w * cost d 1 * (B * (2 * (cost d 1 * a) + |B' (y / 2)| * (2 * Δ)))) 1 (by simpa using w₁),
    tiny (fun Δ => w * cost d 1 * (B * (2 * Δ + |B' (y / 2)| * (2 * Δ)))) δ (by simpa),
    tiny (fun Δ => w * cost d 1 * (B * (2 * (cost d 1 * ε) + |B' (y / 2)| * (2 * (cost d 1 * Δ + cost d 1 * Δ))))) δ (by simpa using ε₁)] with Δ ⟨Δ0, Δ₁⟩ ⟨_, Δ₂⟩ ⟨_, Δ₃⟩
  intro I S h Z β' r good big am mem ⟨r0, gap⟩ g ⟨⟨g₁, g₂⟩, label⟩ moves keeps am' ι 𝒰 C₀ C s term t t' v u lim wide same et et' val
  choose N0 eq ep flat eu using val
  obtain ⟨base, r₁, r₂⟩ := And.intro wide.base (le_min_iff.1 gap)
  have eh : (ExactTestTheory.relabel (D.turn g) h).1 = h.1 ∘ D.turn g := congrArg Subtype.val (dite_eq_left keeps)
  have one : (1 : Special n) ∈ β₁ := let ⟨_, k, l⟩ := mem_inf_principal.1 near₁; l (by simpa using mem_of_mem_nhds k) (one_mem _)
  have first := D.polytope_one j
  have cZ (i) := base.1.convex.const_mul (zero_le_one.trans (N0 i)); have cY (i) := base.1.convex.const_mul (sub_nonneg.2 (N0 i))
  have small : ∀ᶠ i in S.l, (S.𝒵 i).Finite ∧ AreSmall X.self (S.𝒵 i) ((ε * 2 * (S.N i - 1)) • Z) := (good.small.and (S.top.eventually_ge_atTop 2)).mono fun _ e =>
    ⟨e.1.1, fun z m => (e.1.2 z m).imp_right (.imp fun _ => .imp_right fun k => Dom.of_le (A := X.self.all.rich H) base.1.convex k (by nlinarith only [e.2, ε0]))⟩
  rw [le_div_iff₀ two_pos] at ε₂ ε₃
  let S' : Robustness.Scale I H := { S with N := (S.N · - 2), top := tendsto_atTop_add_const_right _ (-2) S.top }
  have less {h t a Δ} (b : (D.fastFactor slack).IsBounded S h Z t a Δ) : (D.fastFactor slack).IsBounded S' (h + (2 : ℝ) • Z) Z t a Δ :=
    ⟨by convert b.1 using 2; dsimp only [S']; module, fun W m y z u c l => by convert b.2 W m y z u c l using 2; dsimp only [S']; module⟩
  have ch : IsConvex h.1 := am.nef; have ch' : IsConvex (h.1 ∘ D.turn g) := eh ▸ am'.nef
  have bound {b b' : ℝ} (l : b ∈ Icc 0 1) (l' : b' ∈ Icc 0 1) : b • h.1 + b' • h.1 ∘ D.turn g ∈ Icc 0 (m • (majorant + majorant ∘ D.turn g)) :=
    ⟨add_nonneg (smul_nonneg l.1 mem.1) (smul_nonneg l'.1 fun p => mem.1 (D.turn g p)), fun p => (add_le_add (mul_le_mul l.2 (mem.2 p) (mem.1 p) zero_le_one)
      (mul_le_mul l'.2 (mem.2 _) (mem.1 _) zero_le_one)).trans_eq (by dsimp; ring)⟩
  have own := bound (b := 1) (b' := 0) (by simp) (by simp)
  rw [one_smul, zero_smul, add_zero] at own
  have half (k) := ((cQ k).add cR).const_mul one_half_pos.le
  have main {h t a Δ} (b : (D.fastFactor slack).IsBounded S h Z t a Δ) (a0 : 0 < a) (Δ0 : 0 < Δ) (am : IsAmple (X.self.all.rich H) h)
      (mem : h.1 ∈ Icc 0 (m • (majorant + majorant ∘ D.turn g))) (k : D.labels) (i : k.1 ∈ β₁) (W : Deg H) (W0 : 0 ≤ W.1) (cv : IsConvex W.1) :=
    have round := (IsConvex.const_mul am.nef (half_pos y0).le).add cv
    has k i g g₁ _ (half_pos y0) (u := (1 / 2 : ℝ) • (⟨_, dQ k⟩ + ⟨_, dR⟩) + (y / 2) • h + W + Z) (less b) a0 Δ0 big (am.add (base.1.convex.const_mul zero_le_two)) zero_le_two
      ⟨add_nonneg mem.1 (smul_nonneg zero_le_two (nonneg base)), add_le_add mem.2 le_rfl⟩ base
      ⟨add_nonneg (add_nonneg (add_nonneg (smul_nonneg one_half_pos.le (add_nonneg (D.polytope_nonneg j k) D.rest_nonneg)) (smul_nonneg (half_pos y0).le mem.1)) W0) (nonneg base),
        (((half k).add cv).add (base.1.convex.const_mul (sub_nonneg.2 y1))).congr fun _ => by dsimp; ring,
        ((((D.hull_sub (resGL n k.1.toGL • c.Θ.γ 0) (c.Θ.γ 0) (resGL n k.1.toGL • c.Θ.Φ j) (1 / 2)).add (cR.const_mul one_half_pos.le)).add round).add
          base.1.convex).congr fun _ => by dsimp [polytope]; ring, ((((cQ k).const_mul one_half_pos.le).add round).add base.1.convex).congr fun _ => by dsimp; ring⟩
      ((small.and (S.top.eventually_ge_atTop 1)).mono fun _ e => ⟨e.1.1, small_cast e.1.2 rfl (base.1.convex.const_mul (sub_nonneg.2 e.2))
        (((half k).add round).congr fun _ => by dsimp [S']; ring) (mul_pos ε0 two_pos).le ε₂⟩)
  have pol {k} {h W : Deg H} (p : IsConvex h.1) (q : IsConvex W.1) (i) : IsConvex ((1 / 2 : ℝ) • (⟨_, dQ k⟩ + ⟨_, dR⟩) + (y / 2) • h + W + Z + (S.N (s i) - 2) • Z : Deg H).1 :=
    ((((half k).add (p.const_mul (half_pos y0).le)).add q).add (cY i)).congr fun _ => by dsimp; ring
  have zero : IsConvex (0 : Deg H).1 := (convex P).Convex.zero_mem
  have rest := (half 1).add (ch.const_mul (half_pos y0).le)
  have above (i) : IsConvex ((C i).p.1 - ((1 / 2 : ℝ) • (D.polytope j 1 + D.rest) + (y / 2) • h.1 + (S.N (s i) - 1) • Z.1)) :=
    (rest.add base.1.convex).congr fun _ => by rw [ep, first]; dsimp; ring
  have unit (i) (b : ℝ) : IsConvex (b • ((u i).1 - ((1 - κ) • (D.polytope j g + y • h.1 ∘ D.turn g) + (1 - r) • D.rest + (S.N (s i) - 1) • Z.1))) :=
    ((D.hull_sub (c.Θ.γ 0) (resGL n g.toGL • c.Θ.γ 0) (resGL n g.toGL • c.Θ.Φ j) (b * (1 - κ))).add (D.toModel.isPull.convex
      (.of_unit (Submodule.smul_mem _ (b * κ) (D.shtukas.units.unit (c.Θ.γ 0 - resGL n g.toGL • c.Θ.γ (term i))))))).congr fun _ => by rw [eu, polytope, Thetas.polar]; dsimp; ring
  have cU := (cQ g).add (ch'.const_mul y0.le); have cS := cR.const_mul (show 0 ≤ 1 - r by linarith only [r₂])
  have above' (i) := ((unit i 1).add (cU.const_mul (sub_nonneg.2 mκ.2))).add (cR.const_mul (sub_nonneg.2 r₂))
  have fixed {A} (deg : A ∈ Deg H) : ∃ k ≥ (1 : ℝ), ∀ i, IsConvex (k • (C i).p.1 - (A + S.N (s i) • Z.1)) := by
    obtain ⟨k, l, dom⟩ := ((eventually_ge_atTop 1).and ((am.smul y0).eventually ⟨A, deg⟩)).exists
    exact ⟨k, l, fun i => ((IsConvex.add dom.2 ((cZ i).const_mul (sub_nonneg.2 l))).add (((cQ 1).add cR).const_mul (zero_le_one.trans l))).congr fun _ => by
      rw [ep, first]; dsimp; ring⟩
  have into (i) {A} (m : A ∈ Deg H) : A ∈ Deg (C i).H := by rwa [same]
  have k0 : 0 < 1 - κ := by linarith only [mκ.2]
  refine ⟨fun i => (C i).p + y • ⟨_, into i keeps⟩, ?_, ⟨fun p' more => ?_, ?_⟩, fun θ θ0 => ?_, ⟨fun p' more => ?_, ?_⟩, fun p' more => ?_⟩
  · simp only [List.forall_mem_cons]
    have ample (i) : IsAmple (C i).A (u i) := let ⟨b, p, l⟩ := am'.smul (mul_pos k0 y0)
      ⟨b, p, ((((IsConvex.add l (unit i 1)).add (cY i)).add ((cQ g).const_mul k0.le)).add cS).congr fun p => by
        change (1 - κ) * y * (ExactTestTheory.relabel (D.turn g) h).1 p - b * H.1 p + _ + _ + _ + _ = (u i).1 p - b * (C i).H.1 p
        rw [eh, congrArg (·.1 p) (same i)]; dsimp; ring⟩
    have ample' (i) := (C i).ample.add (show y • (⟨_, into i keeps⟩ : Deg (C i).H) ∈ _ from ch'.const_mul y0.le)
    obtain ⟨⟨k, -, l⟩, k', -, l'⟩ := And.intro (fixed (add_mem ((Deg H).smul_mem (1 - κ) (add_mem (dQ ⟨g, label⟩) ((Deg H).smul_mem y keeps))) ((Deg H).smul_mem (1 - r) dR)))
      (fixed ((Deg H).smul_mem y keeps))
    have size (p) : 0 ≤ y * h.1 p ∧ y * h.1 p ≤ r₀ * majorant p :=
      ⟨mul_nonneg y0.le (mem.1 p), (mul_le_mul_of_nonneg_left (mem.2 p) y0.le).trans ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right y₂.le (majorant_pos p).le))⟩
    refine ⟨⟨isFixed_p, close_of (C · |>.ample.nef) (close wide g g₂ _ (.head _) _ fun i p => ?_)⟩,
      ⟨⟨ample, k, .of_forall fun i => .of_nef (ample i).nef ((((l i).add (unit i (-1))).add base.1.convex).congr fun _ => by dsimp; ring)⟩,
        close_of (ample · |>.nef) (close wide g g₂ _ (.tail _ (.head _)) _ fun i p => ?_)⟩,
      ⟨⟨ample', k' + 1, .of_forall fun i => .of_nef (ample' i).nef (((l' i).add (cZ i)).congr fun _ => by dsimp; ring)⟩,
        close_of (ample' · |>.nef) (close wide g g₂ _ (.head _) _ fun i p => ?_)⟩, nofun⟩
    all_goals
      have z : 0 ≤ Z.1 p := nonneg base p; have up := (size (D.turn g p)).1
      simp only [Submodule.coe_add, Submodule.coe_smul, eq, ep, eu, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, LinearMap.funLeft_apply, abs_le]
      constructor <;> linarith only [z, size p, size (D.turn g p), mul_nonneg r0 (D.rest_nonneg p), mul_le_mul_of_nonneg_right r₁ (D.rest_nonneg p), mul_nonneg mκ.1.le up, mul_nonneg k0.le up]
  · exact deep_cast (deep_comp (s := s) (H := fun _ => H) (D' := (S.𝒵 <| s ·)) (main good.own a0 Δ0 am own 1 one 0 le_rfl zero).1 lim (fun _ => subset_rfl) :) same et
      (.of_forall fun i => ⟨pol ch zero i, ((above i).add (more i)).congr fun _ => by dsimp [S']; ring⟩) (by positivity) w0 Δ₁.le
  · exact (lim.eventually small).mono fun i e => small_cast e.2 (same i) (cY i) (((above i).add rest).congr fun _ => by dsimp; ring) (mul_pos ε0 two_pos).le ε₃
  · obtain ⟨⟨_, _, polar⟩, M, M0, le⟩ := And.intro wide.polar wide.above
    obtain ⟨k, tail⟩ := exists_tail polar (edge polar) (div_pos θ0 M0)
    replace tail : ∀ᶠ i in 𝒰, X.Effective (θ • (C i).q.1 - |D.π (c.Θ.div D.χ j k) ⊔ 0 + l • D.rest - (C i).e.1|) := tail.mono fun i e => by
      rw [wide.e, add_sub_add_right_eq_sub]
      exact e.mono (sub_le_sub_right ((smul_le_smul_of_nonneg_left (le i) (div_pos θ0 M0).le).trans_eq (by rw [smul_smul, div_mul_cancel₀ _ M0.ne'])) _)
    obtain ⟨cW, dW, W0⟩ := And.intro (cV k) (And.intro (dV k) (add_nonneg (le_sup_right (a := D.π (c.Θ.div D.χ j k))) (smul_nonneg l0.le D.rest_nonneg)))
    generalize D.π (c.Θ.div D.χ j k) ⊔ 0 + l • D.rest = W at cW dW W0 tail
    refine ⟨fun i => ⟨W, into i dW⟩, fun _ => ⟨cW, W0⟩, fun b b0 l => ?_,
      (fixed dW).imp fun _ l => tail.mono fun i => .intro (.of_nef cW (((l.2 i).add (cZ i)).congr fun _ => by dsimp; ring))⟩
    refine deep_cast (deep_comp (s := s) (H := fun _ => H) (D' := fun i => insert (b • W) (S.𝒵 (s i))) ((main good.own a0 Δ0 am own 1 one ⟨W, dW⟩ W0 cW).2
      cW W0 b b0 (((rest.add base.1.convex).add (cW.const_mul (show 0 ≤ 1 - slack * b by grw [K₁, l, sub_self]))).congr fun _ => by dsimp [fastFactor, slowFactor]; ring)
      ((S.top.eventually_ge_atTop 1).mono fun i z => forall_eq.2 ⟨smul_nonneg b0.le W0, b • ⟨W, dW⟩, rfl, ?_⟩)) lim (fun _ => subset_rfl) :) same et
      (.of_forall fun i => ⟨pol (W := ⟨W, dW⟩) ch cW i, (above i).congr fun _ => by dsimp [S']; ring⟩) (by positivity) w0 Δ₂.le
    exact Dom.more (Y := X.self) (h := ⟨W, dW⟩) (.refl (cW.const_mul b0.le)) cW ((rest.add (base.1.convex.const_mul (sub_nonneg.2 z))).congr fun _ => by dsimp [S']; ring) (inv_pos.2 c₂).le
      (by rw [← mul_one (_ : ℝ)⁻¹, le_inv_mul_iff₀ c₂]; grw [K₂, l])
  · exact deep_cast (deep_comp (s := s) (H := fun _ => H) (D' := (S.𝒵 <| s ·))
      (main (good.moved _ moves) a0 Δ0 am' (by simpa [eh] using bound (b := 0) (b' := 1) (by simp) (by simp)) ⟨g, label⟩ g₁ 0 le_rfl zero).1 lim
      (fun _ => subset_rfl) :) same et' (.of_forall fun i => ⟨pol am'.nef zero i,
        (((above' i).add (more i)).add (flat i).1).congr fun _ => by dsimp [S']; rw [eh]; dsimp; ring⟩) (by positivity) w0 Δ₁.le
  · exact (lim.eventually small).mono fun i e => small_cast e.2 (same i) (cY i)
      (((((unit i 1).add (cU.const_mul k0.le)).add cS).add (flat i).1).congr fun _ => by dsimp; ring) (mul_pos ε0 two_pos).le ε₃
  have sub {H'} {a b : Transport.Test H'} {a' b' : Transport.Test H} (e : H' = H) (p : a ≍ w • a') (q : b ≍ w • b') : a - b ≍ w • (a' - b') := by subst e; cases p; cases q; rw [smul_sub]
  exact deep_cast (deep_comp (s := s) (H := fun _ => H) (D' := (S.𝒵 <| s ·)) (main (good.difference moves Δ0.le ch am'.nef base.1.convex) ε0 (by positivity) (am.add am'.nef)
    (by simpa [eh] using bound (b := 1) (b' := 1) (by simp) (by simp)) 1 one 0 le_rfl zero).1 lim (fun _ => subset_rfl) :) same (fun i => sub (same i) (et i) (et' i))
    (.of_forall fun i => ⟨pol (h := h + ExactTestTheory.relabel (D.turn g) h) (am.add am'.nef).nef zero i,
      (((above i).add (more i)).add (ch'.const_mul (half_pos y0).le)).congr fun _ => by dsimp [S']; rw [eh]; dsimp; ring⟩) (by positivity) w0 Δ₃.le

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
