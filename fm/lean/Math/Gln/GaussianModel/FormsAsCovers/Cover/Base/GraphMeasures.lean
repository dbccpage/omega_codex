import Gln.GaussianModel.FormsAsCovers.Cover.Base.ConvexMajorant
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.LaplaceUniqueness
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.LiesOver

noncomputable section

namespace FormsAsCovers.Cover.GraphMeasures
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Tests NumberField Real Space Filter
open FormsAsCovers.Graph.Base (cut)
open Link (cut_nonneg cut_le cut_eq_one cut_eq_zero)

variable {Y : GaussianFoundations.Flow} {K : ℝ} {W : ℝ → ℝ} {θ θ' φ ψ : Y → ℝ}

variable (Y K) in
def weightDominated : Submodule ℝ (Y → ℝ) where
  carrier := {θ | ∃ W, Late K W ∧ ∀ y, |θ y| ≤ W (Y.pos y)}
  zero_mem' := ⟨0, .of_compact continuous_const (by simp) .zero, by simp⟩
  add_mem' := fun ⟨_, a, l⟩ ⟨_, b, k⟩ => ⟨_, a.add b, fun y => (abs_add_le ..).trans (add_le_add (l y) (k y))⟩
  smul_mem' := fun t _ ⟨_, a, l⟩ => ⟨_, a.mul (W' := fun _ => |t|) continuous_const (by simp) fun _ => le_rfl, fun y => by dsimp; grw [abs_mul, l]⟩

theorem Late.mem (h : Late K W) : W ∘ Y.pos ∈ weightDominated Y K := ⟨W, h, fun _ => (abs_of_nonneg (h.2 _)).le⟩

theorem weightDominated_le (l : 2 ≤ K) : weightDominated Y K ≤ weightDominated Y 2 := fun _ => .imp fun _ => .imp_left (·.mono l)

theorem exists_shadow (a : Profile ψ) (K) : ∃ W, Late K W ∧ ψ ≤ W ∘ Y.pos ∧ ∀ t, W t ≠ 0 → ∃ y ∈ tsupport ψ, Y.pos y = t := by
  have c := a.continuous
  have top (t) := Y.isCompact_ker.exists_sSup_image_eq_and_ge ⟨1, by simp⟩ (f := fun g => ψ (Y.real t * g)) (by fun_prop)
  have cont := Y.isCompact_ker.continuous_sSup (f := fun t g => ψ (Y.real t * g)) (by fun_prop)
  choose g m e le using top
  simp only [e] at cont
  have pos (t) : Y.pos (Y.real t * g t) = t := by simpa using m t
  exact ⟨_, .of_compact cont (fun _ => a.1 _) (.intro (a.3.image Y.continuous_pos) fun t n => by_contra fun z => n ⟨_, subset_closure z, pos t⟩),
    fun y => by simpa using le (Y.pos y) (Y.phase y) (by simp), fun t z => ⟨_, subset_closure z, pos t⟩⟩

theorem mem_weightDominated (a : Profile ψ) : ψ ∈ weightDominated Y K := (exists_shadow a K).imp fun _ h => ⟨h.1, fun y => (abs_of_nonneg (a.1 y)).trans_le (h.2.1 y)⟩

variable {P ι : Type} {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {B : Boxes (Fld n) Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} {c : P → Chain n}
  {τ : P → (Y → ℝ) →ₗ[ℝ] ℝ} {fibre : ι → P → ℝ}

structure Lifts (c : Chain n) (τ : (Y → ℝ) →ₗ[ℝ] ℝ) : Prop where
  nonneg {f} : f ∈ weightDominated Y 2 → 0 ≤ f → 0 ≤ τ f
  plain {W : ℝ → ℝ} : Late 2 W → τ (W ∘ Y.pos) = band c (turn n W)

theorem Lifts.mono {c : Chain n} {τ} (h : Lifts c τ) (a : θ ∈ weightDominated Y 2) (b : θ' ∈ weightDominated Y 2) (l : θ ≤ θ') : τ θ ≤ τ θ' := by
  simpa using h.1 (sub_mem b a) (sub_nonneg.2 l)

variable (B 𝒯 c τ fibre) in
structure Obeys (l : Filter P) : Prop where
  lifts : ∀ᶠ p in l, Lifts (c p) (τ p)
  fibre_le (J) : ∃ C > 0, ∀ᶠ p in l, 0 ≤ fibre J p ∧ fibre J p ≤ C * (c p).zFin (B.prime J)
  divides (J) (φ ψ : 𝒯) : B.Divides J φ ψ → ∃ t > 0, ∀ᶠ p in l, min (t * fibre J p) (τ p φ) ≤ τ p ψ
  apart (J) (φ ψ : 𝒯) : Disjoint (tsupport φ.1) (tsupport ψ.1) → ∃ C > 0, ∀ᶠ p in l, 0 < fibre J p → min (τ p φ) (τ p ψ) ≤ C * (c p).zFin (B.prime J)

theorem Obeys.exists_top [Countable ι] [Countable 𝒯] {l : Filter P} [CountableInterFilter l] (h : Obeys B 𝒯 c τ fibre l) :
    ∃ T ∈ l, ∀ ⦃Q : Type⦄ (f : Q → P), (∀ q, f q ∈ T) → Obeys B 𝒯 (c ∘ f) (τ ∘ f) (fibre · ∘ f) ⊤ := by
  choose _ x a using h.2
  choose _ y b using h.3
  choose _ z d using h.4
  simp only [← eventually_countable_forall] at a b d
  exact ⟨_, h.1.and (a.and (b.and d)), fun _ _ m => ⟨(m · |>.1), fun J => ⟨_, x J, (m · |>.2.1 J)⟩, fun J φ ψ e => ⟨_, y J φ ψ e, (m · |>.2.2.1 J φ ψ e)⟩,
    fun J φ ψ e => ⟨_, z J φ ψ e, (m · |>.2.2.2 J φ ψ e)⟩⟩⟩

variable [NeZero n] [IsGauss (Fld n)] [RankOne n] (h : Obeys B 𝒯 c τ fibre ⊤)
include h

theorem Obeys.exists_le (fixed : ∀ p, (c p).IsFixed) (supply : IsDenseProfileMonoid 𝒯) (m : θ ∈ weightDominated Y 2) (cont : Continuous θ) (a : Profile θ⁺) {ε : ℝ} (e : 0 < ε) (J) :
    ∃ φ, Profile φ ∧ (∀ y, θ⁺ y ≤ φ y + ε) ∧ ∃ k ≥ 0, ∀ p, 0 < fibre J p →
      τ p φ ≤ max (τ p θ) 0 + k * min ((c p).zFin (B.prime J) * step (B.prime J)) ((c p).fieldMirror.zFin (B.prime J) * step (B.prime J)) := by
  obtain ⟨r, r0, lt⟩ := ((eventually_ge_atTop 0).and (eventually_pos_lt a.3)).exists
  have up {δ : ℝ} (d : 0 ≤ δ) : Profile fun y => max (θ y - δ) 0 :=
    ⟨by simp, by fun_prop, a.3.mono fun y n z => n (max_eq_right (by linarith [show θ y ≤ 0 from posPart_eq_zero.1 z]))⟩
  have down (δ r : ℝ) : Profile fun y => max (δ - θ y) 0 * cut r (Y.pos y) :=
    ⟨fun _ => mul_nonneg (by simp) (cut_nonneg ..), by fun_prop, .intro (isCompact_abs_pos_sub_le (r + 1) 0) fun y n => by rw [cut_eq_zero (le_of_lt (by simpa using n)), mul_zero]⟩
  have sub {f : Y → ℝ} {S} (c : IsClosed S) (h : ∀ y ∉ S, f y = 0) : tsupport f ⊆ S := closure_minimal (Function.support_subset_iff'.2 h) c
  obtain ⟨φ, m₁, lo₁, hi₁⟩ := supply.between (up e.le) (up (half_pos e).le) fun y k => by
    have : ε ≤ θ y := sub (isClosed_le continuous_const cont) (fun y n => max_eq_right (sub_nonpos.2 (le_of_not_ge n))) k
    grind
  obtain ⟨ν, m₂, lo₂, hi₂⟩ := supply.between (down 0 r) (down (ε / 4) (r + 1)) fun y k => by
    have x : θ y ≤ 0 := sub (isClosed_le cont continuous_const) (fun y (n : ¬θ y ≤ 0) => by simp [le_of_not_ge n]) k
    have z : |Y.pos y| ≤ r + 1 := sub (S := {y | |Y.pos y| ≤ r + 1}) (isClosed_le (by fun_prop) continuous_const) (fun y n => by simp [cut_eq_zero (le_of_not_ge n)]) k
    grw [cut_eq_one z, cut_le]; grind
  obtain ⟨C, _, apart⟩ := h.apart J ⟨φ, m₁⟩ ⟨ν, m₂⟩ <| Set.disjoint_left.2 fun y i j => by
    have : ε / 2 ≤ θ y := sub (isClosed_le continuous_const cont) (fun y (n : ¬ε / 2 ≤ θ y) =>
      ((hi₁ y).trans (by simp [le_of_not_ge n])).antisymm ((supply.1 m₁).1 y)) i
    have : θ y ≤ ε / 4 := sub (isClosed_le cont continuous_const) (fun y (n : ¬θ y ≤ ε / 4) =>
      ((hi₂ y).trans (by simp [le_of_not_ge n])).antisymm ((supply.1 m₂).1 y)) j
    linarith
  obtain ⟨⟨V, v, top, shadow⟩, W, w, le⟩ := And.intro (exists_shadow a 2) (id m)
  have tail := w.mul (W' := (1 - cut r ·)) (by fun_prop) (fun _ => sub_nonneg.2 (cut_le ..)) fun _ => sub_le_self _ (cut_nonneg ..)
  obtain ⟨⟨A, _, near⟩, A', _, far⟩ := And.intro (v.exists_bandOrder_le n) (tail.exists_bandOrder_le n)
  have st : 0 < step (B.prime J) := GraphBandOrders.step_pos
  refine ⟨_, up e.le, fun y => show max (θ y) 0 ≤ _ by grind, (A + (C / step (B.prime J) + A')) * exp r, by positivity, fun p q => ?_⟩
  have k : Lifts (c p) (τ p) := h.lifts p
  have x0 : 0 < (c p).zFin (B.prime J) * step (B.prime J) := (h.fibre_le J).elim fun _ l => mul_pos (pos_of_mul_pos_right (q.trans_le (l.2 p).2) l.1.le) st
  have y0 := mul_nonneg ((c p).fieldMirror.zFin_nonneg (B.prime J)) st.le
  have cases := graph_le (fixed p) (B.prime J)
  replace apart : min (τ p φ) (τ p ν) ≤ C / step (B.prime J) * ((c p).zFin (B.prime J) * step (B.prime J)) := (apart p q).trans_eq (by field_simp)
  have C0 : 0 < C / step (B.prime J) := by positivity
  generalize (c p).zFin (B.prime J) * step (B.prime J) = x, (c p).fieldMirror.zFin (B.prime J) * step (B.prime J) = y, C / step (B.prime J) = C at x0 y0 cases apart C0 ⊢
  have special {σ} (l : |σ| ≤ r) : min x (exp (-σ) * y) ≤ exp r * min x y := by
    rw [mul_min_of_nonneg _ _ (exp_pos r).le]; exact min_le_min (le_mul_of_one_le_left x0.le (one_le_exp r0)) (by grw [neg_le_abs, l])
  have s0 : 0 ≤ exp r * min x y := by positivity
  rw [mul_assoc, add_mul]
  by_cases! thin : ∀ σ, |σ| ≤ r → exp (-σ) * y ≠ x
  · have := near _ (fixed p) _ s0 fun σ z => by
      obtain ⟨u, m, e⟩ := shadow _ z
      have l : |σ| ≤ r := by simpa [e] using (lt u m).le
      exact ((cases σ).resolve_right (thin σ l)).trans (special l)
    have l := k.mono (mem_weightDominated (up e.le)) v.mem (le_trans (fun y => max_le_max_right 0 (sub_le_self _ e.le)) top)
    linarith [k.plain v, le_max_right (τ p θ) 0, show 0 ≤ (C + A') * (exp r * min x y) by positivity]
  obtain ⟨s, l, eq⟩ := thin
  replace far := far _ (fixed p) x x0.le fun σ z => le_trans ((cases σ).resolve_right fun e => z <| by
    obtain rfl : σ = s := by simpa using mul_right_cancel₀ (right_ne_zero_of_mul (e.trans_ne x0.ne')) (e.trans eq.symm)
    simp [cut_eq_one (σ := -σ) (by simpa)]) (min_le_left ..)
  have split := k.mono (mem_weightDominated (up e.le)) (add_mem (add_mem m (mem_weightDominated (supply.1 m₂))) tail.mem) fun u => by
    have := abs_le.1 (le u); have := cut_le r (Y.pos u); have := cut_nonneg r (Y.pos u)
    have ν0 := (supply.1 m₂).1 u; have lo := lo₂ u
    dsimp at lo ⊢
    obtain z | z := le_total 0 (θ u)
    · exact max_le (by nlinarith) (by nlinarith)
    · rw [max_eq_left (by linarith)] at lo; exact max_le (by nlinarith) (by nlinarith)
  have big := special l
  rw [map_add, map_add, k.plain tail] at split; rw [eq, min_self] at big
  have := mul_le_mul_of_nonneg_left big (show 0 ≤ C + A' by positivity)
  obtain l | l := min_le_iff.1 apart <;> linarith [k.mono (mem_weightDominated (up e.le)) (mem_weightDominated (supply.1 m₁)) lo₁, le_max_left (τ p θ) 0, le_max_right (τ p θ) 0,
    show 0 ≤ A * (exp r * min x y) by positivity, show 0 ≤ A' * x by positivity]

theorem Obeys.exists_graph (fixed : ∀ p, (c p).IsFixed) (a : Profile ψ) : ∃ C > 0, ∀ p, 0 < τ p ψ → ∃ y ∈ tsupport ψ, τ p ψ ≤ C * graph (c p) (-Y.pos y) := by
  obtain ⟨W, w, top, shadow⟩ := exists_shadow a 2
  obtain ⟨C, pos, le⟩ := w.exists_bandOrder_le n
  refine ⟨2 * C, by positivity, fun p q => by_contra fun no => ?_⟩
  have k : Lifts (c p) (τ p) := h.lifts p
  have := (k.mono (mem_weightDominated a) w.mem top).trans <| (k.plain w).trans_le <| le _ (fixed p) (τ p ψ / (2 * C)) (by positivity) fun σ ne =>
    (le_div_iff₀' (by positivity)).2 <| le_of_not_ge fun l => no <| (shadow _ ne).imp fun y => .imp_right fun e => by rwa [e, neg_neg]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
  linarith [mul_pos pos q]

omit h

variable [Divisors P]

variable (c τ) in
structure HasOrders (D : Period.Base B (total P) 𝒯) : Prop where
  order : D.order = τ
  fast (p) : D.fast p = (c p).z / fdeg n
  legs : D.z = (fun 𝔭 p => (c p).zFin 𝔭 * step 𝔭) ∧ D.z' = fun 𝔭 p => (c p).fieldMirror.zFin 𝔭 * step 𝔭
  thetas : D.thetas ≤ weightDominated Y 2 ⊓ (flats {p | IsFinite (c p)}).comap (.pi τ)
  continuous {θ : Y → ℝ} : θ ∈ D.thetas → Continuous θ
  theta {θ : Y → ℝ} {p} : θ ∈ D.thetas → 0 ≤ θ → (c p).z = 0 → D.theta θ p = τ p θ
  band {ψ : Y → ℝ} {p} : ψ ∈ 𝒯 → (c p).z = 0 → D.band ψ p ≤ τ p ψ

theorem exists_base (k : IsChains c) : ∀ᶠ K in atTop, ∀ ⦃ι : Type⦄ ⦃B : Boxes (Fld n) Y ι⦄ ⦃τ fibre 𝓕 𝒯 slack⦄, Supplies K 𝓕 𝒯 slack → Obeys B 𝒯 c τ fibre ⊤ →
    (∀ θ ∈ 𝓕, Continuous θ) → (∀ θ ∈ 𝓕, ∃ u ∈ units P, ∀ p, IsFinite (c p) → τ p θ = u p) → (∀ J, (fun p => fibre J p - (c p).z / fdeg n) ∈ units P) →
      ∃ D : Period.Base B (total P) 𝒯, HasOrders c τ D ∧ D.fibre = fibre ∧ ∀ j, D.slack j = 2 • (slack j ∘ Y.pos) ∧ Late 2 (slack j) ∧
        ∀ θ ∈ 𝓕, ∀ ψ ∈ 𝒯, (∀ y, |θ y - ψ y| ≤ slack j (Y.pos y)) → θ ∈ D.thetas := by
  filter_upwards [eventually_ge_atTop 2, eventually_flat k, eventually_above k] with K two flat cover ι B τ fibre 𝓕 𝒯 slack s h smooth unit class_
  have lifts (p) : Lifts (c p) (τ p) := h.lifts p
  let Θ := weightDominated Y K ⊓ ((flats {p | IsFinite (c p)}).comap (.pi τ) ⊓ continuousSubmodule Y ℝ ℝ)
  have late {θ} (m : θ ∈ Θ) := weightDominated_le two m.1
  have wedge {W} (w : IsWedge K W) : Late K W ∧ W ∘ Y.pos ∈ Θ := have l := w.late (by linarith)
    ⟨l, l.mem, show (τ · _) ∈ flats _ by simpa only [(lifts _).plain (l.mono two)] using flat W w, l.1.comp Y.continuous_pos⟩
  have slacks (j) : Late K (slack j) ∧ slack j ∘ Y.pos ∈ Θ := AddSubmonoid.closure_induction (motive := fun W _ => Late K W ∧ W ∘ Y.pos ∈ Θ) (fun _ => wedge)
    ⟨.of_compact continuous_const (by simp) .zero, zero_mem _⟩ (fun _ _ _ _ a b => ⟨a.1.add b.1, add_mem a.2 b.2⟩) (s.mem j)
  have signed {θ χ W} (m : θ ∈ 𝓕) (a : Profile χ) (w : Late K W) (l : ∀ y, |θ y - χ y| ≤ W (Y.pos y)) : θ ∈ Θ :=
    ⟨by simpa using add_mem (show θ - χ ∈ weightDominated Y K from ⟨W, w, l⟩) (mem_weightDominated a), (unit θ m).elim fun u e =>
      ⟨u, -u, Divisors.unit_mem e.1, Divisors.unit_mem (neg_mem e.1), fun p f => by simp [e.2 p f]⟩, smooth θ m⟩
  have ex (θ) (m : θ ∈ Θ) : ∃ V ∈ (total P).Div, 0 ≤ V ∧ ∀ p, (c p).z = 0 → V p = max (τ p θ) 0 := by
    obtain ⟨⟨W, w, l⟩, ⟨H, _, x, -, e⟩, -⟩ := id m
    obtain ⟨N, y, le, neg⟩ := cover W w
    have up (p) := ((lifts p).mono (late m) (w.mono two).mem (le_of_abs_le <| l ·)).trans_eq ((lifts p).plain (w.mono two))
    refine ⟨H ⊓ N ⊔ 0, sup_div (inf_div (mem_div x) (mem_div y)) (zero_mem _), le_sup_right, fun p z => ?_⟩
    by_cases f : IsFinite (c p)
    · simp [← show τ p θ = _ from (e p f).1, (up p).trans (le p f)]
    · simp [neg p z f, (up p).trans_eq (Link.band_eq_zero_of_not_isFinite (k.fixed p) f _)]
  choose! V div pos val using ex
  have bands (ψ) (m : ψ ∈ 𝒯) : ∃ U ∈ (total P).Div, 0 ≤ U ∧ (∀ p, (c p).z = 0 → U p ≤ τ p ψ) ∧ ∀ J, ∀ ε > 0, ∃ φ, Profile φ ∧ (∀ y, ψ y ≤ φ y + ε) ∧ ∃ k ≥ 0,
      ∀ p, 0 < fibre J p → τ p φ ≤ U p + k * min ((c p).zFin (B.prime J) * step (B.prime J)) ((c p).fieldMirror.zFin (B.prime J) * step (B.prime J)) := by
    replace m := s.le m
    induction m using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, zero_mem _, le_rfl, by simp, fun _ _ e => ⟨0, .zero, by simp [e.le], 0, by simp⟩⟩
    | add _ _ _ _ a b =>
      obtain ⟨⟨_, d, p, l, a⟩, _, d', p', l', b⟩ := And.intro a b
      refine ⟨_, add_mem d d', add_nonneg p p', fun p z => by simpa using add_le_add (l p z) (l' p z), fun J ε e => ?_⟩
      obtain ⟨⟨_, a, u, k, x, l⟩, _, b, v, k', y, l'⟩ := And.intro (a J _ (half_pos e)) (b J _ (half_pos e))
      exact ⟨_, a.add b, fun y => by dsimp; linarith [u y, v y], k + k', by positivity, fun p q => by rw [map_add, Pi.add_apply]; linarith [l p q, l' p q]⟩
    | mem _ m =>
      obtain ⟨a, θ, m, W, w, rfl, cont, χ, b, l⟩ := m
      replace m := sub_mem (signed m b (wedge w).1 l) (wedge w).2
      refine ⟨_, div _ m, pos _ m, fun p z => (val _ m p z).trans_le (max_le ((lifts p).mono (late m) (mem_weightDominated a) le_sup_left) ((lifts p).1 (mem_weightDominated a) a.1)),
        fun J ε e => ?_⟩
      obtain ⟨φ, x, y, k, z, l⟩ := h.exists_le k.fixed s.1 (late m) (cont.sub ((wedge w).1.1.comp Y.continuous_pos)) a e J
      exact ⟨φ, x, y, k, z, fun p q => val _ m p ((h.fibre_le J).elim fun _ l => GraphBandOrders.sharp_of_pos (pos_of_mul_pos_right (q.trans_le (l.2 p).2) l.1.le)) ▸ l p q⟩
  choose! U div' pos' under near using bands
  have fast := Plain.leg_convex k.fixed fun b => Set.mem_of_eq_of_mem (funext fun p => (val_anomalyExponent (c p) b).symm) (k.unit (anomalyExponent b).val)
  have slow := Plain.leg_convex (k.fixed · |>.isFixed_fieldMirror) fun b =>
    Set.mem_of_eq_of_mem (funext fun p => (val_fmirror_anomalyExponent (c p) b).symm) (k.unit (anomalyExponent b).exponentFieldMirror.val)
  have leg (c : Chain n) (𝔭) : 0 ≤ c.zFin 𝔭 * step 𝔭 := mul_nonneg (c.zFin_nonneg 𝔭) GraphBandOrders.step_pos.le
  have sharp {c : Chain n} {𝔭} (l : 0 < c.zFin 𝔭 * step 𝔭) : c.z = 0 := GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left l GraphBandOrders.step_pos.le)
  have eq {θ} (m : θ ∈ Θ) (l : 0 ≤ θ) {p} (z) : V θ p = τ p θ := (val θ m p z).trans (max_eq_left ((lifts p).1 (late m) l))
  have nice {ψ} (m : ψ ∈ 𝒯) : ψ ∈ weightDominated Y 2 := mem_weightDominated (s.profile m)
  exact ⟨{
    fast p := (c p).z / fdeg n
    fibre
    fibre_nonneg J p := ((h.fibre_le J).choose_spec.2 p).1
    fibre_class J j := have u := nsmul_mem (class_ J) j
      ⟨add_mem (fast (B.prime J)).2.2 (Divisors.unit_mem u), by rw [sub_eq_add_neg]; exact add_mem (fast (B.prime J)).2.2 (Divisors.unit_mem (neg_mem u))⟩
    z 𝔭 p := (c p).zFin 𝔭 * step 𝔭
    z' 𝔭 p := (c p).fieldMirror.zFin 𝔭 * step 𝔭
    legs_div 𝔭 := ⟨mem_div (fast 𝔭).2.1, mem_div (slow 𝔭).2.1⟩
    legs_nonneg _ := ⟨fun _ => leg .., fun _ => leg ..⟩
    fibre_le J := (h.fibre_le J).elim fun C ⟨_, l⟩ => have : 0 < step (B.prime J) := GraphBandOrders.step_pos
      ⟨C / step (B.prime J), by positivity, fun p => (abs_of_nonneg (l p).1).trans_le ((l p).2.trans_eq (by field_simp))⟩
    flat_fibre _ J := ⟨⟨_, Divisors.unit_mem (class_ J), fun p q => by simp [sharp (lt_min_iff.1 q).1]⟩,
      _, Divisors.unit_mem (neg_mem (class_ J)), fun p q => by simp [sharp (lt_min_iff.1 q).1]⟩
    thetas := Θ
    order := τ
    order_nonneg m l p := (lifts p).1 (late m) l
    theta := V
    theta_div m l := ⟨div _ m, pos _ m, fun _ _ q => eq m l (sharp q)⟩
    order_meet 𝔭 θ m b := (late m).elim fun W ⟨w, le⟩ => (w.exists_meet 𝔭).imp fun C ⟨one, l⟩ => ⟨by positivity, fun p => by
      simp only [Pi.inf_apply]
      rw [abs_of_nonneg (le_min (leg ..) ((lifts p).1 (late m) b)), mul_min_of_nonneg _ _ (by positivity)]
      grw [(lifts p).mono (late m) w.mem (le_of_abs_le <| le ·), (lifts p).plain w]
      exact le_min (min_le_of_left_le (le_mul_of_one_le_left (leg ..) one)) (l _ (k.fixed p))⟩
    flat 𝔭 θ m := by
      obtain ⟨H, K, x, y, e⟩ := m.2.1
      replace e (p) (q : 0 < min ((c p).zFin 𝔭 * step 𝔭) ((c p).fieldMirror.zFin 𝔭 * step 𝔭)) := e p <| isFinite_of_graph (k.fixed p) (GraphBandOrders.exists_graph (k.fixed p)
        (pos_of_mul_pos_left (lt_min_iff.1 q).1 GraphBandOrders.step_pos.le) (pos_of_mul_pos_left (lt_min_iff.1 q).2 GraphBandOrders.step_pos.le)).choose_spec
      exact ⟨⟨H, x, fun p q => (e p q).1⟩, K, y, fun p q => neg_eq_iff_eq_neg.2 (e p q).2⟩
    slack j := 2 • (slack j ∘ Y.pos)
    slack_mem j := ⟨nsmul_mem (slacks j).2 2, nsmul_nonneg (fun _ => (slacks j).1.2 _) 2⟩
    near m := (s.near m).mono fun j ⟨⟨θ, f, l⟩, _⟩ => ⟨_, add_mem (signed f (s.profile m) (slacks j).1 l) (slacks j).2,
      by constructor <;> intro y <;> simp <;> linarith [abs_le.1 (l y)]⟩
    band := U
    band_mem_div := div' _
    bandFunctionNonneg := pos' _
    band_le m a l _ p q := (under _ m p (sharp q)).trans ((lifts p).mono (nice m) (late a) l)
    leBandFunction J ψ m := (s.near m).mono fun j ⟨_, p⟩ θ a l => by
      obtain ⟨ε, e, gap⟩ := (s.profile m).3.exists_forall_le' ((slacks j).1.1.comp Y.continuous_pos).continuousOn p
      obtain ⟨φ, b, le, k, z, k'⟩ := near ψ m J ε e
      refine ⟨k, z, fun p q => ((lifts p).mono (late a) (mem_weightDominated b) fun y => ?_).trans (k' p q)⟩
      replace l : θ y + 2 * slack j (Y.pos y) ≤ ψ y := by simpa using l y
      by_cases i : y ∈ tsupport ψ
      · linarith [le y, show ε ≤ slack j (Y.pos y) from gap y i]
      · linarith [image_eq_zero_of_notMem_tsupport i, b.1 y, (slacks j).1.2 (Y.pos y)]
    divides x y d a b l l' := (h.divides _ ⟨_, x⟩ ⟨_, y⟩ d).imp fun t => .imp_right fun k p =>
      (min_le_min_left _ ((lifts p).mono (late a) (nice x) l)).trans ((k p).trans ((lifts p).mono (nice y) (late b) l')) },
    ⟨rfl, fun _ => rfl, ⟨rfl, rfl⟩, inf_le_inf (weightDominated_le two) inf_le_left, (·.2.2), fun m l z => eq m l z, fun m z => under _ m _ z⟩, rfl,
    fun j => ⟨rfl, (slacks j).1.mono two, fun _ f _ m => signed f (s.profile m) (slacks j).1⟩⟩

end FormsAsCovers.Cover.GraphMeasures
