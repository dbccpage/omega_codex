import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GoodPrime.ModulusBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDivisorRoot
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Finset FormsAsCovers.Summit.Transport
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Summit.Transport.Frame (rowModuleFunctor rowsOf points pointsIso)
open Grand.Limit (Divisors IsConvex)
open Filter Topology
open Fibres.Polytope (exists_direct isoError_iso thin_le_at)
open Layers (Family slight slight_pos)

variable {P P' I : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {ω : ℝ → ℝ} {a c m K ε : ℝ}

def pushed (d d' : ℕ) (ω : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 1 / 2 then (1 + cost d' 1) * ω x else 1 + cost d 1

theorem tendsto_pushed (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (d d') : Tendsto (pushed d d' ω) (𝓝[>] 0) (𝓝 0) :=
  (mul_zero (1 + cost d' 1) ▸ lim.const_mul _).congr' (mem_of_superset (Ioc_mem_nhdsGT one_half_pos) fun _ m => (ite_eq_left m.2).symm)

section
variable {pull : (P → ℝ) → P' → ℝ} {H : (convex P).Convex} {H' : (convex P').Convex} {h : Deg H} {h' : Deg H'}

abbrev under (Y : X'.Over) (κ : FormsAsCovers.Summit.Change X.k X.F Y.K Y.F) : X.Over := ⟨Y.K, Y.F, κ⟩

set_option maxHeartbeats 800000 in
theorem exists_under {Y : X'.Over} {E : Y.Cx H'} {D'} (fine : IsFine D' h' E) (mod : HasModulus h' ω m E) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (isPull : IsPull pull) {κ}
    (ring : (under (X := X) Y κ).Ring →+* Y.Ring) (const : ∀ c, ring ((under Y κ).const c) = Y.const c) (keeps : ∀ {u s}, s ∈ (under Y κ).all.sec u → ring s ∈ Y.all.sec (pull u))
    (dom : pull H.1 ∈ Deg H') (proper : Tests.Filtration.Map.IsProper (⟨isPull.deg dom, ring, keeps⟩ : (under Y κ).all.Map Y.all H H'))
    (am : IsAmple (X.self.all.rich H) h) (le : IsConvex (h'.1 - pull h.1)) : ∃ F : (under Y κ).Cx H, F.obj.chi = E.obj.chi ∘ isPull.deg dom ∧
      (∀ {D} {g : Deg H}, IsConvex (h'.1 - pull g.1) → (∀ Z ∈ D, pull Z ∈ D') → IsFine D g F) ∧ Transport.size h F ≤ (d + 1) * cost d' d * Transport.size h' E ∧
        HasModulus h (pushed d d' ω) ((d + 1) * cost d' d * m) F := by
  have c₁ := cost_twist_constant_pos d' d; have c₂ := cost_twist_constant_pos d 1; have c₃ := cost_twist_constant_pos d' 1
  replace am : IsAmple ((under Y κ).all.rich H) h := am
  let φ : (under Y κ).all.Map Y.all H H' := ⟨isPull.deg dom, ring, keeps⟩
  obtain ⟨F, rows, iso⟩ : ∃ F : (under Y κ).Cx H, (∀ a, F.obj.hl a = E.obj.hl (isPull.deg dom a)) ∧ _ := exists_direct am proper.axes E
  have up {g a : Deg H} (le : IsConvex (h'.1 - pull g.1)) (k : Dom ((under Y κ).all.rich H) g a) : Dom (Y.all.rich H') h' (isPull.deg dom a) :=
    .mono (h := isPull.deg dom g) ⟨by rw [← map_add]; exact isPull.convex k.1, by rw [← map_sub]; exact isPull.convex k.2⟩ (by exact le)
  have self := up le (.refl am.nef)
  have near {n} (m : n ∈ range (d + 1)) : Dom (Y.all.rich H') ((d : ℝ) • h') (isPull.deg dom (n • h)) :=
    ((self.smul n.cast_nonneg).of_le self.nef (Nat.cast_le.2 (mem_range_succ_iff.1 m))).congr rfl (by rw [map_nsmul, Nat.cast_smul_eq_nsmul])
  have small : Transport.size h F ≤ (d + 1) * cost d' d * Transport.size h' E := (size_eq_sum ..).trans_le <| (sum_le_card_nsmul _ _ _ fun n m =>
    (congrArg (fun x => (finiteSupportSum x).toReal) (rows _)).trans_le (row_le self.nef (near m) E)).trans_eq (by simp [mul_assoc])
  have few := small.trans (mul_le_mul_of_nonneg_left mod.size (by positivity))
  have tame : HasModulus h (pushed d d' ω) ((d + 1) * cost d' d * m) F := by
    refine ⟨few, fun x ⟨p, l⟩ => ?_⟩
    unfold pushed; split_ifs with half
    swap; · exact (thin_le_size am.nef (K := 1) (.of_abs am.nef ((abs_of_pos p).trans_le l)) _ F).trans (by rw [mul_comm]; gcongr)
    have : 0 ≤ thinAt h' x E := thin_nonneg ..
    suffices thinAt h x F ≤ (d + 1) * cost d' d * ((1 + cost d' 1) * thinAt h' x E) by grw [this, mod.thin x ⟨p, l⟩]; exact le_of_eq (by ring)
    refine thin_le_of (by positivity) fun y ⟨g, s, k, unit, e⟩ mem => ?_
    have bound : loss h' (isPull.deg dom (x • h)) (φ.alg y) E ≤ (1 + cost d' 1) * thinAt h' x E :=
      (loss_le_thin (U := injective Y H') (g := isPull.deg dom (x • h)) ⟨_, _, φ.mem k, unit.map _, e ▸ (φ.alg_of k).symm⟩ (φ.alg_mem _ _ mem)).trans
        (thin_le_at self.nef (map_smul (isPull.deg dom) x h ▸ self.smul p.le) half E)
    rw [loss_eq_sum]
    refine (sum_le_card_nsmul _ _ (cost d' d * ((1 + cost d' 1) * thinAt h' x E)) fun n k => ?_).trans_eq (by simp [mul_assoc])
    grw [← bound, ← loss_tw self.nef (near k), loss_eq, ← IsSize.le_total (isSize_lossAt ..), lossAt_tw, zero_add, ← map_add, add_comm (x • h) (n • h)]
    refine ((hasSum_lossAt ..).unique ((hasSum_lossAt ..).congr_fun fun j => ?_)).le
    exact (isoError_iso (iso j).some ..).trans (congrArg isoError (GrMod.restrict_act _ _ _ _ (by simpa using mem)))
  have thick : IsThick F := (isThick_iff am).2 (squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (mem_of_superset (Ioc_mem_nhdsGT one_pos) tame.thin)
    (by simpa only [mul_zero] using (tendsto_pushed lim d d').const_mul ((d + 1) * cost d' d * m)))
  have ranks {a b x} (m : x ∈ (under Y κ).all.deg H (b - a)) : rank ((coh 0 F).act a b x) = rank ((coh 0 E).act (isPull.deg dom a) (isPull.deg dom b) (φ.alg x)) := by
    obtain ⟨i⟩ := iso 0
    have this (a) : IsIso (i.hom.app a) := ((GrMod.eval _ _ a).mapIso i).isIso_hom
    have same := congrArg rank (i.hom.comm a b x)
    rw [rank_comp_mono, rank_epi_comp] at same
    exact Eq.trans (by first | exact same | exact same.symm) (congrArg rank (GrMod.restrict_act φ.deg _ φ.alg_mem (coh 0 E) m))
  refine ⟨F, funext fun a => by simp only [Function.comp_apply, Large.chi, rows], fun le sub => ⟨fun a k j n => (congrFun (rows a) j).trans (fine.regular (up le k) j n), thick,
    ⟨rowsOf F, ⟨fun _ => (pointsIso _).inv.app _, fun _ _ _ => (pointsIso _).inv.naturality _⟩, fun a k => ⟨((pointsIso _).app _).isIso_inv.epi_of_iso, ?_⟩⟩,
    fun Z m a x b y sum => ?_⟩, small, tame⟩
  · have e := (rowModuleFunctor _ _).mapIso (iso 0).some
    have : IsIso (e.hom.app a) := ((GrMod.eval _ _ a).mapIso e).isIso_hom
    refine Model.Over.IsOver.sub ?_ e.hom ((Rate.elen_kernel_eq_Rk _).symm.trans (elength_zero (isZero_kernel_of_mono _)))
    refine (fine.lies.rows (up le k)).imp fun n ⟨ι, null, act⟩ => ⟨ι, null, fun c v => .trans (congrArg (fun u => ι ((points _).map (InducedCategory.Hom.hom u) v)) ?_) (act c v)⟩
    exact (GrMod.restrict_act φ.deg φ.alg φ.alg_mem (coh 0 E) (Tests.Filtration.of_mem (F := (under Y κ).all) (a - a) _)).trans
      (congrArg _ ((φ.alg_of (Model.Over.const_mem_sub c a)).trans (congrArg₂ Y.all.of (map_sub ..) (const c))))
  by_cases one : 1 ∈ (under Y κ).all.sec ↑(b - a)
  · rw [ranks (Tests.Filtration.of_mem ..), φ.alg_of one, map_one, map_sub]
    exact fine.lies.kills _ (sub Z m) _ (up le x) _ (up le y) ((isPull.linear.map_add ..).symm.trans (congrArg pull sum))
  simp only [Tests.Filtration.of, one, dite_false]; simp

theorem exists_image {Y : X'.Over} {E : Y.Cx H'} {D'} (fine : IsFine D' h' E) (mod : HasModulus h' ω m E) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (f : X.Hom X' pull)
    (dom : pull H.1 ∈ Deg H') (am : IsAmple (X.self.all.rich H) h) (le : IsConvex (h'.1 - pull h.1)) : ∃ F : (f.under Y).Cx H, F.obj.chi = E.obj.chi ∘ f.isPull.deg dom ∧
      (∀ {D} {g : Deg H}, IsConvex (h'.1 - pull g.1) → (∀ Z ∈ D, pull Z ∈ D') → IsFine D g F) ∧ Transport.size h F ≤ (d + 1) * cost d' d * Transport.size h' E ∧
        HasModulus h (pushed d d' ω) ((d + 1) * cost d' d * m) F :=
  exists_under fine mod lim f.isPull (κ := (f.under Y).change) (f.same Y).ring (f.same Y).ring_const (f.same Y).mem_sec dom ((f.same Y).isProper dom) am le

variable [NeZero d] {Y : X.Over} {E : Y.Cx H} {D D' : Set (P → ℝ)} (f : IsFine D h E) (big : X.IsBig H) (am : IsAmple (X.self.all.rich H) h) (small : AreSmall X.self D (slight d • h))
include f big am small

theorem annihilates_of_fine_sheaf {Z : Deg H} (m : Z.1 ∈ D) : Frame.KilledByEquation Z E :=
  let ⟨_, r⟩ := (Layers.frames d).2 big am Y
  (Frame.killedByEquation_iff (small _ m).1).2 (r.kills (Layers.price_areSmall_inv_smul_of_areSmall (X := X) am small) f m)

theorem fine_larger (le : ∀ u ∈ D', ∃ z ∈ D, z ≤ u) : IsFine D' h E := ⟨f.regular, f.thick, f.lies.field, fun u m => by
  obtain ⟨z, k, l⟩ := le u m
  obtain ⟨p, g, rfl, -⟩ := small z k
  exact (f.on p (annihilates_of_fine_sheaf f big am small k) l).lies.kills u (.inl rfl)⟩

end

section
variable {H : I → (convex P).Convex} {l : Filter I} {t : ∀ i, Test (H i)} {D : I → Set (P → ℝ)} {h : ∀ i, Deg (H i)}

theorem eventually_mul_le (A : ℝ) (pos : 0 < ε) : ∀ᶠ η in 𝓝 0, A * η ≤ ε := ((continuous_const_mul A).tendsto' 0 0 (mul_zero A)).eventually_le_const pos

theorem le_of_deep (k : Deep X l t D h a) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (pos : 0 < ε) : ∀ᶠ i in l, ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (H i)⦄ ⦃m⦄,
    IsFine (D i) (h i) E → HasModulus (h i) ω m E → |value (t i) E| ≤ a * Transport.size (h i) E + ε * m := by
  obtain ⟨η, η0, half, one⟩ := ((eventually_mul_le 2 pos).and (eventually_le_nhds one_pos)).exists_gt
  obtain ⟨ι, _, b, θ, w, sum, k⟩ := k (ω := fun x => ω x + x) (by simpa using lim.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) η η0
  refine k.mono fun i k Y E m fine mod => (k fine).trans ?_
  have m0 := (size_nonneg (h i) E).trans mod.size
  have : gauges (h i) b θ E ≤ m * η := le_trans (by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := w.nonneg j; have := w.pos j
    grw [Transport.gauge, mod.thin _ ⟨w.pos j, (w.le j).trans one⟩, mod.size]; exact le_of_eq (by ring)) (mul_le_mul_of_nonneg_left sum m0)
  nlinarith only [this, mod.size, η0, half, m0]

theorem deep_of_weight [l.IsCountablyGenerated] (nef : ∀ᶠ i in l, IsConvex (h i).1) (a0 : 0 ≤ a) (bound : ∀ ⦃ω : ℝ → ℝ⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∀ᶠ i in l,
    ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx (H i)⦄, ∀ m > 0, IsFine (D i) (h i) E → HasModulus (h i) ω m E → |value (t i) E| ≤ (a + ε) * m) : Deep X l t D h a := by
  refine Prime.deep_of_modulus nef a0 fun ω lim ε pos => ?_
  obtain ⟨δ, δ0, small, one⟩ := ((eventually_mul_le (a + 2) pos).and (eventually_le_nhds one_pos)).exists_gt
  refine (bound (ω := (|ω ·| / δ)) (by simpa using lim.abs.div_const δ) δ δ0).mono fun i k Y E m fine mod => le_of_forall_pos_le_add fun η η0 => ?_
  have s0 := size_nonneg (h i) E
  have m0 := s0.trans mod.size
  refine (k (Transport.size (h i) E + η / (a + δ) + δ * m) (by positivity) fine ⟨le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity),
    fun x o => (mod.thin x o).trans ?_⟩).trans ?_
  · grw [le_abs_self (ω x), add_mul]; exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by field_simp))
  rw [mul_add, mul_add, mul_div_cancel₀ _ (by positivity)]
  nlinarith only [mod.size, δ0, small, m0, mul_le_mul_of_nonneg_right one (mul_nonneg δ0.le m0)]

theorem deep_shorter (k : Deep X l t D (K • h ·) a) (one : 1 ≤ K) (frames : HasFrames d K c) (big : ∀ i, X.IsBig (H i)) (am : ∀ i, IsAmple (X.self.all.rich (H i)) (h i))
    (small : ∀ i, AreSmall X.self (D i) (c⁻¹ • h i)) (a0 : 0 ≤ a) : Deep X l t D h (c * cost d K * a) := fun ω lim ε pos => by
  have c0 := one_pos.trans_le frames.1; have K0 := one_pos.trans_le one; have := cost_twist_constant_pos d K
  obtain ⟨η, η0, x, y, z⟩ := ((eventually_mul_le (2 * K) one_pos).and ((eventually_mul_le (2 * K) pos).and (eventually_mul_le (c * cost d K) pos))).exists_gt
  obtain ⟨ι, _, b, θ, w, sum, k⟩ := k (Transport.tendsto_stretch lim (2 * c * cost d K) (mul_pos two_pos K0)) η η0
  have le (j) := mul_le_mul_of_nonneg_left (w.le j) K0.le
  refine ⟨ι, ‹_›, fun j => 2 * c * (cost d K * b j), fun j => 2 * (K * θ j), ⟨fun j => by have := w.nonneg j; positivity, fun j => by have := w.pos j; positivity, fun j => by linarith [le j]⟩,
    (sum.trans (by nlinarith only [y, one, η0])).trans_eq' (sum_congr rfl fun _ _ => by simp only [← mul_assoc]; ring), k.mono fun i k Y E fine => ?_⟩
  refine (Bounded.shorter (a := (a + η) * cost d K) (b := (cost d K * b ·)) (θ := (K * θ ·)) (fun Y E fine => (k fine).trans ?_) frames (big i) (am i) (small i)
    ⟨fun j => mul_nonneg this.le (w.nonneg j), fun j => mul_pos K0 (w.pos j), fun j => by linarith [le j]⟩ (by positivity) fine).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (size_nonneg ..)) (by simp only [gauges, mul_sum, mul_assoc, le_rfl]))
  have nef : h i ∈ (Y.all.rich (H i)).nef := (am i).nef
  have dom : Dom (Y.all.rich (H i)) (K • h i) (K • h i) := .of_abs nef (abs_of_pos K0).le
  have few := Transport.size_le nef dom E; have s0 := size_nonneg (h i) E
  refine add_le_add (by grw [few, mul_assoc]) (sum_le_sum fun j _ => ?_)
  have := w.nonneg j; have := w.pos j
  have thin : thinAt (K • h i) (θ j) E ≤ cost d K * thinAt (h i) (K * θ j) E := by rw [thinAt, smul_smul, mul_comm (θ j)]; exact Transport.thin_le nef dom _ _ E
  grw [Transport.gauge, Transport.gauge, thin, few, ← mul_le_mul_of_nonneg_right (le_mul_of_one_le_left this.le one) s0]; exact le_of_eq (by ring)

end

variable [NeZero d] {F : Family X} {t : F.Tests} {D : F.I → Set (P → ℝ)} {M R W : P → ℝ} {n : ℕ}

variable (F) in
abbrev unscaledFamily : Family X := { F with
  N _ := 1
  pos _ := one_pos
  base := ⊥
  posPart := by rintro _ (rfl : _ = 0); exact posPart_zero
  scaled := by rintro _ (rfl : _ = 0); exact ⟨1, one_pos, fun i => by constructor <;> simpa using! (F.ample i).nef⟩ }

omit [NeZero d] in
theorem unscaledFamily_add (u) : (unscaledFamily F).add u D = fun i => insert u (D i) := funext fun _ => congrArg (insert · _) (one_smul ℝ u)

theorem small_insert (small : F.Small D) (pos : 0 ≤ M) (dom : (unscaledFamily F).Dom (slight d) M) : F.Small fun i => insert M (D i) :=
  unscaledFamily_add (F := F) M ▸ Family.Small.add (F := unscaledFamily F) small pos dom

variable [F.l.IsCountablyGenerated] (top : Tendsto F.N F.l atTop) (mR : R ∈ F.base)
include top mR

theorem deep_thin (crude : F.Deep t D c) (small : F.Small fun i => insert R (D i)) : F.Deep t (fun i => insert R (D i)) 0 := by
  refine Prime.deep_of_modulus (.of_forall (F.ample · |>.nef)) le_rfl fun ω lim ε pos => ?_
  obtain ⟨⟨x, x0, dom⟩, θ, tiny, θ0, half⟩ := And.intro (F.scaled mR)
    (((lim.const_mul (|c| * (1 + cost d 1))).eventually_le_const (u := ε / 2) (by simpa)).and (Ioc_mem_nhdsGT one_half_pos)).exists
  filter_upwards [le_of_deep crude lim (half_pos pos), top.eventually_ge_atTop (x / θ)] with i k large Y E m fine mod
  obtain ⟨p, g, rfl, -⟩ := small i R (.inl rfl)
  replace dom := (dom i).smul (show |(F.N i)⁻¹| ≤ θ / x by rw [abs_of_pos (inv_pos.2 (F.pos i)), ← inv_div]; exact inv_anti₀ (by positivity) large)
  rw [inv_smul_smul₀ (F.pos i).ne', smul_smul, div_mul_cancel₀ _ x0.ne'] at dom
  have few : Transport.size (F.h i) E ≤ along (F.h i) g E := (size_le_loss (annihilates_of_fine_sheaf fine (F.big i) (F.ample i) (small i) (.inl rfl))).trans_eq
    (by rw [Tests.Cox.form_g]; exact congrArg (loss _ _ · E) (ite_eq_left p))
  have := cost_twist_constant_pos d 1; have s0 := size_nonneg (F.h i) E
  grw [k (fine.fewer (Set.subset_insert ..)) mod, le_abs_self c, zero_mul, few, along_le_thinAt (Y := Y) (x := θ) (F.ample i).nef p ⟨dom.1, dom.2⟩ half, mod.thin θ ⟨θ0, by linarith⟩]
  nlinarith only [tiny, s0.trans mod.size]

variable (a0 : 0 ≤ a) (M0 : 0 ≤ M) (R0 : 0 ≤ R) (first : (unscaledFamily F).Dom (slight d / 4) M) (second : (unscaledFamily F).Dom (slight d / 4) R) (pos : 0 < n)
include a0 M0 R0 first second pos

theorem deep_join (small : F.Small D) (crude : F.Deep t D c) (k : F.Deep t (fun i => insert ((n : ℝ)⁻¹ • M) (D i)) a) :
    F.Deep t (fun i => insert (M + R) (D i)) (Family.singleCutConstant d * a) := by
  have s0 := slight_pos d
  have thin := deep_thin top mR crude (small_insert small R0 (second.mono (by linarith)))
  have := Family.Small.chain (F := unscaledFamily F) (t := t) (D := D) (u := (n : ℝ)⁻¹ • M) (v := R) small (by rw [unscaledFamily_add]; exact k) (by rw [unscaledFamily_add]; exact Family.mono (F := F) thin a0) a0
    (S := fun j => ((min j n : ℕ) / n : ℝ) • M + ((min (j - n) 1 : ℕ) : ℝ) • R) (n + 1) (by simp) (fun i j l => by dsimp only; gcongr)
    (fun j => ((first.smul (by positivity)).add (second.smul (by positivity))).mono (by grw [min_le_right j, min_le_right (j - n), div_self (by positivity)]; push_cast; linarith))
    fun j l => (Nat.lt_succ_iff_lt_or_eq.1 l).imp (fun l => by
      rw [min_eq_left l.le, min_eq_left (Nat.succ_le_of_lt l), Nat.sub_eq_zero_of_le l.le, Nat.sub_eq_zero_of_le l]; push_cast; module) (by rintro rfl; simp)
  rw [unscaledFamily_add] at this
  simpa [pos.ne'] using! this

theorem on_join (crude : F.Deep t (fun _ => ∅) c) (mW : W ∈ F.base) (k : F.HasDeepNormOnLayer t (fun _ => {(n : ℝ)⁻¹ • M}) W a) : F.HasDeepNormOnLayer t (fun _ => {M + R}) W (Family.singleCutConstant d * a) := by
  have s0 := slight_pos d
  have empty : F.Small fun _ => ∅ := fun _ _ => False.elim
  have small := small_insert (M := (n : ℝ)⁻¹ • M) empty (smul_nonneg (by positivity) M0) ((first.smul (by positivity)).mono (by grw [n.cast_inv_le_one]; linarith))
  simp only [insert_empty_eq] at small
  obtain ⟨y, k, y0, thin⟩ := ((small.eventually k (F.posPart mW) (posPart_nonneg W) (one_smul ..).ge).and (Family.eventually_dom (F.posPart mW) s0)).exists
  exact ⟨y, y0, Family.mono (deep_join top mR a0 M0 R0 first second pos (empty.add (smul_nonneg y0.le (posPart_nonneg W)) thin) (Family.mono crude le_rfl fun _ => Set.empty_subset _)
    (Family.mono k le_rfl fun _ => by simp [Set.pair_comm])) le_rfl fun _ => by simp [Set.pair_comm]⟩

end FormsAsCovers.Summit.Far.Short
