import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.BoxSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.ModulesNearPencil

noncomputable section

namespace FormsAsCovers.Summit.Far.Tiles

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Space
open Filter (atTop)
open scoped ENNReal Pointwise

variable {K F G : Type} [OpField K] [OpField F] [Consts K F] {A : Set F} {𝔹 : Band K F} {k n T : ℕ} {δ u d : ℝ} {a : F} {f : G → F} {V : Values}

set_option maxHeartbeats 800000

def Band.span (𝔹 : Band K F) (A : Set F) : AddSubgroup F := .closure (A * 𝔹.ring)

def Band.actingElements (𝔹 : Band K F) (A : Set F) : Subring F where
  carrier := {x | ∀ a ∈ 𝔹.span A, x * a ∈ 𝔹.span A}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' p q a m := add_mul _ _ a ▸ add_mem (p a m) (q a m)
  mul_mem' p q a m := mul_assoc _ _ a ▸ p _ (q a m)

theorem Band.mem_actingElements {x : F} (h : ∀ a ∈ A, x * a ∈ A * 𝔹.ring) : x ∈ 𝔹.actingElements A := (AddSubgroup.closure_le ((𝔹.span A).comap (.mulLeft x))).2 <| by
  rintro _ ⟨a, p, b, q, rfl⟩; obtain ⟨c, i, d, j, e⟩ := h a p
  exact AddSubgroup.subset_closure ⟨c, i, d * b, 𝔹.ring.mul_mem j q, by simp [← mul_assoc, ← e]⟩

theorem lift_mem {S : Subring F} (h : ∀ g, f g ∈ S) (e) : FreeRing.lift f e ∈ S := by induction e using FreeRing.induction_on <;> simp [add_mem, mul_mem, *]

theorem Space.mem_word {𝔸 : Space F} {Z v} (h : 𝔸.mul 𝔹.ring Z ≤ Z) (m : a ∈ 𝔹.span A) (k : v ∈ Z) : 𝔸.φ a v ∈ 𝔸.mul A Z := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨a, p, b, q, rfl⟩ := m; simpa using mem_times (φ := 𝔸.φ) p (h (mem_times q k))
  | _ => simp_all [add_mem]

theorem Space.keeps_word {𝔸 : Space F} {Z} (h : 𝔸.mul 𝔹.ring Z ≤ Z) (m : a ∈ 𝔹.actingElements A) : 𝔸.mul A Z ≤ (𝔸.mul A Z).comap (𝔸.φ a) :=
  times_le.2 fun b p v k => by simpa using mem_word h (m b (AddSubgroup.subset_closure ⟨b, p, 1, 𝔹.ring.one_mem, mul_one b⟩)) k

namespace Free.HasModels

variable {E : Free 𝔹.toGrid} {𝓜} (h : E.HasModels 𝓜) {v : E.N}
include h

theorem of_iSup {ι : Sort*} {Z : ι → E.Sub} (S : AddSubgroup F) (k : ∀ i, ∀ v ∈ Z i, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ S) (v) (m : v ∈ ⨆ i, Z i) : ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ S :=
  Submodule.iSup_induction (motive := fun v => ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ S) Z m k ((h.add 0 0).mono (by simp +contextual)) fun v w p q => by
    filter_upwards [h.add v w, p, q] with σ e p q using e ▸ add_mem p q

theorem mem_span (m : v ∈ E.mul A E.hi) : ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ 𝔹.span A := by
  have key {L Z} (S S' : AddSubgroup F) (l : ∀ a ∈ L, ∀ b ∈ S, a * b ∈ S') (k : ∀ v ∈ Z, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ S) : ∀ v ∈ E.mul L Z, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ S' :=
    h.of_iSup _ fun a => h.of_iSup _ fun p => by rintro _ ⟨v, m, rfl⟩; filter_upwards [h.smul a v, k v m] with σ e q using e ▸ l a p _ q
  exact key 𝔹.ring.toAddSubgroup _ (fun _ p _ q => AddSubgroup.subset_closure (Set.mul_mem_mul p q)) (key 𝔹.ring.toAddSubgroup _ (fun _ p _ => 𝔹.ring.mul_mem p)
    (h.of_iSup _ fun _ => h.of_iSup _ fun _ _ m => (h.mem m).mono fun _ => 𝔹.sec_le)) v m

theorem exists_generator [Serves K F] [Algebra ℚ F] (pos : 0 < n) {J : Submodule Kᵐᵒᵖ F} {Z : E.Sub} (k : ∀ v ∈ E.row T n ⊓ Z, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ J) :
    ∃ c ∈ J, 𝔹.CokernelLengthLECost T (n + 1) c (E.G.real (E.row T n) Z / (n * E.u) + 3) := by
  rw [Gauge.real, ← E.G.self_inf]
  refine E.exists_generator pos (fun t τ z => ?_) T
  rw [← Submodule.span_eq (_ ⊓ E.row t n), E.G.span_eq_zero]
  intro v m
  rw [← E.G.map_bot, Submodule.map_span, Set.image_singleton]
  exact h.null m.2 (((k v m.1).and (h.mem m.2)).mono fun _ => z _)

end Free.HasModels

variable (𝔹 A f k T n u d) in
structure Target (W : Ops G V) where
  {Z : Type}
  ev : F → Z → W.M
  add {a b : F} : a ∈ 𝔹.span A → b ∈ 𝔹.span A → ev (a + b) = ev a + ev b
  act (e : FreeRing G) (z : Z) {a : F} : a ∈ 𝔹.span A → W.act e (ev a z) = ev (FreeRing.lift f e * a) z
  kill {a : F} : a ∈ 𝔹.span A → ev (𝔹.y ^ k * a) = 0
  const (c : K) (z : Z) : ∃ z', ∀ a, ev (a * emb K F c) z = ev a z'
  hall {c : F} {κ : ℝ} {Φ : Submodule V.R W.M} : c ∈ 𝔹.ring → 0 ≤ κ → 𝔹.CokernelLengthLECost T n c κ → (∀ z, ev c z ∈ Φ) → W.space.len ≤ W.space.dim Φ + (κ + d) * u

abbrev Space.values (𝔸 : Space F) [Algebra ℚ 𝔸.R] [RamanujanBound.BigLength 𝔸.R] : Values := ⟨𝔸.R⟩

instance (𝔸 : Space F) [Algebra ℚ 𝔸.R] [RamanujanBound.BigLength 𝔸.R] (W : Mod ℤ 𝔸.values) : Module 𝔸.R W.M := W.module

namespace Target

variable {W : Ops G V}

def scaled (X : Target A 𝔹 k n T u d f W) {r : ℝ} (p : 0 ≤ r) : Target A 𝔹 k n T (r * u) d f (scaled W r) := ⟨X.ev, X.add, X.act, X.kill, X.const, fun {_ _ Φ} a b c e => by
  rw [(like_scaled W p).len, show (Tiles.scaled W r).space.dim Φ = r * W.space.dim Φ from ENNReal.toReal_ofReal_mul _ _ p]
  linarith [mul_le_mul_of_nonneg_left (X.hall (Φ := Φ) a b c e) p]⟩

variable [Serves K F] [Algebra ℚ F] {E : Free 𝔹.toGrid} [Algebra ℚ E.R] [RamanujanBound.BigLength E.R] (X : Target A 𝔹 k (n + 1) T (n * E.u) d f W) (eq : length E.values = E.G) {𝓜}
  (h : E.HasModels 𝓜) (pos : 0 < n) {P Q : Pair E.N E.values}

def val (P : Pair E.N E.values) (σ : E.N → F) (x : P.space.M) : X.Z → W.M := X.ev (σ (P.cls_surjective x).choose)

include h

omit [Serves K F] [Algebra ℚ F] in
theorem val_cls (hi : P.hi ≤ E.mul A E.hi) (lo : P.lo = (E.mul A E.hi).map (E.φ (𝔹.y ^ k))) (v) : ∀ᶠ σ in 𝓜, X.val P σ (P.cls v) = X.ev (σ v) := by
  have := (P.cls_surjective (P.cls v)).choose_spec
  rw [← sub_eq_zero, ← map_sub, Pair.cls_eq_zero] at this
  obtain ⟨w, m, e⟩ := lo.le this
  filter_upwards [h.add (E.φ (𝔹.y ^ k) w) v, h.smul (𝔹.y ^ k) w, h.mem_span m, h.mem_span (hi v.2)] with σ a b p q
  rw [val, ← eq_sub_iff_add_eq.1 e, a, b, X.add (pow_mem (Band.mem_actingElements fun a m => ⟨a, m, _, 𝔹.y_mem, (𝔹.y_central a).symm⟩) k _ p) q, X.kill p, zero_add]

include eq pos

theorem le_dim (one : 1 ∈ A) (row : E.row T n ≤ P.hi) (hi : P.hi ≤ E.mul A E.hi) (lo : P.lo = (E.mul A E.hi).map (E.φ (𝔹.y ^ k))) {Φ : Submodule E.values.R P.space.M} {Ψ : Submodule V.R W.M}
    (m : ∀ x ∈ Φ, ∀ᶠ σ in 𝓜, ∀ z, X.val P σ x z ∈ Ψ) : W.space.len - W.space.dim Ψ ≤ P.space.len - P.space.dim Φ + (3 + d) * (n * E.u) := by
  have u0 := E.pos
  have sub {a} (m : a ∈ 𝔹.ring) : a ∈ 𝔹.span A := AddSubgroup.subset_closure ⟨1, one, a, m, one_mul a⟩
  let J : Submodule Kᵐᵒᵖ F := ⟨⟨⟨{c | c ∈ 𝔹.ring ∧ ∀ z, X.ev c z ∈ Ψ}, fun p q => ⟨add_mem p.1 q.1, fun z => X.add (sub p.1) (sub q.1) ▸ add_mem (p.2 z) (q.2 z)⟩⟩,
    zero_mem _, by simp [show X.ev 0 = 0 by simpa using X.kill (zero_mem _)]⟩, fun c a p => ⟨mul_mem p.1 (𝔹.sec_le (Set.mem_of_eq_of_mem (one_mul _).symm ((𝔹.sec 0 0).smul_mem c (𝔹.one ..)))),
      fun z => (X.const c.unop z).elim fun z e => Set.mem_of_eq_of_mem (e a) (p.2 z)⟩⟩
  obtain ⟨c, mem, cost⟩ := h.exists_generator (T := T) (J := J) (Z := P.preimage Φ) pos <| by
    rintro _ ⟨r, v, k, rfl⟩; filter_upwards [m _ k, X.val_cls h hi lo v, h.mem r] with σ p e q using ⟨𝔹.sec_le q, e ▸ p⟩
  have a := X.hall mem.1 (by unfold Gauge.real; positivity) cost mem.2
  have b : E.G.real (E.row T n) (P.preimage Φ) ≤ P.space.len - P.space.dim Φ := by
    rw [← codim_eq', ← eq]; exact ENNReal.toReal_mono (length_ne _ _) ((P.length_image row Φ).ge.trans (Gauge.mono_left _ le_top))
  rw [add_assoc, add_mul, div_mul_cancel₀ _ (by positivity)] at a; linarith

include X in
theorem type_le (one : 1 ∈ A) (row : E.row T n ≤ P.hi) (le : P.hi ≤ Q.hi) (hi : Q.hi ≤ E.mul A E.hi) (lo : P.lo = (E.mul A E.hi).map (E.φ (𝔹.y ^ k))) (lo' : Q.lo = P.lo)
    {L : Set (FreeRing G)} (t : ∀ e : L, Pair.Takes P Q (E.φ (FreeRing.lift f e))) (p) : (pencil fun e => Pair.map (t e)).type p ≤
      (pencil fun e : L => W.act e).type p + (P.space.len + Q.space.len - 2 * W.space.len + 2 * (3 + d) * (n * E.u)) := by
  have a := X.val_cls h (le.trans hi) lo; have b := X.val_cls h hi (lo'.trans lo)
  have add {P : Pair E.N E.values} (hi : P.hi ≤ E.mul A E.hi) (lo : P.lo = (E.mul A E.hi).map (E.φ (𝔹.y ^ k))) (x y) : ∀ᶠ σ in 𝓜, X.val P σ (x + y) = X.val P σ x + X.val P σ y := by
    obtain ⟨v, rfl⟩ := P.cls_surjective x; obtain ⟨w, rfl⟩ := P.cls_surjective y
    filter_upwards [X.val_cls h hi lo v, X.val_cls h hi lo w, X.val_cls h hi lo (v + w), h.add v w, h.mem_span (hi v.2), h.mem_span (hi w.2)] with σ a b c e p q
    rw [← map_add, a, b, c, Submodule.coe_add, e, X.add p q]
  have key {x} (m : x ∈ (pencil fun e => Pair.map (t e)).solved p) : ∀ᶠ σ in 𝓜, ∀ z, (X.val P σ x.1 z, X.val Q σ x.2 z) ∈ (pencil fun e : L => W.act e).solved p := by
    refine (Filter.eventually_comap.1 <| eventually_solved (X := pencil fun e => Pair.map (t e)) (Y := pencil fun e : L => W.act e) (l := 𝓜.comap (Prod.fst (β := X.Z)))
      (m := fun i x => (X.val P i.1 x.1 i.2, X.val Q i.1 x.2 i.2)) (fun x y => ?_) (fun e x => ?_) m).mono fun σ h z => h (σ, z) rfl
    · exact (((add (le.trans hi) lo x.1 y.1).and (add hi (lo'.trans lo) x.2 y.2)).comap _).mono fun i h => Prod.ext (congrFun h.1 _) (congrFun h.2 _)
    obtain _ | e := e
    · exact ((add hi (lo'.trans lo) 0 0).comap _).mono fun i h => Prod.ext rfl (by simpa using congrFun h i.2)
    obtain ⟨x, y⟩ := x; obtain ⟨v, rfl⟩ := P.cls_surjective x
    refine (((add (le.trans hi) lo 0 0).and <| (a v).and <| (b ⟨_, (t e).1 v v.2⟩).and <| (h.smul (FreeRing.lift f e) v).and (h.mem_span (hi (le v.2)))).comap _).mono
      fun i ⟨z, a, b, c, m⟩ => Prod.ext (by simpa using congrFun z i.2) ((congrFun b _).trans ?_)
    change X.ev (i.1 (E.φ _ v)) i.2 = W.act e (X.val P i.1 (P.cls v) i.2); rw [a, c, X.act _ _ m]
  have first := X.le_dim eq h pos one row (le.trans hi) lo (Φ := ((pencil fun e => Pair.map (t e)).solved p).map (.fst ..)) (Ψ := ((pencil fun e : L => W.act e).solved p).map (.fst ..))
    (by rintro _ ⟨x, m, rfl⟩; exact (key m).mono fun σ h z => ⟨_, h z, rfl⟩)
  have second := X.le_dim eq h pos one (row.trans le) hi (lo'.trans lo) (Φ := ((pencil fun e => Pair.map (t e)).solved p).comap (.inr ..))
    (Ψ := ((pencil fun e : L => W.act e).solved p).comap (.inr ..)) fun x m => by
      filter_upwards [key m, add (le.trans hi) lo 0 0] with σ h e z; simpa [show X.val P σ 0 = 0 by simpa using e] using h z
  rw [Ops.type, Ops.type, dim_both, dim_both]; linarith

end Target

section

variable {N : Type} [AddCommGroup N] [Module V.R N] (P : Pair N V) {v w : N}

open Classical in
def clsOf (v : N) : P.space.M := if h : v ∈ P.hi then P.cls ⟨v, h⟩ else 0

variable {P}

theorem clsOf_eq (h : v ∈ P.hi) : clsOf P v = P.cls ⟨v, h⟩ := by simp [clsOf, h]

theorem clsOf_add (p : v ∈ P.hi) (q : w ∈ P.hi) : clsOf P (v + w) = clsOf P v + clsOf P w := by rw [clsOf_eq p, clsOf_eq q, clsOf_eq (add_mem p q), ← map_add]; rfl

theorem act_clsOf {φ : F →+* Module.End V.R N} (h : ∀ g, φ (f g) ∈ P.ring) (e) (m : v ∈ P.hi) : (P.ops (φ <| f ·)).act e (clsOf P v) = clsOf P (φ (FreeRing.lift f e) v) := by
  have mem : ∀ e, φ (FreeRing.lift f e) ∈ P.ring := lift_mem (S := P.ring.comap φ) h
  have : (P.ops (φ <| f ·)).act e = P.act (φ (FreeRing.lift f e)) := by
    induction e using FreeRing.induction_on with
    | neg_one => simpa [neg_eq_iff_add_eq_zero] using (Pair.act_add P.ring.one_mem (neg_mem P.ring.one_mem)).symm
    | _ => simp [Pair.act_add (mem _) (mem _), Pair.act_mul (mem _) (mem _), *]
  rw [this, clsOf_eq m, Pair.act_cls (mem e), ← clsOf_eq]

end

namespace Box

variable {B : Box 𝔹} [Algebra ℚ B.R] [RamanujanBound.BigLength B.R] (eq : length B.values = B.G) (t : 𝔹.IsTame A)

def Lat.pair {Z Z'} (p : B.Lat Z) (q : B.Lat Z') : Pair B.N B.values :=
  ⟨B.G.closure (B.mul A Z), B.G.closure (B.mul A Z'), show length B.values _ _ ≠ ∞ by rw [eq, B.G.closure_left, B.G.closure_right]; exact p.word_ne q t⟩

theorem Lat.len_pair {Z Z'} (p : B.Lat Z) (q : B.Lat Z') : (p.pair eq t q).space.len = B.G.real (B.mul A Z) (B.mul A Z') := by simp [Pair.len_eq, eq, pair, Gauge.real]

theorem Lat.mem_ring {Z Z'} (p : B.Lat Z) (q : B.Lat Z') (m : a ∈ 𝔹.actingElements A) : B.φ a ∈ (p.pair eq t q).ring :=
  have key {Z} (p : B.Lat Z) := (B.G.closure_mono (keeps_word p.stable m)).trans (B.G.closure_comap ..).le; ⟨key p, key q⟩

theorem Lat.codim_le {Z Z' Y} (p : B.Lat Z) (q : B.Lat Z') (le : Z' ≤ Z) (l : Y ≤ Z) {Φ : Submodule B.values.R (p.pair eq t q).space.M} (m : ∀ v ∈ Y, clsOf _ v ∈ Φ) :
    length B.values ⊤ Φ ≤ B.G (B.mul A Z) (Z ⊔ B.mul A Z') + B.G Z (Y ⊔ Z') := by
  have lo := (B.G.le_closure _).trans ((p.pair eq t q).le_preimage (B.G.closure_mono (mul_mono le)) Φ)
  rw [show ⊤ = (p.pair eq t q).image (p.pair eq t q).hi from (eq_top_iff.2 fun x _ => (Pair.cls_surjective _ x).imp fun v e => ⟨v.2, e⟩).symm, Pair.length_image _ le_rfl]
  refine (show length B.values (p.pair eq t q).hi ((p.pair eq t q).preimage Φ) = B.G _ _ from congrArg (fun G : Gauge B.R => G (p.pair eq t q).hi ((p.pair eq t q).preimage Φ)) eq).trans_le
    ((B.G.closure_left ..).trans_le ((B.G.triangle ..).trans (add_le_add le_rfl ((gauge_sup_le lo).trans (B.G.anti_right (sup_le ?_ ((le_times t.1).trans lo)))))))
  exact fun v k => ⟨⟨v, B.G.le_closure _ (le_times t.1 (l k))⟩, (congrArg (· ∈ Φ) (clsOf_eq _)).mp (m v k), rfl⟩

namespace Tiled

variable {ι : Type} [Fintype ι] {Z Z' : ι → B.Sub} (h : B.Tiled A δ k T n u Z Z')

abbrev pair (i : ι) := (h.lat i).1.pair eq t (h.lat i).2.1

variable (f) in
abbrev ops : Ops G B.values := .pi fun i => (h.pair eq t i).ops (B.φ <| f ·)

def target (acts : ∀ g, f g ∈ 𝔹.actingElements A) (δ0 : 0 ≤ δ) : Target A 𝔹 k n T u (1 + δ * k) f (h.ops f eq t) :=
  have mem {a i} (m : a ∈ 𝔹.span A) (z : Z i) : B.φ a z ∈ (h.pair eq t i).hi := B.G.le_closure _ (Space.mem_word (h.lat i).1.stable m z.2)
  { Z := ∀ i, Z i
    ev a z i := clsOf _ (B.φ a (z i))
    add p q := funext₂ fun z i => by rw [map_add]; exact clsOf_add (mem p _) (mem q _)
    act e z a m := funext fun i => (Ops.IsHom.act (X := h.ops f eq t) (Y := (h.pair eq t i).ops (B.φ <| f ·)) (f := .proj i) (fun _ _ _ => rfl) ..).trans <|
      (act_clsOf (fun g => Lat.mem_ring eq t _ _ (acts g)) e (mem m (z i))).trans (congrArg _ (LinearMap.congr_fun (map_mul B.φ _ a) _).symm)
    kill {a} m := funext₂ fun z i => by
      have := Space.mem_word (h.lat i).2.1.stable m (h.depth i ⟨_, (z i).2, rfl⟩)
      rw [((𝔹.y_central a).pow_left k).eq, map_mul]
      exact (clsOf_eq (P := h.pair eq t i) (B.G.le_closure _ (mul_mono (h.lat i).2.2 this))).trans ((Pair.cls_eq_zero _).2 (B.G.le_closure _ this))
    const c z := ⟨fun i => ⟨_, (h.lat i).1.stable (mem_times (𝔹.sec_le (show 1 * emb K F c ∈ _ from (𝔹.sec 0 0).smul_mem (.op c) (𝔹.one ..))) (z i).2)⟩, by simp⟩
    hall {c κ Φ} m κ0 cost all := by
      classical
      have u0 := h.pos
      rw [← sub_le_iff_le_add', ← codim_eq']
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((length _).anti_right (Y' := .pi .univ fun i => Φ.comap (.single B.values.R (fun i => (h.pair eq t i).space.M) i))
        (Submodule.iSup_map_single.ge.trans (iSup_le fun _ => Submodule.map_comap_le ..))).trans ?_)
      refine (((length _).mono_left (Submodule.pi_top .univ).ge).trans ((length _).pi ..).le).trans ((Finset.sum_le_sum fun i _ =>
        (h.lat i).1.codim_le eq t (h.lat i).2.1 (h.lat i).2.2 ((h.lat i).1.map_le m) ?_).trans ?_)
      · rintro _ ⟨v, k, rfl⟩
        have := all (Pi.single i ⟨v, k⟩)
        rwa [funext (Pi.apply_single (fun j (z : Z j) => clsOf (h.pair eq t j) (B.φ c z)) (fun j => (congrArg _ (map_zero _)).trans ((clsOf_eq (zero_mem _)).trans (map_zero _))) i ⟨v, k⟩)] at this
      refine (Finset.sum_add_distrib.trans_le (add_le_add h.fills (h.cones c m κ κ0 cost))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf }

end Tiled

variable [Serves K F] [Algebra ℚ F]

theorem eventually_tied {𝓜} (models : B.HasModels 𝓜) (m0 : 0 < B.m) (acts : ∀ g, f g ∈ 𝔹.actingElements A) {L : Set (FreeRing G)} (one : 1 ∈ L)
    (bounded : ∀ T, B.G (B.mul (FreeRing.lift f '' L) (B.row T 1)) ⊥ ≠ ∞) (pos : 0 < δ) : ∀ᶠ k in atTop, ∀ T ≥ 𝔹.reach * k, ∀ᶠ e in atTop,
      ∀ {C : Box 𝔹} [Algebra ℚ C.R] [RamanujanBound.BigLength C.R] (eq' : length C.values = C.G), (∀ r, C.Grows A k r → B.Grows A k r) →
        ∀ {u} {ι : Type} [Fintype ι] {Z Z' : ι → _} (h : C.Tiled A δ k T (e * B.m + 1) u Z Z'),
          AreTied L (5 * δ * k * (e * B.m * B.u)) ((B.lat_hi.pair eq t (B.lat_lo k e)).ops (B.φ <| f ·)) (e * B.m * B.u / u) (h.ops f eq' t) := by
  obtain ⟨n₀, fills⟩ := t.exists_fills pos
  have u0 := B.pos
  filter_upwards [Filter.eventually_ge_atTop n₀, (tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop 17] with k deep big T wide
  have sub (n) : B.mul (FreeRing.lift f '' L) (B.row T n) ≤ B.mul A B.hi :=
    times_le.2 <| Set.forall_mem_image.2 fun e _ v m => keeps_word B.hi_stable (lift_mem acts e) (le_times t.1 (B.row_le T n m))
  obtain ⟨r, ⟨r0, grows⟩, least⟩ := Real.lt_sInf_add_pos (s := {r | 0 ≤ r ∧ B.Grows A k r}) ⟨_, by unfold Gauge.real; positivity, B.grows t k (e := 1) (by omega)⟩ one_half_pos
  filter_upwards [(Filter.tendsto_id.atTop_mul_const' m0).eventually ((grows _ (sub 1) (bounded T) (r + 1 / 2) (by simp)).and (Filter.eventually_gt_atTop n₀))]
    with e ⟨short, long⟩ C _ _ eq' like u ι _ Z Z' h
  dsimp only [id] at short long
  have n0 : 0 < e * B.m := by omega
  have own := B.grows t k n0; have spans := B.spans k e; have full := fills deep long.le B.lat_hi (B.lo_le ..); have u1 := h.pos
  rw [← Nat.cast_mul] at own full ⊢
  generalize e * B.m = n at *
  set Y := (B.mul A B.hi).map (B.φ (𝔹.y ^ k))
  have shifts (j) : B.G (B.row T (j + 1)) ((Finset.range (j + 1)).sup fun j => (B.row T 1).map (B.φ (𝔹.ξ ^ j))) = 0 := by
    induction j with
    | zero => simp [Module.End.one_eq_id]
    | succ j h =>
      rw [Finset.range_add_one, Finset.sup_insert]
      exact B.G.zero_trans (by simpa using (B.toFree.monic.pow (j + 1)).lead T 0) (null_sup (B.G.eq_zero le_sup_left) (null_mono h le_sup_right))
  replace short : B.G (B.mul (FreeRing.lift f '' L) (B.row T n)) Y ≤ _ := (le_of_null <| by
    have := mul_null (shifts (n - 1)) (FreeRing.lift f '' L)
    simpa only [Nat.sub_add_cancel n0, Finset.sup_eq_iSup, (gc _).l_iSup, mul_map fun a => ((𝔹.central a).2.pow_left _).map B.φ] using this).trans short
  have le : B.row T n ≤ B.mul (FreeRing.lift f '' L) (B.row T n) := le_times ⟨1, one, map_one _⟩
  have fin : length B.values (B.mul (FreeRing.lift f '' L) (B.row T n)) Y ≠ ∞ := by rw [eq]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top short
  let P : Pair B.N B.values := ⟨B.row T n, Y, ne_top_of_le_ne_top fin ((length B.values).mono_left le)⟩
  let Q : Pair B.N B.values := ⟨_, Y, fin⟩
  let R := B.lat_hi.pair eq t (B.lat_lo k e)
  have takes (x : L) : Pair.Takes P Q (B.φ (FreeRing.lift f x)) := ⟨fun _ => mem_times (Set.mem_image_of_mem _ x.2), Submodule.map_le_iff_le_comap.1 <|
    (map_comm (B.central ..)).ge.trans (Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (keeps_word B.hi_stable (lift_mem acts _))))⟩
  have QR : Q ≤ R := ⟨(sub n).trans (B.G.le_closure _), (le_sup_right.trans (B.word_lo k e).ge).trans (B.G.le_closure _)⟩
  have c0 : 0 ≤ n * B.u / u := by positivity
  have X := (h.target eq' t acts pos.le).scaled c0
  have alike := like_scaled (h.ops f eq' t) c0
  rw [div_mul_cancel₀ _ u1.ne'] at X
  generalize scaled (h.ops f eq' t) _ = W at X alike
  have bound {s} (p : 0 ≤ s) (g : B.Grows A k s) : Q.space.len ≤ (s + 1) * (n * B.u) := by
    rw [Pair.len_eq, eq]; refine (ENNReal.toReal_le_of_le_ofReal (by positivity) short).trans ?_
    rw [mul_assoc]; gcongr ?_ * _; linarith [csInf_le (s := {r | 0 ≤ r ∧ B.Grows A k r}) ⟨0, fun _ => And.left⟩ ⟨p, g⟩]
  have q₁ : Q.space.len ≤ R.space.len + n * B.u := (bound (by unfold Gauge.real; positivity) own).trans_eq (by rw [Lat.len_pair]; field_simp)
  have q₂ : Q.space.len ≤ W.space.len + 2 * (n * B.u) := (bound (by positivity) (like _ h.grows)).trans_eq <| by
    rw [alike.len, Ops.len_pi, ENNReal.toReal_sum fun i _ => (h.lat i).1.word_ne (h.lat i).2.1 t]; simp only [Lat.len_pair, Gauge.real]; field_simp; ring
  have q₃ : P.space.len ≤ Q.space.len := by rw [Pair.len_eq, Pair.len_eq]; exact ENNReal.toReal_mono fin (Gauge.mono_left _ le)
  have q₄ := X.le_dim (P := Q) (Φ := ⊥) (Ψ := ⊥) eq models n0 t.1 le (sub n) rfl fun x m => by
    filter_upwards [X.val_cls (P := Q) models (sub n) rfl 0, models.add 0 0] with σ a b z
    rw [show x = Q.cls 0 from m, a, show σ (0 : Q.hi) = 0 by simpa using b]; exact congrFun (mul_zero (𝔹.y ^ k) ▸ X.kill (zero_mem _)) z
  let g : (both P.space Q.space).M →ₗ[B.values.R] R.space.M := Pair.incl QR ∘ₗ .snd ..
  have on (x : L) (v y) : g ((pencil fun x => Pair.map (takes x)).op x (P.cls v, y)) = clsOf R (B.φ (FreeRing.lift f x) v) := (clsOf_eq _).symm
  have q₅ : R.space.len - R.space.dim (g ∘ₗ (pencil fun x => Pair.map (takes x)).op (some ⟨1, one⟩)).range ≤ δ * k * (n * B.u) := by
    rw [← codim_eq']
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((B.lat_hi.codim_le eq t (B.lat_lo k e) (B.lo_le ..) (B.row_le T n) fun v m => ?_).trans ?_)
    · exact ⟨(P.cls ⟨v, m⟩, 0), (on _ _ 0).trans (by simp [R])⟩
    rwa [null_mono spans (sup_le_sup_right (B.mono wide le_rfl) _), add_zero]
  have q₆ : (both P.space Q.space).dim (1 - (pencil fun x => Pair.map (takes x)).op none).range ≤ Q.space.len :=
    ((both ..).dim_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x.2, trivial, by ext <;> simp⟩)).trans ((dim_map_le (Q := both P.space Q.space) (.inr ..) ⊤).trans (Q.space.dim_le _))
  have room : 0 ≤ δ * k * (n * B.u) ∧ 0 ≤ n * B.u := by constructor <;> positivity
  obtain ⟨U, X', Y', Γ, a, b, tie⟩ := areTied one (W := (cond · (both P.space Q.space) R.space)) (W' := (cond · (both W.space W.space) W.space)) (ω := (R.ops (B.φ <| f ·)).op) (ω' := W.op)
    (o := (pencil fun x => Pair.map (takes x)).op) (o' := (pencil fun e : L => W.act e).op) (η := (12 + 2 * δ * k) * (n * B.u)) (γ := 5 * δ * k * (n * B.u)) (by positivity)
    (fun p => (X.type_le (P := P) (Q := Q) eq models n0 t.1 le_rfl le (sub n) rfl rfl takes p).trans (add_le_add le_rfl (by linarith))) g (.snd _ W.M W.M) (.inr _ W.M W.M)
    (fun x => LinearMap.ext fun ⟨v, y⟩ => by
      obtain ⟨v, rfl⟩ := P.cls_surjective v
      exact (congrArg _ ((on ⟨1, one⟩ v y).trans (by rw [map_one, map_one]; rfl))).trans ((act_clsOf (fun g => Lat.mem_ring eq t _ _ (acts g)) x.1 (QR.1 (le v.2))).trans (on x v y).symm))
    (fun x => LinearMap.ext fun v => congrArg (W.act x) (LinearMap.congr_fun (map_one W.act) v.1)) (LinearMap.ext fun _ => map_zero (Pair.incl QR)) rfl rfl <| by
      have := mul_le_mul_of_nonneg_right big room.2
      replace q₄ : W.space.len - W.space.dim ⊥ ≤ Q.space.len - 0 + _ := q₄.trans_eq (congrArg (_ - · + _) Q.space.dim_bot)
      rw [W.space.dim_bot] at q₄
      exact sup_le (sup_le (q₆.trans (by linarith!)) (show R.space.len ≤ _ by linarith!)) (show W.space.len ≤ _ by linarith!)
  exact ⟨U, X', Y', Γ, a, ⟨b.type.trans ((one_smul ..).trans alike.type), fun y z => b.zero y (alike.zero y z)⟩, tie⟩

end Box

end FormsAsCovers.Summit.Far.Tiles
