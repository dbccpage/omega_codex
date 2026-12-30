import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Gauges
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.LatticeLayers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.FlagLayers

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Words
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Finset Filter
open Wild (excess IsCount)
open scoped NNReal ENNReal

variable {K Φ G Arr B N α I : Type} [Fintype α] [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} {A : Subring Φ} {L : Layout G Arr B} {r η : ℝ≥0}

theorem Pair.excess_le {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] (P : Pair N V) {ω : G → Module.End V.R N} (ring : ∀ g, ω g ∈ P.ring) {u} {w : α → FreeRing G}
    (h : length V (P.hi.map (FreeRing.lift ω u)) (P.lo ⊔ ⨆ i, P.hi.map (FreeRing.lift ω (w i))) ≤ r) : excess (P.ops ω).type u w ≤ r := by
  have act p : FreeRing.lift ω p ∈ P.ring ∧ ∀ v v' : P.hi, FreeRing.lift ω p v = v' → (P.ops ω).act p (P.cls v) = P.cls v' := by
    induction p with
    | of g => simpa using ⟨ring g, fun _ _ _ _ e => by simp [act_cls (ring g), e]⟩
    | neg_one => exact ⟨by simp, fun v v' e => by simp [show v' = -v from Subtype.ext (by simpa using e.symm)]⟩
    | add p q a b => exact ⟨by simpa using add_mem a.1 b.1, fun v _ e => by
        rw [map_add, LinearMap.add_apply, a.2 v ⟨_, a.1.1 _ v.2⟩ rfl, b.2 v ⟨_, b.1.1 _ v.2⟩ rfl, ← map_add]; exact congrArg _ (Subtype.ext (by simpa using e))⟩
    | mul p q a b => exact ⟨by simpa using mul_mem a.1 b.1, fun v _ e => by rw [map_mul, Module.End.mul_apply, b.2 v ⟨_, b.1.1 _ v.2⟩ rfl]; exact a.2 _ _ (by simpa using e)⟩
  rw [Gauge.map_left, ← Gauge.self_inf] at h
  refine sub_le_iff_le_add.2 (le_trans ?_ (add_le_add le_rfl ((P.dim_image inf_le_left).ge.trans (P.space.dim_mono
    (?_ : P.image (P.hi ⊓ (P.lo ⊔ ⨆ i, P.hi.map (FreeRing.lift ω (w i))).comap (FreeRing.lift ω u)) ≤ _)))))
  · rw [Ops.type_one, len_eq]
    exact ENNReal.toReal_le_add (b := r) ((Gauge.triangle ..).trans (add_le_add h le_rfl)) (by simp) (ne_top_of_le_ne_top P.finite (Gauge.mono_left (length V) inf_le_left))
  rintro _ ⟨v, ⟨-, m⟩, rfl⟩
  obtain ⟨a, l, _, ⟨s, i, rfl⟩, e⟩ := Submodule.mem_sup.1 (sup_le_sup_left (b := P.preimage (⨆ i, ((P.ops ω).act (w i)).range)) (iSup_le fun i => Submodule.map_le_iff_le_comap.2
    fun v m => ⟨⟨_, (act (w i)).1.1 v m⟩, Submodule.mem_iSup_of_mem i ⟨_, (act _).2 ⟨v, m⟩ _ rfl⟩, rfl⟩) _ m)
  rw [Wild.solved_dvd, Submodule.mem_comap, (act u).2 v ⟨_, (act u).1.1 _ v.2⟩ rfl]
  exact Set.mem_of_eq_of_mem ((Submodule.Quotient.eq _).2 (Set.mem_of_eq_of_mem (sub_eq_of_eq_add e.symm) l : _ ∈ P.lo)) i

theorem Pair.exact {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] {P Q S : Pair N V} (i : P ≤ Q) (j : Q ≤ S) (a : P.hi = S.lo) (b : Q.hi = S.hi) :
    Function.Exact (incl i) (incl j) ∧ Function.Surjective (incl j) :=
  ⟨.of_comp_of_mem_range (funext <| P.cls_surjective.forall.2 fun v => by simp [← a]) <| Q.cls_surjective.forall.2 fun v e => ⟨P.cls ⟨v, by simpa [a] using e⟩, by simp⟩,
    S.cls_surjective.forall.2 fun v => ⟨Q.cls ⟨v, b.ge v.2⟩, by simp⟩⟩

namespace Lat

structure Cell (W : Lat Λ) where
  {hi lo : Submodule W.V.R W.N}
  top : W.Between hi
  bot : W.Between lo
  le : lo ≤ hi

abbrev whole (W : Lat Λ) : W.Cell := ⟨W.between_hi, W.between_lo, W.le⟩

variable {W : Lat Λ} {Z Z' : Submodule W.V.R W.N}

namespace Cell
variable (c : W.Cell) (t : Λ.IsTame A) {x : G → Φ}

theorem between : c.top.sub.Between c.lo := ⟨c.bot.lo, c.le.trans c.top.iSup_eq.ge, c.bot.stable⟩

abbrev lat : Lat Λ := c.between.quot

def len : ℝ := (length W.V).real c.hi c.lo

theorem ne_top : length W.V c.hi c.lo ≠ ∞ := ne_top_of_le_ne_top W.base.finite (Gauge.mono (length W.V) c.top.hi c.bot.lo)

abbrev pair : Pair W.N W.V := ⟨W.span A c.hi, W.span A c.lo, c.top.iSup_eq ▸ (c.lat.pair t).finite⟩

theorem pair_lat : c.lat.pair t = c.pair t := by unfold Lat.pair pair; congr 1; exact congrArg _ c.top.iSup_eq

abbrev ops (x : G → Φ) := (c.pair t).ops fun g => W.φ (x g)

theorem mem_ring {x} (h : Acts Λ A x) : W.φ x ∈ (c.pair t).ring := c.pair_lat t ▸ c.lat.mem_ring t h

theorem span_le (h : W.Tight A η) (l : W.span A c.lo ≤ Z) (k : Z' ≤ Z) : length W.V (W.span A c.hi) Z ≤ η + length W.V c.hi Z' :=
  (Gauge.triangle ..).trans (add_le_add ((h.coker c.top).trans_eq (by simp)) (by
    grw [← Gauge.anti_right _ k, ← Gauge.sup_self _ c.hi Z]; exact Gauge.mono_left _ (sup_le_sup_left ((word_mono le_rfl c.bot.lo).trans l) _)))

theorem len_le (h : W.Tight A η) : (c.pair t).space.len ≤ η + c.len := ENNReal.toReal_le_add (c.span_le h le_rfl le_word) (by simp) c.ne_top

abbrev cone (u : Φ) := length W.V c.hi (c.hi.map (W.φ u) ⊔ c.lo)

variable (acts : ∀ g, Acts Λ A (x g))
include acts

theorem lift_eq (p) : FreeRing.lift (fun g => W.φ (x g)) p = W.φ (FreeRing.lift x p) := RingHom.congr_fun (g := W.φ.comp _) (FreeRing.hom_ext (by simp)) p

theorem cone_le (h : W.Tight A η) (u) : excess (c.ops t x).type 1 (fun _ : Unit => u) ≤ η + (c.cone (FreeRing.lift x u)).toReal :=
  Pair.excess_le (r := η + ENNReal.toNNReal _) _ (c.mem_ring t <| acts ·) <| by
    rw [map_one, Module.End.one_eq_id, Submodule.map_id, iSup_const, lift_eq acts, ENNReal.coe_add,
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top c.ne_top (Gauge.anti_right _ le_sup_right)), sup_comm]
    exact c.span_le h le_sup_right (sup_le_sup (Submodule.map_mono le_word) le_word)

theorem excess_nonpos {u} {w : α → FreeRing G} (a : FreeRing.lift x u ∈ Subring.center Φ) (b : ∀ i, FreeRing.lift x (w i) ∈ Subring.center Φ)
    (h : length W.V (c.hi.map (W.φ (FreeRing.lift x u))) (c.lo ⊔ ⨆ i, c.hi.map (W.φ (FreeRing.lift x (w i)))) = 0) : excess (c.ops t x).type u w ≤ 0 :=
  Pair.excess_le (r := 0) _ (c.mem_ring t <| acts ·) <| by
    have comm {z} (m : z ∈ Subring.center Φ) y v : W.φ y (W.φ z v) = W.φ z (W.φ y v) := by simpa using congr(W.φ $(Subring.mem_center_iff.1 m y) v)
    simp only [lift_eq acts]
    rw [Gauge.map_left] at h ⊢
    refine ((length W.V).le_closure_iff.1 (word_le (Gauge.closed_closure ..) (((length W.V).le_closure_iff.2 h).trans (by gcongr <;> exact le_word))
      fun y m => closure_le_comap (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 fun v i => ?_)))).le
    rw [Submodule.mem_comap, Submodule.mem_comap, ← comm a]
    exact (sup_le (fun _ k => Submodule.mem_sup_left (mem_word m k)) (iSup_le fun j => Submodule.map_le_iff_le_comap.2 fun _ k => Submodule.mem_sup_right <|
      Submodule.mem_iSup_of_mem (p := fun j => (W.span A c.hi).map (W.φ (FreeRing.lift x (w j)))) j ⟨_, mem_word m k, (comm (b j) ..).symm⟩) : _ ≤ Submodule.comap (W.φ y) (W.span A c.lo ⊔ ⨆ j, (W.span A c.hi).map (W.φ (FreeRing.lift x (w j))))) i

variable (comm : ∀ m g, L.tag m g ≠ 0 → ∀ a, Commute (x g) (x (L.arr m a)))
include comm

omit acts in
theorem valid : L.Valid (c.ops t x) := fun _ _ n a => Pair.commute ((comm _ _ n a).map W.φ)

theorem count_le {q} (h : IsCount L q) (z : W.Between Z) (a : c.lo ≤ Z) (b : Z ≤ c.hi) : q (c.ops t x) ≤ q (ops ⟨z, c.bot, a⟩ t x) + q (ops ⟨c.top, z, b⟩ t x) := by
  have i : pair ⟨z, c.bot, a⟩ t ≤ c.pair t := ⟨word_mono le_rfl b, le_rfl⟩; have j : c.pair t ≤ pair ⟨c.top, z, b⟩ t := ⟨le_rfl, word_mono le_rfl a⟩
  have hom {c d : W.Cell} (l : c.pair t ≤ d.pair t) : (c.ops t x).IsHom (d.ops t x) .univ (Pair.incl l) := fun g _ => Pair.incl_act l (c.mem_ring t (acts g)) (d.mem_ring t (acts g))
  exact sub_le_iff_le_add.1 (h.exact (valid _ t comm) (valid _ t comm) (valid _ t comm) (hom i) (hom j) (Pair.exact i j rfl rfl).1 (Pair.exact i j rfl rfl).2).2

end Cell

namespace Layers
variable {u z : Φ} {w : α → Φ} {m M : ℕ} {ε δ : ℝ≥0} (𝓛 : Layers W u z w m M ε δ) (c : W.Cell)

theorem between (i) : W.Between (c.lo ⊔ c.hi ⊓ 𝓛.Z i) := ⟨c.bot.lo.trans le_sup_left, sup_le c.bot.hi (inf_le_left.trans c.top.hi), fun {_ x} m =>
  show _ ≤ Submodule.comap (W.φ x) (c.lo ⊔ c.hi ⊓ 𝓛.Z i) from
    sup_le (fun _ k => Submodule.mem_sup_left (c.bot.stable m _ k)) fun _ k => Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨c.top.stable m _ k.1, (𝓛.mem i).stable m _ k.2⟩)⟩

abbrev cell (i : ℕ) : W.Cell := ⟨𝓛.between c (i + 1), 𝓛.between c i, sup_le_sup_left (inf_le_inf_left _ (𝓛.Z.2 i.le_succ)) _⟩

theorem length_le {i} {f : Module.End W.V.R W.N} (a : c.hi.map f ≤ c.hi) (b : c.lo.map f ≤ c.lo) (l : Z ≤ c.hi) (k : Z ≤ Z') :
    length W.V ((𝓛.cell c i).hi.map f) ((𝓛.cell c i).lo ⊔ Z') ≤ length W.V ((c.hi ⊓ 𝓛.Z (i + 1)).map f) (𝓛.Z i ⊔ Z) := by
  rw [Submodule.map_sup, Gauge.sup_left, Gauge.eq_zero _ (b.trans (le_sup_of_le_left le_sup_left)), zero_add, ← Gauge.self_inf _ _ (𝓛.Z i ⊔ Z)]
  refine Gauge.anti_right _ ((inf_le_inf_right _ ((Submodule.map_mono inf_le_left).trans a)).trans (le_sup_of_le_right ?_))
  rw [← inf_sup_assoc_of_le _ l]; exact sup_le_sup le_sup_right k

theorem sum_len (n) : ∑ i ∈ range n, length W.V (𝓛.cell c i).hi (𝓛.cell c i).lo ≤ length W.V (c.lo ⊔ c.hi ⊓ 𝓛.Z n) c.lo := by
  induction n with
  | zero => simp
  | succ n i =>
    grw [sum_range_succ, i]; change _ ≤ length W.V (𝓛.cell c n).hi _
    conv_rhs => rw [← sup_of_le_right (𝓛.cell c n).le, Gauge.sup_left, sup_of_le_left (b := c.lo) le_sup_left]

end Layers

variable (Λ) in
def scalars : Submonoid Φ := (Subring.center Φ).toSubmonoid ⊓ ⟨⟨{x | ∃ c, x ∈ Λ.sec c}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, Λ.mul a b⟩⟩, 0, map_one (emb K Φ) ▸ Λ.const 0 1⟩

theorem Between.map_le (h : W.Between Z) {x} (m : x ∈ scalars Λ) : Z.map (W.φ x) ≤ Z := Submodule.map_le_iff_le_comap.2 (h.stable m.2.choose_spec)

theorem Layers.cone_le {u z p w m M ε δ} (𝓛 : Layers (κ := α) W u z w m M ε δ) (c : W.Cell) (h : p ∈ scalars Λ) (i) :
    (𝓛.cell c i).cone p ≤ length W.V (𝓛.Z (i + 1)) ((𝓛.Z (i + 1)).map (W.φ p) ⊔ 𝓛.Z i) := by
  have s := (Submodule.map_inf_le _).trans (inf_le_inf (c.top.map_le h) ((𝓛.mem (i + 1)).map_le h))
  refine le_trans ?_ (Tiles.cone_mono _ inf_le_right ((𝓛.mem _).map_le h) s ((𝓛.mem i).map_le h) (Cell.ne_top ⟨𝓛.mem _, 𝓛.mem i, 𝓛.Z.2 i.le_succ⟩))
  rw [Tiles.cone, Cell.cone, sup_comm _ (𝓛.Z i), sup_comm _ (𝓛.cell c i).lo]
  simpa only [Submodule.map_id] using 𝓛.length_le c (i := i) (f := .id) (by simp) (by simp) (s.trans inf_le_left) (Submodule.map_mono (le_sup_right (a := c.lo)))

variable (l : Filter I) (W : I → Lat Λ) (t : Λ.IsTame A) (x : G → Φ) (q₀ q : ∀ ⦃V⦄, Ops G V → ℝ)

def Bounds : Prop := ∀ δ > (0 : ℝ), ∀ᶠ η in nhds (0 : ℝ), ∀ᶠ a in l, ∀ κ ≥ 0,
  (∀ c : (W a).Cell, q₀ (c.ops t x) ≤ κ * c.len + η) → ∀ c : (W a).Cell, q (c.ops t x) ≤ κ * c.len + δ

variable {l W t x q₀ q}

theorem Bounds.refl : Bounds l W t x q q := fun _ p => (eventually_le_nhds p).mono fun _ k => .of_forall fun _ _ _ h c => by grw [h, k]

theorem Bounds.trans {q'} (h : Bounds l W t x q₀ q) (k : Bounds l W t x q q') : Bounds l W t x q₀ q' := fun δ p => let ⟨η, p, k⟩ := (k δ p).exists_gt
  (h η p).mono fun _ h => (h.and k).mono fun _ h κ p => h.2 κ p ∘ h.1 κ p

end FormsAsCovers.Summit.Far.Words.Lat

namespace FormsAsCovers.Summit.Far.Wild
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Finset Filter Words Words.Lat
open Lift.Worlds (Family rule)
open scoped NNReal

variable {K Φ G Arr B I : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Λ : Degrees K Φ} {A : Subring Φ} {L : Layout G Arr B} {𝓕 : Filter I} {W : I → Lat Λ}
  {x : G → Φ} {C : ℝ≥0} {R : Rule Arr B} {l : List ℕ} {m : ℕ} {y : FreeRing G}

theorem IsCount.zero : IsCount L 0 := ⟨⟨0, by simp⟩, by simp⟩

theorem IsCount.add {p q} (h : IsCount L p) (k : IsCount L q) : IsCount L (p + q) := ⟨let ⟨a, h⟩ := h.1; let ⟨b, k⟩ := k.1
  ⟨a + b, fun _ _ v => ⟨add_nonneg (h v).1 (k v).1, (add_le_add (h v).2 (k v).2).trans (add_mul ..).ge⟩⟩, fun _ _ _ _ _ _ x y z a b e o => by
    obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (h.2 x y z a b e o) (k.2 x y z a b e o)
    constructor <;> simp only [Pi.add_apply] <;> linarith⟩

variable (𝓕 W) in
abbrev IsFaint (x : Arr → Φ) (f₀ f : Family Arr C) : Prop := letI v := FreeRing.lift x
  Faint {p | v p = 0} f₀ (fun _ u z w => v u ∈ scalars Λ ∧ v z ∈ scalars Λ ∧ (∀ i, v (w i) ∈ scalars Λ) ∧ IsLayered 𝓕 W (v u) (v z) (v <| w ·)) f

variable (t : Λ.IsTame A) (acts : ∀ g, Acts Λ A (x g)) (comm : ∀ m g, L.tag m g ≠ 0 → ∀ a, Commute (x g) (x (L.arr m a))) (tight : ∀ η > 0, ∀ᶠ a in 𝓕, (W a).Tight A η) (late : m ∉ l)
include acts comm tight late

set_option maxHeartbeats 800000 in
theorem Faint.bounds {f₀ f : Family Arr C} (h : IsFaint 𝓕 W (x <| L.arr m ·) f₀ f) {q} (count : IsCount L q) (n) :
    Bounds 𝓕 W t x (q + partGauge L R l m n y f₀) (q + partGauge L R l m n y f) := by
  induction h with
  | refl => exact .refl
  | mean _ _ le a b =>
    refine fun δ p => ((a δ p).and (b δ p)).mono fun _ h => (h.1.and h.2).mono fun _ h κ p k c => ?_
    have := add_le_add (h.1 κ p k c) (h.2 κ p k c)
    simp only [Pi.add_apply] at this ⊢; linarith [partGauge_mean (R := R) (l := l) (m := m) (n := n) (y := y) le (c.valid t comm)]
  | @close f α _ u z w close h => ?_
  obtain ⟨hu, hz, hw, layered⟩ := h
  intro δ δ0
  have total := count.add (isCount_copyCorank (L := L) (R := R) (l := l) (m := m) (y := y) (rule (fun _ : Unit => f) fun _ => n))
  obtain ⟨D, bound⟩ := total.1
  obtain ⟨b, b0, slight⟩ := close.exists_le (L := L) (R := R) (n := n) (y := y) (fun a => by simpa [sub_eq_zero] using (Subring.mem_center_iff.1 hz.1 _).symm) late
  have small (a : ℝ) : ∃ ε > (0 : ℝ≥0), a * ε < δ / 4 := let ⟨ε, p, h⟩ := exists_pos_mul_lt (div_pos δ0 four_pos) a; ⟨⟨ε, p.le⟩, p, h⟩
  obtain ⟨ε, ε0, first⟩ := small (D + b)
  obtain ⟨j, layered⟩ := layered ε ε0
  obtain ⟨e, e0, slight⟩ := slight j
  obtain ⟨θ, θ0, second⟩ := small e
  obtain ⟨M, layered⟩ := layered θ θ0
  obtain ⟨η, η0, third⟩ := small (2 * D + M * (1 + b + e))
  filter_upwards [eventually_le_nhds (NNReal.coe_pos.2 η0)] with η' less
  filter_upwards [layered, tight η η0] with a ⟨𝓛⟩ tight κ κ0 given c
  have crude (c : (W a).Cell) {ε : ℝ≥0} (h : length _ c.hi c.lo ≤ ε) := (bound (c.valid t comm)).2.trans
    (mul_le_mul_of_nonneg_left ((c.len_le t tight).trans (add_le_add le_rfl (ENNReal.toReal_le_coe_of_le_coe h))) D.2)
  have layer i (lt : i ∈ range M) : (q + partGauge L R l m n y f) ((𝓛.cell c i).ops t x) ≤ κ * (𝓛.cell c i).len + (1 + b + e) * η +
      b * ((𝓛.cell c i).cone (FreeRing.lift (x <| L.arr m ·) u ^ 𝓛.k)).toReal + e * ((𝓛.cell c i).cone (FreeRing.lift (x <| L.arr m ·) z ^ 𝓛.k)).toReal := by
    have arr a := acts (L.arr m a)
    have le {p Z Z'} (h : p ∈ scalars Λ) := 𝓛.length_le c (i := i) (Z := Z) (Z' := Z') (c.top.map_le h) (c.bot.map_le h)
    have k := pow_mem (mul_mem (pow_mem hu 𝓛.k) (pow_mem hz 𝓛.k)) j; have d := mul_mem (pow_mem hu 𝓛.k) (pow_mem (pow_mem hz 𝓛.k) j)
    have := slight 𝓛.k ((𝓛.cell c i).valid t comm) (Set.forall_mem_insert.2 ⟨(𝓛.cell c i).excess_nonpos t arr (by simpa using! k.1) nofun (by
      simpa only [map_pow, map_mul (FreeRing.lift _)] using nonpos_iff_eq_zero.1 ((le k bot_le bot_le).trans 
        (by rw [sup_bot_eq, ← 𝓛.kills i (mem_range.1 lt)]; exact Gauge.mono_left _ (Submodule.map_mono inf_le_right)))),
      fun p (h : _ = _) => (𝓛.cell c i).excess_nonpos t arr (u := p) (by simp [h]) nofun (by simp [h])⟩) ((𝓛.cell c i).excess_nonpos t arr (by simpa using! d.1)
      (fun i => by simpa using! (pow_mem (hw i) 𝓛.k).1) (by
        simp only [map_pow (FreeRing.lift _), map_mul (FreeRing.lift _)]
        exact nonpos_iff_eq_zero.1 ((le d (iSup_le fun i => (Submodule.map_mono inf_le_left).trans (c.top.map_le (pow_mem (hw i) _)))
          (iSup_mono fun _ => Submodule.map_mono le_sup_right)).trans (𝓛.dvd i (mem_range.1 lt) _
          ⟨le_inf c.top.lo (𝓛.mem _).lo, inf_le_left.trans c.top.hi, fun m _ k => ⟨c.top.stable m _ k.1, (𝓛.mem _).stable m _ k.2⟩⟩ inf_le_right).le)))
    have cone p : excess (((𝓛.cell c i).ops t x).comap (L.arr m)).type 1 _ ≤ _ := (𝓛.cell c i).cone_le t arr tight (p ^ 𝓛.k)
    grw [cone, cone, map_pow, map_pow] at this
    have k := given (𝓛.cell c i)
    simp only [Pi.add_apply] at k ⊢; linarith only [k, this, less]
  generalize q + partGauge L R l m n y f = q at total crude layer ⊢
  have chain n : q (Cell.ops ⟨𝓛.between c n, c.bot, le_sup_left⟩ t x) ≤ D * (η + 0) + ∑ i ∈ range n, q ((𝓛.cell c i).ops t x) := by
    induction n with
    | zero => exact (crude _ (ε := 0) (Gauge.eq_zero _ (sup_le le_rfl (inf_le_right.trans (𝓛.zero.trans_le c.bot.lo)))).le).trans (add_zero _).ge
    | succ n i => grw [sum_range_succ, ← add_assoc, ← i]; exact Cell.count_le ⟨𝓛.between c (n + 1), c.bot, le_sup_left⟩ t acts comm total (𝓛.between c n) le_sup_left (𝓛.cell c n).le
  have top : c.lo ⊔ c.hi ⊓ 𝓛.Z M ≤ c.hi := sup_le c.le inf_le_left
  have sum {g : ℕ → ENNReal} {r} (ne : r ≠ ⊤) (h : ∑ i ∈ range M, g i ≤ r) :=
    (ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top ne h))).ge.trans (ENNReal.toReal_mono ne h)
  grw [c.count_le t acts comm total (𝓛.between c M) le_sup_left top, chain, sum_le_sum layer, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum _ _ b,
    ← mul_sum _ _ e, sum ENNReal.coe_ne_top ((sum_le_sum fun i _ => 𝓛.cone_le c (pow_mem hu _) i).trans 𝓛.deep),
    sum ENNReal.coe_ne_top ((sum_le_sum fun i _ => 𝓛.cone_le c (pow_mem hz _) i).trans 𝓛.long),
    show ∑ i ∈ range M, (𝓛.cell c i).len ≤ c.len from sum c.ne_top ((𝓛.sum_len c M).trans (Gauge.mono_left _ top)),
    crude ⟨c.top, 𝓛.between c M, top⟩ ((Gauge.anti_right _ le_sup_right).trans ((Gauge.self_inf ..).trans_le ((Gauge.mono_left _ c.top.hi).trans 𝓛.fills)))]
  simp only [sum_const, card_range, nsmul_eq_mul, ENNReal.coe_toReal]; linarith only [first, second, third, δ0]

theorem Faint.bounds_rule {κ : Type} [Fintype κ] {f₀ f : κ → Family Arr C} (h : ∀ k, IsFaint 𝓕 W (x <| L.arr m ·) (f₀ k) (f k)) (n : κ → B → ℤ) :
    Bounds 𝓕 W t x (copyCorank L R l m y (rule f₀ n)) (copyCorank L R l m y (rule f n)) := by
  have key (s : Finset κ) : ∀ q, IsCount L q → Bounds 𝓕 W t x (q + ∑ k ∈ s, partGauge L R l m (n k) y (f₀ k)) (q + ∑ k ∈ s, partGauge L R l m (n k) y (f k)) := by
    induction s using Finset.cons_induction with
    | empty => exact fun _ _ => .refl
    | cons k s _ i =>
      intro q c
      rw [sum_cons, sum_cons, ← add_assoc, ← add_assoc]
      refine (i _ (c.add (isCount_copyCorank _))).trans ?_
      rw [add_right_comm q, add_right_comm q (partGauge ..)]
      exact Faint.bounds t acts comm tight late (h k) (c.add (sum_induction _ _ (fun _ _ => .add) .zero fun _ _ => isCount_copyCorank _)) _
  have same {p q p' q'} (h : Bounds 𝓕 W t x p q) (e : ∀ ⦃V⦄ (X : Ops G V), L.Valid X → p X = p' X ∧ q X = q' X) : Bounds 𝓕 W t x p' q' := fun δ k =>
    (h δ k).mono fun _ h => h.mono fun _ h κ k l c => (e _ (c.valid t comm)).2.ge.trans (h κ k (fun c => (e _ (c.valid t comm)).1.trans_le (l c)) c)
  exact same (key .univ 0 .zero) fun _ X v => by simp only [zero_add, Finset.sum_apply, copyCorank_sum _ n v, and_self]

end FormsAsCovers.Summit.Far.Wild
