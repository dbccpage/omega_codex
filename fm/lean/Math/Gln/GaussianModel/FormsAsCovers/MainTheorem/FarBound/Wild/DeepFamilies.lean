import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.CellGaugeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.ArrowSequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.RuleParts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.RescaledTypes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.CriterionProof

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Words Words.Lat Orders
open Lift.Worlds (Part Family rule ruleOf projections)
open scoped NNReal

variable {K Φ G Arr B J I E ι β : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {𝒩 : Set Φ} {c C : ℝ≥0}

section
variable {Λ : Degrees K Φ} {A : Subring Φ} {r : ℝ} {m : ℝ≥0}

variable (Λ 𝒩) in
abbrev deepTameLattices (m) := Lat.deep Λ {A | Λ.IsTame A} 𝒩 m

theorem isDeep_deepTameLattices : IsDeep (deepTameLattices 𝒩 Λ m) (fun W => W) {A | Λ.IsTame A} := ((tendsto_deep fun _ => id).1 tendsto_id).1

abbrev scaledLat (W : Lat Λ) (r : ℝ) : Lat Λ := { W with
  V := Base.scaled W.V r
  finite n := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (W.finite n)
  onto n := mul_eq_zero_of_right _ (W.onto n) }

theorem span_scaled (W : Lat Λ) (p : 0 < r) (A Z) : (scaledLat W r).span A Z = W.span A Z := eq_of_forall_le_iff fun _ =>
  (Gauge.le_closure_iff _).trans ((mul_eq_zero_iff_left (ENNReal.ofReal_pos.2 p).ne').trans (length W.V).le_closure_iff.symm)

theorem type_scaledLat (W : Lat Λ) (p : 0 < r) (t : Λ.IsTame A) (x : G → Φ) : ((scaledLat W r).ops t x).type = r • (W.ops t x).type := by
  rw [← Base.type_rescale _ p.le, Lat.ops, show (scaledLat W r).pair t = ⟨(W.pair t).hi, (W.pair t).lo, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (W.pair t).finite⟩ by
    unfold Lat.pair; congr 1 <;> exact span_scaled W p ..]
  rfl

theorem len_cell {W : Lat Λ} (c : W.Cell) (p : 0 ≤ r) : (scaledLat c.lat r).base.space.len = r * c.len :=
  (ENNReal.toReal_ofReal_mul _ (length W.V _ _) p).trans (congrArg (r * (length W.V).real · c.lo) c.top.iSup_eq)

theorem eventually_cell (D : ℝ≥0) {p : Lat Λ → Prop} (h : ∀ᶠ W in deepTameLattices 𝒩 Λ (D * m), p W) :
    ∀ᶠ W in deepTameLattices 𝒩 Λ m, ∀ (c : W.Cell), ∀ r ∈ Set.Ioc (0 : ℝ) D, p (scaledLat c.lat r) := by
  let l := comap (fun x : Σ W : Lat Λ, W.Cell × Set.Ioc (0 : ℝ) D => x.1) (deepTameLattices 𝒩 Λ m)
  have d : IsDeep l (·.2.1.lat) _ := ((isDeep_deepTameLattices.comp tendsto_comap).sub (·.2.1.top)).quot (·.2.1.between)
  have le (r : Set.Ioc (0 : ℝ) D) (x : ENNReal) : .ofReal r * x ≤ D * x := mul_le_mul_left (ENNReal.ofReal_le_of_le_toReal r.2.2) x
  have lim {f} (h : Tendsto f l (𝓝 (0 : ENNReal))) := IsDeep.squeeze (mul_zero (D : ENNReal) ▸ ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)) fun x => le x.2.2 (f x)
  have size : ∀ᶠ x in l, length _ ((scaledLat x.2.1.lat x.2.2).row 0) ⊥ ≤ (D * m : ℝ≥0) ∧ (scaledLat x.2.1.lat x.2.2).Nil 𝒩 :=
    (((tendsto_deep fun _ => id).1 tendsto_id).2.comap _).mono fun x (h : length x.1.V (x.1.row 0) ⊥ ≤ m ∧ x.1.Nil 𝒩) =>
    ⟨(le _ _).trans (mul_le_mul_right ((Gauge.mono_left (length x.1.V) inf_le_left).trans h.1) _),
      fun y i => (h.2 y i).imp fun j (k : x.1.hi ≤ x.1.lo.comap (x.1.φ (y ^ j))) => (Between.iSup_eq (P := x.1) x.2.1.top).trans_le (x.2.1.top.hi.trans (k.trans (Submodule.comap_mono x.2.1.bot.lo)))⟩
  refine (eventually_comap.1 (((tendsto_deep fun _ => id).2 ⟨⟨⟨_, size.mono fun _ => And.left⟩, (lim <| d.narrow ·), d.tame, fun A i => ?_⟩, size⟩).eventually h)).mono
    fun W h c r i => h ⟨W, c, r, i⟩ rfl
  exact (lim (d.pure A i)).congr fun x => 
    congrArg (fun Z => ENNReal.ofReal x.2.2 * length x.1.V (x.2.1.lat.hi ⊓ Z) x.2.1.lo) (span_scaled x.2.1.lat x.2.2.2.1 A x.2.1.lo).symm

theorem eventually_drops {L : Layout G Arr B} {σ : Setup Λ L} {R : Rule Arr B} {S η a n} (ring : Λ.IsRing S σ.frame) (b : R.Bounded C) (nil : ∀ x ∈ 𝒩, Lies ∅ x ∧ ∃ c, x ∈ Λ.sec c)
    (h : ∀ᶠ W in deepTameLattices 𝒩 Λ m, W.base.space.len ≤ a → σ.Simple R η c C n W) :
    ∀ᶠ W in deepTameLattices 𝒩 Λ m, W.base.space.len ≤ a → ∀ ⦃w⦄ (h : σ.Wild W w), h.cube.Fits n ((3 + 4 * c + 4 * C) * η) c C R ∧ h.cube.Drops R n ((3 + 4 * c + 4 * C) * η) c C := by
  refine eventually_inf_principal.1 (σ.eventually_drops ring b (Boxes.closed_inf (closed_deep (fun _ => id) nil) (Boxes.closed_short a)) (eventually_inf_principal.2 ?_))
  have sub : Tendsto (fun x : Σ W : Lat Λ, Subtype W.Between => x.2.2.sub) (comap Sigma.fst (deepTameLattices 𝒩 Λ m)) (deepTameLattices 𝒩 Λ m) :=
    (tendsto_deep fun _ => id).2 ⟨(isDeep_deepTameLattices.comp tendsto_comap).sub (·.2.2), (((tendsto_deep fun _ => id).1 tendsto_id).2.comap _).mono fun x h =>
      ⟨(Gauge.mono_left (length x.1.V) inf_le_left).trans h.1, fun y i => (h.2 y i).imp fun _ k => x.2.2.iSup_eq.trans_le (x.2.2.hi.trans k)⟩⟩
  filter_upwards [h, eventually_comap.1 (sub.eventually h)] with W h k l
  exact ⟨h l, fun Z z => k ⟨W, Z, z⟩ rfl (le_trans (ENNReal.toReal_mono W.base.finite (Gauge.mono_left (length W.V) (z.iSup_eq.trans_le z.hi))) l)⟩

end

variable {Γ Ω S : Type} [AddCommGroup Γ] [DecidableEq Γ] [Module ℝ Γ] [Ring Ω] [SetLike S Ω] [AddSubgroupClass S Ω] {𝒜 : Γ → S} [GradedRing 𝒜] {d : ℕ} [NeZero d]
  {𝔸 : RamanujanBound.Axes 𝒜 d} {A : FormsAsCovers.Language.Rich 𝔸} [Fintype B] [DecidableEq B] {Q : Set Site} {Λ : ι → Degrees K Φ} {r r' : ℝ}

def IsGood (D : Lift.Support A) (η : ℝ) {V} (Z : Words.Ops (Lift.Sym A) V) : Prop := ∃ F, Nonempty (D.Near Z.spaces.e F η)

theorem mem_goodTypes {α : Type} {𝓕 : Filter α} {D : α → Lift.Support A} {V : α → _} {Z : ∀ i, Words.Ops (Lift.Sym A) (V i)} (good : ∀ η > 0, ∀ᶠ i in 𝓕, IsGood (D i) η (Z i))
    (len : Tendsto (Z · |>.space.len) 𝓕 (𝓝 r)) : (Z · |>.type) ∈ Lift.Worlds.goodTypes D 𝓕 := ⟨V, Z, r, rfl, good, len⟩

variable (J 𝒩 c C) (𝒰 : Ultrafilter (ι × β)) (F : ∀ i, Letters (Lift.Sym A) I E (Λ i) Q) (count : Q.Countable) (b : Blocks Q) (π : Fin 3 ↪ B) (o : I)

def Mostly (p : ∀ i, Lat (Λ i) → Prop) : Prop := ∀ a, ∀ᶠ x : ι × β in 𝒰, ∀ m, ∀ᶠ W in deepTameLattices 𝒩 (Λ x.1) m, W.base.space.len ≤ a → p x.1 W

variable (A) in
abbrev Lengths := Family (Lift.Sym A) ⟨Lift.huge d, Lift.huge_pos.le⟩

structure Suit (f : ι → B → Lengths A) : Prop where
  bounded (i) : (rule (f i) (projections (B := B))).Bounded C
  simple (k) : ∀ η > 0, Mostly 𝒩 𝒰 fun i => ((F i).setup J b (some ∘ π)).Simple (rule (f i) projections) η c C k

abbrev Suits (P : ι → B → Part A) : Prop := Suit J 𝒩 c C 𝒰 F b π fun i k => (P i k).family

structure Setting (T : ι → Part A) : Prop where
  nil (i) : ∀ x ∈ 𝒩, Lies ∅ x ∧ ∃ c, x ∈ (Λ i).sec c
  idem (i) : IsIdempotentElem ((F i).letter (.inl o) : Φ)
  pos : 0 < (c : ℝ)
  zero (i) : (T i).t = 0
  suits : Suits J 𝒩 c C 𝒰 F b π fun i _ => T i
  good (s) : ∀ m ∈ s, ∀ η > 0, Mostly 𝒩 𝒰 fun i W => letI σ := (F i).setup J b (some ∘ π); IsGood (T i).D η (W.ops (σ.rings s).tame (σ.x <| .arr m ·))

structure AreDeep (X : ∀ x : ι × β, Lat (Λ x.1)) (r : ℝ) : Prop where
  late ⦃p : ∀ i, Lat (Λ i) → Prop⦄ : (∀ i m, ∀ᶠ W in deepTameLattices 𝒩 (Λ i) m, p i W) → ∀ᶠ x : ι × β in 𝒰, p x.1 (X x)
  pos : 0 < r
  len : Tendsto (X · |>.base.space.len) 𝒰 (𝓝 r)

abbrev cases (P : ι → B → Part A) (X : ∀ x : ι × β, Lat (Λ x.1)) (x : ι × β) := Case.ofLat J (F x.1) (ruleOf (P x.1) (projections (B := B))) (X x)

abbrev spanned (n i) (W : Lat (Λ i)) := W.ops (((F i).setup J b (some ∘ π)).rings (.range n)).tame (((F i).setup J b (some ∘ π)).restrictedSymbolValue (.range n) .univ)

variable {J 𝒩 c C 𝒰 F b π o} {X Y : ∀ x : ι × β, Lat (Λ x.1)} {T : ι → Part A} {P N N' : ι → B → Part A} {m n : ℕ}

set_option quotPrecheck false
local notation "𝐋" => (layout (K := K) (Φ := Φ) (Arr := Lift.Sym A) (J := J) (I := I) (E := E) (some ∘ π)).levels (Λ := Φ)

abbrev rules (P : ι → B → Part A) (x : ι × β) := ruleOf (P x.1) (projections (B := B))

abbrev atLevel (i : ι) : FreeRing (Words.Sym (Name K Φ (ι → Arr) J I E) Φ) →+* FreeRing (Words.Sym (Name K Φ Arr J I E) Φ) := FreeRing.map (Sym.arrows (Function.eval i))

variable (J F b π) in
irreducible_def gaugeOf (N P : ι → B → Part A) (m n : ℕ) (y : FreeRing (Words.Sym (Name K Φ (ι → Lift.Sym A) J I E) Φ)) (i : ι) (W : Lat (Λ i)) : ℝ :=
  copyCorank 𝐋 (ruleOf (N i) projections) (.range m) m (atLevel i y) (ruleOf (P i) projections) (spanned J F b π n i W)

local notation "𝐪" => gaugeOf J F b π N

variable (J 𝒰 F b π) in
def HasStandardCoranks (N : ι → B → Part A) (T : ι → Part A) (X : ∀ x : ι × β, Lat (Λ x.1)) (m n : ℕ) : Prop :=
  ∀ y, Alike 𝒰 (fun x => gaugeOf J F b π N N m n y x.1 (X x)) fun x => gaugeOf J F b π N (fun i _ => T i) m n y x.1 (X x)

theorem AreDeep.mostly (h : AreDeep 𝒩 𝒰 X r) (p) (k : Mostly 𝒩 𝒰 p) : ∀ᶠ x : ι × β in 𝒰, p x.1 (X x) := by
  filter_upwards [h.late (p := fun i W => (∀ m, ∀ᶠ W in deepTameLattices 𝒩 (Λ i) m, W.base.space.len ≤ r + 1 → p i W) → W.base.space.len ≤ r + 1 → p i W)
    fun _ m => eventually_imp_distrib_left.2 (· m), k (r + 1), h.len.eventually_le_const (lt_add_one r)] with _ using id

theorem AreDeep.tendsto (h : AreDeep 𝒩 𝒰 X r) {f : ∀ i, Lat (Λ i) → ℝ} (k : ∀ i m, Tendsto (f i) (deepTameLattices 𝒩 (Λ i) m) (𝓝 0)) : Tendsto (fun x : ι × β => f x.1 (X x)) 𝒰 (𝓝 0) :=
  fun U u => h.late (p := (f · · ∈ U)) (k · · u)

theorem mem_tames {Λ : Degrees K Φ} (H : Letters Arr I E Λ Q) (J : Type) (b) (part : Fin 3 → Option B) (s : Finset ℕ) : s.sup (H.rings b) ∈ {A : Subring Φ | Λ.IsTame A} := by
  rw [Set.mem_ofPred_eq, show H.rings b = (H.setup J b part).ring from rfl]; exact (Setup.rings _ s).tame

theorem AreDeep.rank (h : AreDeep 𝒩 𝒰 X r) (H : ∀ i, Letters Arr I E (Λ i) Q) (R : ι → Rule Arr B) (y) : letI Z (x : ι × β) := Case.ofLat J (H x.1) (R x.1) (X x)
    Alike 𝒰 (Case.spans count b π Z (.range n) · |>.type (.image y)) fun i => ‖FreeRing.lift ((Z i).values b π n) y‖ * (Case.spans count b π Z (.range n) i).space.len := by
  refine h.tendsto (f := fun i W => letI Z := Case.ofLat J (H i) (R i) W; letI Y := (Z.cube count b (some ∘ π)).word (.range n)
    Y.type (.image y) - ‖FreeRing.lift (Z.values b π n) y‖ * Y.space.len) fun i m => ?_
  obtain _ | ⟨⟨W⟩⟩ := isEmpty_or_nonempty (Lat (Λ i)); · exact tendsto_of_isEmpty
  have key (W) := (Case.ofLat J (H i) (R i) W).spans_act (n := n) count b π rfl y
  exact (isDeep_deepTameLattices.tendsto_act (mem_tames (H i) J b (some ∘ π) (.range n)) (key W).1).congr fun W => by rw [Ops.type_image, (key W).2]; rfl

theorem word_arrows {Λ : Degrees K Φ} (H : Letters Arr I E Λ Q) (R W) {t : Finset ℕ} (i : m ∈ t) : letI σ := H.setup J b (some ∘ π)
    (((Case.ofLat J H R W).cube count b (some ∘ π)).word t).comap ((layout (some ∘ π)).levels.arr m) = W.ops (σ.rings t).tame (σ.x <| .arr m ·) :=
  congrArg (Pair.ops _) (funext fun _ => (ite_eq_left fun j o => ite_eq_right (by grind)).trans ((Case.ofLat J H R W).ω_eq count b _ nofun))

theorem AreDeep.drops (h : AreDeep 𝒩 𝒰 X r) (H : ∀ i, Letters Arr I E (Λ i) Q) (R : ι → Rule Arr B) (bound : ∀ i, (R i).Bounded C) (nil : ∀ i, ∀ x ∈ 𝒩, Lies ∅ x ∧ ∃ c, x ∈ (Λ i).sec c)
    (s : ∀ η > 0, Mostly 𝒩 𝒰 fun i => ((H i).setup J b (some ∘ π)).Simple (R i) η c C n) : ∀ η > 0, ∀ᶠ x : ι × β in 𝒰,
      ∀ ⦃w⦄ (k : ((H x.1).setup J b (some ∘ π)).Wild (X x) w), k.cube.Fits n η c C (R x.1) ∧ k.cube.Drops (R x.1) n η c C := fun η _ => by
  obtain ⟨η, p, rfl⟩ : ∃ ε > 0, (3 + 4 * c + 4 * C) * ε = η := ⟨η / (3 + 4 * c + 4 * C), by positivity, mul_div_cancel₀ η (by positivity)⟩
  exact h.mostly (fun i W => ∀ ⦃w⦄ (k : ((H i).setup J b (some ∘ π)).Wild W w), k.cube.Fits n ((3 + 4 * c + 4 * C) * η) c C (R i) ∧ k.cube.Drops (R i) n ((3 + 4 * c + 4 * C) * η) c C)
    fun a => (s η p a).mono fun x s m => eventually_drops (H x.1).isRing (bound _) (nil _) (s m)

theorem spans_eq (x) : Case.spans count b π (cases J F P X) (.range n) x = spanned J F b π n x.1 (X x) := congrArg _ (funext ((cases J F P X x).spans_op count b π rfl))

theorem acts_sup_ring_univ {Λ : Degrees K Φ} {L : Layout G Arr B} (σ : Setup Λ L) (s g) : Acts Λ (s.sup σ.ring) (σ.restrictedSymbolValue s .univ g) := by
  obtain g | _ | _ | _ := g <;> try exact .inl (zero_mem _)
  simp only [Setup.restrictedSymbolValue]; split_ifs with h
  exacts [σ.mem h.2, .inl (zero_mem _)]

theorem commute_of_tag_ne_zero {Λ : Degrees K Φ} {L : Layout G Arr B} (σ : Setup Λ L) (s) :
    ∀ m g, L.levels.tag m g ≠ 0 → ∀ a, Commute (σ.restrictedSymbolValue s .univ g) (σ.restrictedSymbolValue s .univ (.op (L.arr m a))) := by
  rintro m (g | _ | _ | _) ne a <;> try exact .zero_left _
  simp only [Setup.restrictedSymbolValue]; split_ifs
  exacts [σ.comm m g ne a, .zero_right _, .zero_left _, .zero_left _]

theorem apply_range_arr_of_lt {Λ : Degrees K Φ} {L : Layout G Arr B} (σ : Setup Λ L) (lt : m < n) (a) : σ.restrictedSymbolValue (.range n) .univ (L.levels.arr m a) = σ.x (L.arr m a) :=
  ite_eq_left ⟨trivial, fun j o => by rw [L.tag_arrow]; grind⟩

theorem step_zero {L : Layout G Arr B} {V} {X : Words.Ops G V} (v : L.Valid X) (R R' : Rule Arr B) (l k) : R'.step L k (R.type L l X) (.image 0) = 0 := by
  obtain ⟨_, -, e⟩ := R.step_type v ▸ (v.isType.step R l).step R' k
  rw [← e, Ops.type_image]; simp

theorem step_arrows {D} (f : B → Family (Lift.Sym A) D) (i : ι) {t} (h : (𝐋).IsType t) (l) : letI φ := Sym.arrows (Function.eval i)
    (rule (f · |>.comap (Function.const ι)) projections).step (layout (some ∘ π)).levels l (renamed φ t) = renamed φ ((rule f projections).step 𝐋 l t) := by
  obtain ⟨_, v, rfl⟩ := h
  rw [Rule.step_type _ v]
  exact Lift.Worlds.word_comap _ _ _ _ (by rfl) (by rintro m ((_ | (_ | _ | _) | _ | _) | _ | _ | _) <;> rfl) (fun _ _ => ⟨_, rfl⟩) l v

theorem type_arrows {D} (f : B → Family (Lift.Sym A) D) (i R W l) : (rule (f · |>.comap (Function.const ι)) projections).type (layout (some ∘ π)).levels l
    (((Case.ofLat J ((F i).comap (Function.eval i)) R W).cube count b (some ∘ π)).word (.range n)) =
      renamed (Sym.arrows (Function.eval i)) ((rule f projections).type 𝐋 l (spanned J F b π n i W)) := by
  have v : (𝐋).Valid (spanned J F b π n i W) := fun _ _ n a => Pair.commute ((commute_of_tag_ne_zero _ _ _ _ n a).map _)
  rw [← Rule.step_type _ v, ← step_arrows f i v.isType, ← Rule.step_type _ (Cube.valid_word _ _), Case.word_comap _ _ _ _ _ (rule f projections), Ops.comap_type]
  exact congrArg (fun ω => Rule.step _ l (renamed _ (Pair.ops _ ω).type) _) (funext (Case.spans_op count b π _ rfl))

theorem step_comap {D} (f g : B → Family (Lift.Sym A) D) (i W l k) : letI φ := Sym.arrows (Function.eval i); letI t := (rule f projections).type 𝐋 l (spanned J F b π n i W)
    (rule (g · |>.comap (Function.const ι)) projections).step (layout (some ∘ π)).levels k (renamed φ t) = renamed φ ((rule g projections).step 𝐋 k t) :=
  have v : (𝐋).Valid (spanned J F b π n i W) := fun _ _ n a => Pair.commute ((commute_of_tag_ne_zero _ _ _ _ n a).map _)
  step_arrows g i (Rule.step_type _ v ▸ v.isType.step ..) k

theorem valid_spanned (i W) : (𝐋).Valid (spanned J F b π n i W) := fun _ _ n a => Pair.commute ((commute_of_tag_ne_zero _ _ _ _ n a).map _)

theorem gaugeOf_scaled (y i W) {u : ℝ} (p : 0 < u) : 𝐪 P m n y i (scaledLat W u) = u * 𝐪 P m n y i W := by
  have v := valid_spanned (J := J) (F := F) (b := b) (π := π) (n := n) i
  rw [gaugeOf_def, gaugeOf_def, copyCorank_def, copyCorank_def, Rule.type_congr _ (v _) (v W) p (type_scaledLat W p ..), ← Rule.step_type _ (v W),
    ((v W).isType.step ..).step_nonneg _ p.le, mul_sub]; rfl

theorem gaugeOf_cell (y i) {W : Lat (Λ i)} (c : W.Cell) : letI σ := (F i).setup J b (some ∘ π); 𝐪 P m n y i c.lat =
    copyCorank 𝐋 (ruleOf (N i) projections) (.range m) m (atLevel i y) (ruleOf (P i) projections) (c.ops (σ.rings (.range n)).tame (σ.restrictedSymbolValue (.range n) .univ)) := by
  rw [gaugeOf_def, spanned, Lat.ops, c.pair_lat]

theorem gaugeOf_whole (y i W) : 𝐪 P m n y i (whole W).lat = 𝐪 P m n y i W := (gaugeOf_cell ..).trans (gaugeOf_def ..).symm

theorem step_eq (y i R W) : letI ρ (P : ι → B → Part A) := rule (P i · |>.family.comap (Function.const ι)) (projections (B := B))
    (ρ P).step (layout (some ∘ π)).levels [m] ((ρ N).type (layout (some ∘ π)).levels (.range m)
      (((Case.ofLat J ((F i).comap (Function.eval i)) R W).cube count b (some ∘ π)).word (.range n))) (.image y) = 𝐪 P m n 0 i W - 𝐪 P m n y i W := by
  rw [type_arrows, step_comap, renamed_image, gaugeOf_def, gaugeOf_def, copyCorank_def, copyCorank_def, map_zero, step_zero (valid_spanned i W), sub_zero, sub_sub_cancel]

theorem eventually_linear {S : ι × β → Type} [∀ x, Nonempty (S x)] {q len : ∀ x, S x → ℝ} {D ρ ε : ℝ} {δ : ι → ℝ} (D0 : 0 ≤ D) (ρ0 : 0 ≤ ρ) (p : 0 < ε) (δ0 : ∀ i, 0 < δ i)
    (len0 : ∀ x c, 0 ≤ len x c) (crude : ∀ η : ι → ℝ, (∀ i, 0 < η i) → ∀ᶠ x : ι × β in 𝒰, ∀ c, q x c ∈ Set.Icc 0 (D * (η x.1 + len x c)))
    (same : ∀ (η : ι → ℝ) (c : ∀ x, S x), (∀ i, 0 < η i) → (∀ᶠ x : ι × β in 𝒰, η x.1 ≤ len x (c x)) → Tendsto (fun x => (max (η x.1) (len x (c x)))⁻¹ * q x (c x)) 𝒰 (𝓝 ρ)) :
    ∀ᶠ x : ι × β in 𝒰, ∀ c, |q x c - ρ * len x c| ≤ ε * len x c + δ x.1 := by
  by_contra no
  obtain ⟨c, bad⟩ := skolem.1 ((Ultrafilter.eventually_not.2 no).mono fun _ => not_forall.1)
  choose η η0 small using fun i => exists_pos_mul_lt (δ0 i) (2 * D + ρ)
  have large : ∀ᶠ x : ι × β in 𝒰, η x.1 ≤ len x (c x) := (bad.and (crude η η0)).mono fun x ⟨bad, k⟩ => le_of_not_ge fun l => bad <| by
    have := len0 x (c x)
    refine (abs_sub ..).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    grw [abs_of_nonneg (k _).1, (k _).2, abs_of_nonneg (by positivity), l]; linarith only [small x.1]
  obtain ⟨x, bad, large, near⟩ := (bad.and (large.and (Metric.tendsto_nhds.1 (same η c η0 large) ε p))).exists
  have c0 := (η0 _).trans_le large
  rw [max_eq_right large, Real.dist_eq, inv_mul_eq_div, div_sub' c0.ne', abs_div, abs_of_pos c0, div_lt_iff₀ c0, mul_comm] at near
  exact bad (le_add_of_le_of_nonneg near.le (δ0 _).le)

theorem alike_of_close {f g len u : ι × β → ℝ} {D : ι → ℝ} {a : ℝ} (D0 : ∀ i, 0 < D i) (mem : ∀ x, u x ∈ Set.Icc 0 (D x.1)⁻¹) (le : ∀ᶠ x in 𝒰, u x * len x ≤ a)
    (h : ∀ ε > 0, ∀ δ : ι → ℝ, (∀ i, 0 < δ i) → ∀ᶠ x : ι × β in 𝒰, |f x - g x| ≤ ε * len x + δ x.1) : Alike 𝒰 (fun x => u x * f x) fun x => u x * g x := alike_iff.2 fun η p => by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p (a + 1)
  filter_upwards [h ε p _ (mul_pos p <| D0 ·), le] with x h l
  have := mul_le_mul_of_nonneg_left (add_le_add l ((le_inv_mul_iff₀ (D0 _)).1 ((mem x).2.trans (mul_one _).ge))) p.le
  grw [← abs_sub_le_iff, ← mul_sub, abs_mul, abs_of_nonneg (mem x).1, h]
  exacts [by linarith only [this, small], (mem x).1]

end FormsAsCovers.Summit.Far.Wild
