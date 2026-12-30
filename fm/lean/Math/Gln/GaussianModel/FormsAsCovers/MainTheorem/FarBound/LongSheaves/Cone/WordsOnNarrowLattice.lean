import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.FrameScalarExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.WordEstimatesWithRates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.SimpleFamilies

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Words
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Near.Lift (fixed_of_central)
open _root_.FormsAsCovers.Summit.Far.Line (IsWord Sends)
open scoped Pointwise ENNReal NNReal

variable {K Φ Φ' 𝔽 V R N : Type} [OpField K] [OpField Φ] [OpField Φ'] [OpField 𝔽] [Consts K Φ] [Consts K Φ'] [Fintype V] {Λ : Degrees K Φ} {Λ' : Degrees K Φ'}
  {A B : Subring Φ} {Q S : Set Site} (b : Blocks Q) (ι : Φ →ₒ Φ') {n : ℕ} {𝓒 : Set Φ}

def copies (A : Subring Φ) (m : ℕ) : Subring Φ := A.map (moveHom (Letters.onOdd b m))

def rings (A : Subring Φ) : Option (Finset ℕ) → Subring Φ | none => A | some s => s.sup (copies b A)

theorem rings_mono (l : A ≤ B) : ∀ o, rings b A o ≤ rings b B o
  | none => l
  | some _ => Finset.sup_mono_fun fun _ _ => image_mono l

theorem map_rings (A : Subring Φ) : ∀ o, (rings b A o).map ι.toRingHom = rings b (A.map ι.toRingHom) o
  | none => rfl
  | some s => (Finset.apply_sup_eq_sup_comp _ (Subring.map_sup · · _) (Subring.map_bot _)).trans <| Finset.sup_congr rfl fun _ _ => by
    simp only [Function.comp, copies, Subring.map_map]; exact congrArg (A.map ·) (RingHom.ext (map_move _ ι (map_smul ι)))

theorem move_central {x : Φ} (c : x ∈ Submonoid.center Φ) (J) : move J x = x := (exists_move_eq J x).elim fun γ e => e.trans (fixed_of_central c γ)

theorem rings_le_sup (l : B ≤ A ⊔ .closure 𝓒) (c : 𝓒 ⊆ Submonoid.center Φ) : ∀ o, rings b B o ≤ rings b A o ⊔ .closure 𝓒
  | none => l
  | some s => Finset.sup_le fun m i => Subring.map_le_iff_le_comap.2 <| l.trans <| sup_le
    (fun x k => le_sup_left (α := Subring Φ) (s.le_sup (f := copies b A) i ⟨x, k, rfl⟩))
    (Subring.closure_le.2 fun x k => mem_of_eq_of_mem (s := (rings b A (some s) ⊔ .closure 𝓒 : Subring Φ)) (move_central (c k) _) (le_sup_right (α := Subring Φ) (Subring.subset_closure k)))

theorem word_map [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (φ : Φ' →+* Module.End R N) (A : Subring Φ) (Z) :
    word G φ (A.map ι.toRingHom) Z = word G (φ.comp ι.toRingHom) A Z := by rw [word, word, times, Subring.coe_map, iSup_image]; rfl

variable {ι} in
theorem tame_map (k : ∀ c, ∃ (d : ℕ) (s : Φ'ˣ), ∀ x ∈ Λ.sec c, s * ι x ∈ Λ'.sec d) (h : Λ.IsTame A) : Λ'.IsTame (A.map ι.toRingHom) := fun e p => by
  obtain ⟨c, h⟩ := h e p
  obtain ⟨d, s, k⟩ := k c
  refine ⟨d, fun R N _ _ _ G φ Z => (G.mono_left iSup_image.le).trans ((h G (φ.comp ι.toRingHom) Z).trans (mul_le_mul' le_rfl ?_))⟩
  rw [← G.map_eq (f := φ s) ((Module.End.isUnit_iff _).1 (s.isUnit.map φ)).1 _ ⊥, Submodule.map_bot]
  exact G.mono_left (Submodule.map_le_iff_le_comap.2 (times_le.2 fun x m v i => by simpa using! mem_times (φ := φ) (k x m) i))

variable [Serves K Φ]

abbrev bare (h : Λ.IsRing S A) (const : ∀ a : K, ev (emb K Φ a) ∈ A) (J fix keeps aside subset) :=
  (⟨S, A, h, const, nofun, nofun, J, fix, keeps, aside, subset, nofun, nofun, nofun⟩ : Letters Empty Empty Empty Λ Q).setup (B := Empty) Empty b fun _ => none

theorem exists_sites (h : Λ.IsRing S A) (const : ∀ a : K, ev (emb K Φ a) ∈ A) :
    ∃ T : ℕ → Set Site, Pairwise (Function.onFun Disjoint T) ∧ ∀ s : Finset ℕ, Λ.IsRing (s.sup T) (rings b A s) :=
  let σ := bare (Q := ∅) { b with off := fun _ _ => id } h const (.refl _) (fun _ _ => rfl) (mapsTo_id _) (empty_disjoint _) (empty_subset _)
  ⟨σ.S, fun _ _ n => (σ.apart n).mono (σ.own _) (σ.own _), σ.rings⟩

variable (n) in
structure IsNarrow (Λ : Degrees K Φ) (A : Subring Φ) (L : Set Φ) (m η : ℝ≥0) (P : Lat Λ') : Prop where
  const (a : K) : ι (emb K Φ a) = emb K Φ' a
  covers (c : ℕ) : ∃ (d : ℕ) (s : Φ'ˣ), ∀ x ∈ Λ.sec c, s * ι x ∈ Λ'.sec d
  size : length P.V (P.row 0) ⊥ ≤ m
  narrow : ∃ (c : ℕ) (s : Φ'ˣ), (∀ a, Commute a s.1) ∧ (∀ x ∈ L, s * ι x ∈ Λ'.sec c) ∧ length P.V (P.row c) (P.row 0) ≤ η
  pure : ∀ o ∈ (Finset.range n).powerset.insertNone, length P.V (P.hi ⊓ P.span ((rings b A o).map ι.toRingHom) P.lo) P.lo ≤ η

variable {sec sec' : V → V → AddSubgroup 𝔽} {F : Λ.Frame sec} {ht : V → ℕ} {W W' : Widths Φ} {P : Lat Λ'} {m η : ℝ≥0} {k c : ℕ}

variable (F n m η c) in
def Bounds : Prop := ∃ e ≤ (1 : ℝ≥0), e * m ≤ η ∧ ∀ o ∈ (Finset.range n).powerset.insertNone,
  ∀ ⦃R N : Type⦄ [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (φ : Φ →+* Module.End R N) (Z), G (times φ (rings b F.ring o) Z) ⊥ ≤ (1 + e) * G (times φ (Λ.sec c) Z) ⊥

variable (F n m) in
theorem eventually_bounds (pos : 0 < η) : ∀ᶠ c in Filter.atTop, Bounds b n F m η c := by
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt pos m
  have tame : ∀ o, Λ.IsTame (rings b F.ring o) | none => F.isRing.tame | some s => ((exists_sites b F.isRing F.const).choose_spec.2 s).tame
  choose c h using fun o => tame o (1 + (min e 1 : ℝ≥0)) (mod_cast lt_add_of_pos_right 1 (lt_min e0 one_pos))
  filter_upwards [(Finset.range n).powerset.insertNone.eventually_all.2 fun o _ => Filter.eventually_ge_atTop (c o)] with k l
  exact ⟨min e 1, min_le_right .., by grw [min_le_left, mul_comm, small], fun o i R N _ _ _ G φ Z => (h o G φ Z).trans (mul_le_mul' le_rfl
    (G.mono_left (times_mono (fun x m => by simpa [l o i] using Λ.mul m (Λ.const (k - c o) 1)) le_rfl)))⟩

variable {b ι} (lies : ∀ v, Lies F.S (F.act v v 1)) (bounded : W.Bounded Λ) (top : ∀ v, ht v ≤ k) (bounds : Bounds b n F m η c)
  (h : IsNarrow b ι n Λ F.ring (Λ.sec c * W.of ((n + 1) * k)) m η P)

include lies bounded top bounds h in
theorem IsNarrow.fills {o} (mem : o ∈ (Finset.range n).powerset.insertNone) : Fills ((rings b (ring F ht W) o).map ι.toRingHom) P (4 * η) := by
  obtain ⟨⟨e, e1, small, tame⟩, j, s, comm, into, narrow⟩ := And.intro bounds h.narrow
  have image (L : Set Φ) Z : times P.φ (ι '' L) Z = times (P.φ.comp ι.toRingHom) L Z := iSup_image
  have pow (i) : W.of k ^ i ⊆ W.of (i * k) := by
    induction i with
    | zero => exact singleton_subset_iff.2 (W.one _)
    | succ i ih => rw [pow_succ, Nat.succ_mul]; exact mul_subset_iff.2 fun _ a _ b => W.mul (ih a) b
  refine (fills_of (A := (rings b F.ring o).map ι.toRingHom) (L := ι '' Λ.sec c) (Ξ := ι '' W.of ((n + 1) * k)) (e := e) (fun Z i z => ?_)
    (fun Z => by simpa only [← image] using! tame o mem (length P.V) (P.φ.comp ι.toRingHom) Z) ⟨_, Λ.const c 1, by simp⟩ ⟨_, W.one _, map_one ι⟩ comm
    (forall_mem_image.2 fun _ a => forall_mem_image.2 fun _ b => by simpa using into _ (mul_mem_mul a b)) h.size narrow (h.pure o mem)).mono le_rfl
    (by grw [small, e1]; exact le_of_eq (by ring))
  rw [Lat.span, Lat.span, word_map, word_map, image]
  obtain _ | t := o
  · exact word_le_times (ring_subset fun v => (top v).trans (Nat.le_mul_of_pos_left _ n.succ_pos))
  obtain ⟨T, apart, each⟩ := exists_sites b (isRing (ht := ht) lies bounded) (const_mem lies)
  refine (word_rings_le (A := copies b F.ring) each apart (fun i => ?_) (fun _ => W.comm (k := k)) (fun a _ v k => ?_) (fun t => ?_) t).trans
    (word_mono le_rfl (times_mono ((pow _).trans (W.mono (Nat.mul_le_mul_right _ ((Finset.card_le_card (t := .range n) (by simpa using mem)).trans (by simp))))) le_rfl))
  · rintro _ ⟨x, m, rfl⟩
    exact (AddSubgroup.closure_le (.comap (moveHom (Letters.onOdd b i)).toAddMonoidHom (.closure ((copies b F.ring i : Set Φ) * W.of k)))).2
      (mul_subset_iff.2 fun x a y c => AddSubgroup.subset_closure ⟨_, ⟨x, a, rfl⟩, y, c, ((map_mul (moveHom _) x y).trans (congrArg _ (move_central (W.central c) _))).symm⟩) (ring_subset top m)
  · exact mem_of_eq_of_mem (congrArg (P.φ · v) (h.const a)) (z.sub.keeps (Λ'.const 0 a) k)
  rw [← word_map]; exact P.span_ne (tame_map h.covers (each t).tame) inf_le_left

variable (𝓒) in
structure IsGood (G : Λ.Frame sec') (s 𝓓 : Set Φ) (m η : ℝ) {𝒱} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] (φ : Φ →+* Module.End 𝒱.R N) (U : Pair N 𝒱) : Prop where
  word : IsWord G φ U
  generic : ∀ x ∈ s, Line.IsGeneric φ U m η x
  sends : ∀ x ∈ 𝓒, Sends U U (φ x)
  kills : ∀ x ∈ 𝓓, U.hi ≤ U.lo.comap (φ x)

variable {Arr I E J Γ : Type} {G : Λ.Frame sec'} {L : Letters Arr I E Λ' Q} {s 𝓓 : Set Φ}

variable (ι F ht W 𝓒 𝓓 G L P) in
structure IsWide : Prop where
  sites : L.S = F.S
  eq : L.ring = G.ring.map ι.toRingHom
  le : ring F ht W ≤ G.ring
  ge : G.ring ≤ ring F ht W ⊔ .closure 𝓒
  mem : ∀ x ∈ 𝓒, x ∈ Submonoid.center Φ ∧ ∃ c, ι x ∈ Λ'.sec c
  dead : ∀ x ∈ 𝓓, x ∈ Submonoid.center Φ ∧ P.hi ≤ P.lo.comap (P.φ (ι x))

omit [Consts K Φ] [Serves K Φ] in
variable (ι) in
theorem central_map {x} (c : x ∈ Submonoid.center Φ) : ι x ∈ Submonoid.center Φ' := Submonoid.mem_center_iff.2 fun y =>
  ((Lies.of_fixed (S := ∅) fun g => by rw [← map_smul, fixed_of_central c]).apart (Nominal.lies y) (empty_disjoint _)).commute.symm

variable [Serves K Φ'] (wide : IsWide ι 𝓒 F ht W P G L 𝓓) (sub : s ⊆ ring F ht W)
include lies bounded top bounds h wide sub

theorem IsNarrow.good {o} (mem : o ∈ (Finset.range n).powerset.insertNone) : P.Tight (rings b L.ring o) (4 * η) ∧ ∀ (t : Λ'.IsTame (rings b L.ring o)) (j : Site ↪ Site),
    (∀ x ∈ ring F ht W, move j x ∈ rings b (ring F ht W) o) → (∀ x ∈ L.ring, move j x ∈ rings b L.ring o) →
      IsGood 𝓒 G s 𝓓 P.base.space.len (12 * η) (P.φ.comp ((moveHom j).comp ι.toRingHom)) (P.pair t) := by
  have fills := h.fills lies bounded top bounds mem
  have le : (rings b (ring F ht W) o).map ι.toRingHom ≤ rings b L.ring o := by rw [wide.eq, ← map_rings]; exact image_mono (rings_mono b wide.le o)
  have same ⦃Z⦄ (z : P.Between Z) := word_eq (G := length P.V) (φ := P.φ) (Z := Z) (Ξ := ι.toRingHom '' 𝓒) le
    (by rw [wide.eq, ← map_rings, ← RingHom.map_closure, ← Subring.map_sup]; exact image_mono (rings_le_sup b wide.ge (fun x m => (wide.mem x m).1) o))
    (forall_mem_image.2 fun x m => ⟨Submonoid.mem_center_iff.1 (central_map ι (wide.mem x m).1), z.stable (wide.mem x m).2.choose_spec⟩)
  refine ⟨fills.tight same, fun t j small big => ⟨⟨fun {x} m => Line.sends_pair t P (big _ (wide.eq.ge ⟨x, m, rfl⟩)), P.span (rings b L.ring o) (P.row 0), ?_, ?_⟩, fun x m => ?_, fun x m => ?_, fun x m => ?_⟩⟩
  · exact ne_top_of_le_ne_top (P.span_ne t (le_refl (P.row 0))) (Gauge.mono_left _ (times_le.2 fun x m _ => mem_word (big _ (wide.eq.ge ⟨x, m, rfl⟩))))
  · exact (congrArg (length _ · _) (P.span_hi _)).trans (P.span_sup ..)
  · obtain ⟨γ, e⟩ := exists_move_eq j x
    have := fills.generic same le t (x := move j (ι x)) ⟨_, small x (sub m), map_move _ ι (map_smul ι) x⟩
    rw [Line.IsGeneric, show ‖move j (ι x)‖ = ‖x‖ by rw [← map_move _ ι (map_smul ι), e]; simp] at this
    exact this.trans_eq (by push_cast; ring)
  · have c := central_map ι (wide.mem x m).1
    have := P.mem_ring t (.inr ⟨(wide.mem x m).2, fun a _ => (Submonoid.mem_center_iff.1 c a).symm⟩)
    rw [← move_central c j] at this; exact ⟨this.1, this.2⟩
  have c := central_map ι (wide.dead x m).1
  exact (Line.kills_pair (x := ⟨_, c⟩) t (wide.dead x m).2).trans_eq (congrArg (Submodule.comap <| P.φ ·) (move_central c j).symm ▸ rfl)

theorem IsNarrow.simple {R : Rule Arr Γ} {arrow : Arr → Φ} (eq : L.arrow = (ι <| arrow ·)) (part) {e : ℝ} {a C : ℝ≥0} (le : 4 * η ≤ e)
    (lift : ∀ φ (U : Pair P.N P.V), IsGood 𝓒 G s 𝓓 P.base.space.len (12 * η) φ U →
      |R.len (U.ops (φ <| arrow ·)) - a * P.base.space.len| ≤ e ∧ R.LiftContinuousAt C e (U.ops (φ <| arrow ·)).type) : (L.setup J b part).Simple R e a C n P := by
  have key {o} := h.good lies bounded top bounds wide sub (o := o)
  obtain ⟨tight, good⟩ := key (o := none) (by simp)
  have near := abs_sub_le_iff.1 (lift _ _ (good L.isRing.tame (.refl _) (by simp [rings]) (by simp [rings]))).1
  have ops : (L.setup J b part).arrow = fun a => moveHom (.refl _) (ι (arrow a)) := eq.trans (by simp)
  refine ⟨fun t l => (key (o := some t) (by simpa using l)).1.weaken le, tight.weaken le, ?_, ?_, fun t l j m => ?_⟩
  · rw [ops]; exact sub_le_iff_le_add'.1 near.1
  · rw [ops]; exact sub_le_comm.1 near.2
  let σ := bare b (isRing (ht := ht) lies bounded) (const_mem lies) L.J (wide.sites ▸ L.fix) L.keeps L.aside L.subset
  simp only [(L.setup J b part).arr, show (L.setup J b part).arrow = _ from eq]
  exact (lift _ _ ((key (o := some t) (by simpa using l)).2 ((L.setup J b part).rings t).tame (σ.J j) (fun x k => t.le_sup (f := σ.ring) m (σ.moved j x k))
    fun x k => t.le_sup (f := L.rings b) m ((L.setup J b part).moved j x k))).2

end FormsAsCovers.Summit.Far.Wide
