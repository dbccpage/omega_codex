import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ProfiniteCovers.HochschildSerre
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.Tr
open SoftComplexes (meq)
variable {X Y W W' : Type} [AddCommGroup W] [AddCommGroup W']

abbrev AlexanderSpanierCochain (X W : Type) := X × List X → W
variable {a b : AlexanderSpanierCochain X W} {k : ℤ} {x : X} {S : Set X} {H : AddSubgroup W} {H' : AddSubgroup W'}

def up : AlexanderSpanierCochain X W →+ List X → W := .mk' (fun a => fun | [] => 0 | x :: l => a (x, l)) fun _ _ => by ext l; cases l <;> simp
def d : AlexanderSpanierCochain X W →+ AlexanderSpanierCochain X W := .mk' (fun a s => δ (up a) (s.1 :: s.2)) fun _ _ => by ext; simp
def pull (f : Y → X) (g : W →+ W') : AlexanderSpanierCochain X W →+ AlexanderSpanierCochain Y W' := .mk' (fun a s => g (a (f s.1, s.2.map f))) fun _ _ => by ext; simp
open Classical in
def cut (S : Set X) : AlexanderSpanierCochain X W →+ AlexanderSpanierCochain X W := .mk' (fun a s => if s.1 ∈ S then a s else 0) fun _ _ => by ext; simp [ite_add_ite]
def cone (x : X) (a : AlexanderSpanierCochain X W) : AlexanderSpanierCochain X W := fun s => a (x, s.1 :: s.2)
def cst (w : W) : AlexanderSpanierCochain X W := fun s => if s.2.length = 0 then w else 0

@[simp] theorem pull_apply (f : Y → X) (g : W →+ W') (a s) : pull f g a s = g (a (f s.1, s.2.map f)) := rfl
open Classical in
@[simp] theorem cut_apply (s) : cut S a s = if s.1 ∈ S then a s else 0 := rfl
theorem d_apply (s) : d a s = δ (up a) (s.1 :: s.2) := rfl
@[simp] theorem d_nil : d a (x, []) = 0 := sub_self (0 : W)

@[simp] theorem d_d (a : AlexanderSpanierCochain X W) : d (d a) = 0 := by
  have : up (d a) = δ (up a) := by ext l; cases l <;> rfl
  ext s; rw [d_apply, this, δ_δ]; rfl

theorem cone_d (x : X) (a : AlexanderSpanierCochain X W) : cone x (d a) = a - cst (a (x, [])) - d (cone x a) := by
  ext ⟨y, l⟩; rcases l with _ | ⟨z, l⟩ <;> simp [cone, d, up, cst, δ_cons]

theorem d_pull (f : Y → X) (g : W →+ W') (a) : d (pull f g a) = pull f g (d a) := by
  ext s; rw [pull_apply, d_apply, d_apply]; dsimp only
  rw [← List.map_cons, δ_map, ← δ_hom]; refine congrFun (congrArg δ ?_) _; ext l; cases l <;> simp [up]

def deg (k : ℤ) : AddSubgroup (AlexanderSpanierCochain X W) where
  carrier := {a | (∃ t : Set W, t.Finite ∧ ∀ s, a s ∈ t) ∧ ∀ s, (s.2.length : ℤ) ≠ k → a s = 0}
  zero_mem' := ⟨⟨{0}, by simp⟩, by simp⟩
  neg_mem' := fun ⟨⟨_, f, m⟩, z⟩ => ⟨⟨_, f.neg, by simp [m]⟩, by simpa using z⟩
  add_mem' := fun ⟨⟨_, f, m⟩, z⟩ ⟨⟨_, f', m'⟩, z'⟩ => ⟨⟨_, f.add f', fun s => add_mem_add (m s) (m' s)⟩, fun s h => by simp [z s h, z' s h]⟩

theorem deg_neg (h : a ∈ deg k) (l : k < 0) : a = 0 := funext fun s => h.2 s (by omega)

theorem deg_d : a ∈ deg k → d a ∈ deg (k + 1) := fun ⟨⟨_, f, m⟩, z⟩ => by
  obtain ⟨t, f, h⟩ := exists_finite_coboundary_values (X := X) (f.insert 0) (k + 2).toNat
  have (s : X × List X) (h : (s.2.length : ℤ) ≠ k + 1) : d a s = 0 := δ_mem ⊥ (c := up a) (l := s.1 :: s.2) fun | [], _, _ => rfl | _ :: _, _, e => z _ (by simp at e ⊢; omega)
  exact ⟨⟨_, f.insert 0, fun s => (ne_or_eq _ _).imp (this s) fun e => h (up a) (fun | [] => .inl rfl | _ :: _ => .inr (m _)) (s.1 :: s.2) (by simp; omega)⟩, this⟩

theorem deg_pull {f : Y → X} {g : W →+ W'} : a ∈ deg k → pull f g a ∈ deg k := fun ⟨⟨_, f, m⟩, z⟩ =>
  ⟨⟨_, f.image g, fun _ => ⟨_, m _, rfl⟩⟩, fun s h => by rw [pull_apply, z _ (by simpa), map_zero]⟩
theorem deg_cut : a ∈ deg k → cut S a ∈ deg k := fun ⟨⟨_, f, m⟩, z⟩ =>
  ⟨⟨_, f.insert 0, fun s => by by_cases h : s.1 ∈ S <;> simp [h, m]⟩, fun s h => by simp [z s h]⟩
theorem deg_cone : a ∈ deg (k + 1) → cone x a ∈ deg k := fun ⟨⟨_, f, m⟩, z⟩ => ⟨⟨_, f, fun _ => m _⟩, fun s h => z _ (by simpa)⟩
theorem deg_cst (h : a ∈ deg k) : (cst (a (x, [])) : AlexanderSpanierCochain Y W) ∈ deg k :=
  ⟨⟨{a (x, []), 0}, toFinite _, fun _ => ite_eq_or_eq ..⟩, fun s n => ite_eq_right_iff.2 fun e => h.2 _ (by rwa [e] at n)⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

def nearbySimplices (x : X) : Filter (X × List X) := (𝓝 x).smallSets.comap fun s => {z | z ∈ s.1 :: s.2}

theorem eventually_sims_iff {P : X × List X → Prop} : (∀ᶠ s in nearbySimplices x, P s) ↔ ∃ U ∈ 𝓝 x, ∀ s : X × List X, (∀ z ∈ s.1 :: s.2, z ∈ U) → P s :=
  ((𝓝 x).hasBasis_smallSets.comap _).eventually_iff

attribute [irreducible] nearbySimplices

theorem eventually_sims_fst_mem (h : S ∈ 𝓝 x) : ∀ᶠ s in nearbySimplices x, s.1 ∈ S := eventually_sims_iff.2 ⟨S, h, fun _ h => h _ (by simp)⟩

def loc (x : X) (H : AddSubgroup W) : AddSubgroup (AlexanderSpanierCochain X W) where
  carrier := {a | ∀ᶠ s in nearbySimplices x, a s ∈ H}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := (Eventually.and h k).mono fun _ h => add_mem h.1 h.2

theorem loc_nil (h : a ∈ loc x H) : a (x, []) ∈ H := let ⟨_, m, h⟩ := eventually_sims_iff.1 h; h _ (by simpa using mem_of_mem_nhds m)
theorem loc_cst {w} (h : w ∈ H) : cst w ∈ loc x H := Eventually.of_forall fun _ => by unfold cst; split_ifs <;> simp [h]
theorem loc_cone (h : a ∈ loc x H) : cone x a ∈ loc x H :=
  let ⟨U, m, h⟩ := eventually_sims_iff.1 h; eventually_sims_iff.2 ⟨U, m, fun _ k => h _ (List.forall_mem_cons.2 ⟨mem_of_mem_nhds m, k⟩)⟩
theorem loc_d (h : a ∈ loc x H) : d a ∈ loc x H :=
  let ⟨U, m, h⟩ := eventually_sims_iff.1 h; eventually_sims_iff.2 ⟨U, m, fun _ k => δ_mem H fun | [], _, _ => zero_mem _ | _ :: _, s, _ => h _ fun z m => k z (s m)⟩
theorem loc_cut (h : a ∈ loc x H) : cut S a ∈ loc x H := Eventually.mono h fun s m => by by_cases h : s.1 ∈ S <;> simp [h, m]
theorem cut_out (h : x ∉ closure S) : cut S a ∈ loc x H :=
  (eventually_sims_fst_mem (isClosed_closure.compl_mem_nhds h)).mono fun s h => by simp [notMem_of_notMem_closure h]
theorem cut_in (a : AlexanderSpanierCochain X W) (h : S ∈ 𝓝 x) : a - cut S a ∈ loc x H := (eventually_sims_fst_mem h).mono fun s h => by simp [h]

theorem loc_pull {f : Y → X} {g : W →+ W'} {y} (c : Tendsto f (𝓝 y) (𝓝 x)) (h : a ∈ loc x H) (le : ∀ w ∈ H, g w ∈ H') : pull f g a ∈ loc y H' :=
  let ⟨U, m, h⟩ := eventually_sims_iff.1 h; eventually_sims_iff.2 ⟨_, c m, fun _ k => le _ (h _ (by simpa using k))⟩

theorem loc_of_pull {f : Y → X} {g : W →+ W'} {y} (o : IsOpenMap f) (h : pull f g a ∈ loc y H') : ∀ᶠ s in nearbySimplices (f y), g (a s) ∈ H' := by
  obtain ⟨U, m, h⟩ := eventually_sims_iff.1 h
  refine eventually_sims_iff.2 ⟨_, o.image_mem_nhds m, fun s k => ?_⟩
  have : Nonempty Y := ⟨y⟩
  choose! ν m e using k
  have := h (ν s.1, s.2.map ν) (by simpa using m)
  rwa [pull_apply, e _ (by simp), List.map_map, List.map_congr_left (f := f ∘ ν) (g := id) fun z h => e z (by simp [h]), List.map_id] at this

theorem loc_ev {T : Type} {l : Filter T} {y : T → X} {N : T → AddSubgroup W} (dg : a ∈ deg k) (h : a ∈ loc x H) (hy : Tendsto y l (𝓝 x))
    (ev : ∀ w ∈ H, ∀ᶠ t in l, w ∈ N t) : ∀ᶠ t in l, a ∈ loc (y t) (N t) := by
  obtain ⟨⟨U, hU, k⟩, t, f, m⟩ := And.intro (eventually_sims_iff.1 h) dg.1
  filter_upwards [hy.eventually (eventually_mem_nhds_iff.2 hU), (f.inter_of_left H).eventually_all.2 fun w h => ev w h.2] with t a b
  exact eventually_sims_iff.2 ⟨U, a, fun s h => b _ ⟨m s, k s h⟩⟩

variable (X W) in
structure SubquotientSheaf where
  reg : X → AddSubgroup W
  null : X → AddSubgroup W
  le : ∀ x, null x ≤ reg x
  open_reg : ∀ x, ∀ w ∈ reg x, ∀ᶠ y in 𝓝 x, w ∈ reg y
  open_null : ∀ x, ∀ w ∈ null x, ∀ᶠ y in 𝓝 x, w ∈ null y

def Flat (f : X → Y) (S : Set X) : Prop := ∀ x, ∃ V : Set Y, ∀ᶠ z in 𝓝 x, z ∈ S ↔ f z ∈ V

theorem Flat.op {f : X → Y} {T} (h : Flat f S) (k : Flat f T) (o : Prop → Prop → Prop) : Flat f {x | o (x ∈ S) (x ∈ T)} := fun x =>
  let ⟨V, h⟩ := h x; let ⟨U, k⟩ := k x; ⟨{y | o (y ∈ V) (y ∈ U)}, (h.and k).mono fun _ h => by simp only [mem_setOf_eq, h.1, h.2]⟩

namespace SubquotientSheaf
variable (F : SubquotientSheaf X W)
abbrev R (x : X) := loc x (F.reg x)
abbrev N (x : X) := loc x (F.null x)
abbrev cx : Cx X (AlexanderSpanierCochain X W) := ⟨d, deg, F.R, F.N, cut⟩
abbrev C (k : ℤ) := SoftComplexes.chains F.cx univ k

theorem ev_R (dg : a ∈ deg k) (h : a ∈ F.R x) : ∀ᶠ y in 𝓝 x, a ∈ F.R y := loc_ev dg h tendsto_id (F.open_reg x)
theorem ev_N (dg : a ∈ deg k) (h : a ∈ F.N x) : ∀ᶠ y in 𝓝 x, a ∈ F.N y := loc_ev dg h tendsto_id (F.open_null x)
theorem N_le (h : a ∈ F.N x) : a ∈ F.R x := Eventually.mono h fun _ h => F.le x h

theorem soft : F.cx.IsSoft where
  d_d := d_d
  deg_neg _ l := eq_bot_iff.2 fun _ h => deg_neg h l
  d_deg _ _ := deg_d
  d_reg _ _ := loc_d
  d_null _ _ := loc_d
  le _ _ := F.N_le
  isOpen_reg _ _ h := isOpen_iff_eventually.2 fun _ => F.ev_R h
  isOpen_null _ _ h := isOpen_iff_eventually.2 fun _ => F.ev_N h
  cut_deg _ _ _ := deg_cut
  cut_reg _ _ _ := loc_cut
  cut_null _ _ _ := loc_cut
  cut_out _ _ _ := cut_out
  cut_compl S a := by ext s; by_cases h : s.1 ∈ S <;> simp [h]

variable [T3Space X]

theorem glue {K : Set X} (hK : IsCompact K) {P : X → AlexanderSpanierCochain X W → Prop} (un : ∀ x ∈ K, ∀ a b, P x a → (P x b ↔ a - b ∈ F.N x))
    (ex : ∀ x ∈ K, ∃ a ∈ deg k, ∀ᶠ y in 𝓝 x, P y a) : ∃ a ∈ deg k, ∀ x ∈ K, P x a := by
  refine (hK.induction_on (p := fun s => ∃ a ∈ deg k, ∀ x ∈ K, x ∈ closure s → P x a) ⟨0, by simp⟩
    (fun s t le ⟨a, m, h⟩ => ⟨a, m, fun x k c => h x k (closure_mono le c)⟩) (fun s t ⟨a, da, ha⟩ ⟨b, db, hb⟩ => ?_) fun x m => ?_).imp
    fun a h => ⟨h.1, fun x m => h.2 x m (subset_closure m)⟩
  · obtain ⟨S, o, le, dj⟩ := ((hK.inter_right (isClosed_closure (s := t))).diff (F.soft.isOpen_null k _ (sub_mem da db))).exists_isOpen_closure_subset
      ((isClosed_closure (s := s)).isOpen_compl.mem_nhdsSet.2 fun x h c => h.2 ((un x h.1.1 a b (ha x h.1.1 c)).1 (hb x h.1.1 h.1.2)))
    refine ⟨a - cut S (a - b), sub_mem da (deg_cut (sub_mem da db)), fun x m c => ?_⟩
    rcases closure_union.le c with c | c
    · exact (un x m _ _ (ha x m c)).2 (meq (cut_out (a := a - b) (dj · c)))
    refine (un x m _ _ (hb x m c)).2 (meq (neg_mem (?_ : a - b - cut S (a - b) ∈ _)))
    by_cases n : a - b ∈ F.N x
    exacts [sub_mem n (loc_cut n), cut_in _ (o.mem_nhds (le ⟨⟨m, c⟩, n⟩))]
  · obtain ⟨a, da, h⟩ := ex x m
    obtain ⟨t, n, h⟩ := (hasBasis_nhds_closure x).eventually_iff.1 h
    exact ⟨t, nhdsWithin_le_nhds n, a, da, fun _ _ c => h c⟩

variable (f : C(X, Y))

def B (k : ℤ) (x : X) : AddSubgroup (AlexanderSpanierCochain X W) := F.N x ⊔ (deg k ⊓ loc (f x) (F.reg x)).map (pull f (.id W))

variable {F f}
theorem mem_B : a ∈ F.B f k x ↔ ∃ β ∈ deg k, β ∈ loc (f x) (F.reg x) ∧ a - pull f (.id W) β ∈ F.N x := AddSubgroup.mem_sup.trans
  ⟨by rintro ⟨n, h, _, ⟨β, m, rfl⟩, rfl⟩; exact ⟨β, m.1, m.2, meq h⟩, fun ⟨β, a, b, h⟩ => ⟨_, h, _, ⟨β, ⟨a, b⟩, rfl⟩, sub_add_cancel ..⟩⟩

theorem B_null (h : a ∈ F.N x) : a ∈ F.B f k x := AddSubgroup.mem_sup_left h
theorem B_le (h : a ∈ F.B f k x) : a ∈ F.R x :=
  let ⟨_, _, r, n⟩ := mem_B.1 h; meq (add_mem (F.N_le n) (loc_pull (g := .id W) (f.continuous.tendsto x) r fun _ => id))
theorem B_d (h : a ∈ F.B f k x) : d a ∈ F.B f (k + 1) x :=
  let ⟨_, g, r, n⟩ := mem_B.1 h; mem_B.2 ⟨_, deg_d g, loc_d r, meq (loc_d n) (by rw [map_sub, d_pull])⟩

theorem B_open (dg : a ∈ deg k) : IsOpen {x | a ∈ F.B f k x} := isOpen_iff_eventually.2 fun x h =>
  let ⟨β, g, r, n⟩ := mem_B.1 h
  ((loc_ev g r (f.continuous.tendsto x) (F.open_reg x)).and (F.ev_N (sub_mem dg (deg_pull g)) n)).mono fun _ h => mem_B.2 ⟨β, g, h⟩

theorem B_cut (hS : Flat f S) (h : a ∈ F.B f k x) : cut S a ∈ F.B f k x :=
  let ⟨β, g, r, n⟩ := mem_B.1 h; let ⟨V, e⟩ := hS x
  mem_B.2 ⟨cut V β, deg_cut g, loc_cut r, ((eventually_sims_fst_mem e).and n).mono fun s ⟨(e : _ ↔ _), n⟩ => by
    by_cases h : f s.1 ∈ V
    · simpa [e, h] using n
    · simp [e, h]⟩

theorem exists_basic [LocallyCompactSpace X] (light : ∀ x, ∀ U ∈ 𝓝 x, ∃ S ∈ 𝓝 x, closure S ⊆ U ∧ Flat f S) {V : Set X} (hV : IsClosed V)
    (hb : b ∈ F.C k) (h : ∀ x ∈ V, d b ∈ F.B f (k + 1) x) : ∃ c ∈ F.C (k - 1), ∀ x ∈ V, b - d c ∈ F.B f k x := by
  induction k using Int.strongRec (m := 0) generalizing V b with
  | lt k l => exact ⟨0, by simp [deg_neg hb.1 l]⟩
  | ge k _ ih =>
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by ring⟩
  rw [add_sub_cancel_right]
  let P (s : Set X) := ∃ c ∈ F.C k, ∀ x ∈ closure s, b - d c ∈ F.B f (k + 1) x
  have mv s t : P s → P t → P (s ∪ t) := fun ⟨c, m, hs⟩ ⟨c', m', ht⟩ => by
    obtain ⟨e, me, he⟩ := ih k (by omega) (V := closure s ∩ closure t) (isClosed_closure.inter isClosed_closure) (sub_mem m m')
      fun x h => meq (sub_mem (ht x h.2) (hs x h.1))
    have mβ : c - c' - d e ∈ F.C k := sub_mem (sub_mem m m') (SoftComplexes.closed_d F.soft me).1
    have dβ : d (c - c' - d e) = d c - d c' := by simp
    generalize c - c' - d e = β at he mβ dβ
    obtain ⟨S, le, dj, fl⟩ := (((SoftComplexes.supp F.soft mβ).inter_right (isClosed_closure (s := t))).diff (B_open (F := F) (f := f) mβ.1)).induction_on
      (p := fun K => ∃ S, K ⊆ interior S ∧ closure S ⊆ (closure s)ᶜ ∧ Flat f S) ⟨∅, by simp, by simp, fun _ => ⟨∅, by simp⟩⟩
      (fun _ _ l ⟨S, a, b⟩ => ⟨S, l.trans a, b⟩) (fun _ _ ⟨S, a, b, c⟩ ⟨T, a', b', c'⟩ =>
        ⟨S ∪ T, (union_subset_union a a').trans subset_interior_union, by simp [b, b'], c.op c' Or⟩) fun x h =>
      let ⟨S, n, h⟩ := light x _ (isClosed_closure.compl_mem_nhds fun c => h.2 (he x ⟨c, h.1.2⟩))
      ⟨_, nhdsWithin_le_nhds (interior_mem_nhds.2 n), S, subset_rfl, h⟩
    refine ⟨c - cut S β, sub_mem m (SoftComplexes.chain_cut F.soft mβ), fun x c => ?_⟩
    rcases closure_union.le c with c | c
    · exact meq (add_mem (hs x c) (B_d (B_null (cut_out (a := β) (dj · c)))))
    refine meq (sub_mem (ht x c) (B_d (a := β - cut S β) ?_)) (by simp only [map_sub, dβ]; abel)
    by_cases n : β ∈ F.B f k x
    exacts [sub_mem n (B_cut fl n), B_null (cut_in _ (mem_interior_iff_mem_nhds.1 (le ⟨⟨⟨trivial, mt B_null n⟩, c⟩, n⟩)))]
  obtain ⟨K, hK, le⟩ := exists_compact_superset (SoftComplexes.supp F.soft hb)
  refine (mv _ Kᶜ ((hK.inter_right hV).induction_on (p := P) ⟨0, by simp⟩ (fun s t le ⟨a, m, h⟩ => ⟨a, m, fun x c => h x (closure_mono le c)⟩) mv
    fun x m => ?_) ⟨0, zero_mem _, fun x c => meq (B_null (a := b) (by_contra fun n => closure_compl.le c (le ⟨trivial, n⟩)))⟩).imp
    fun c h => ⟨h.1, fun x m => h.2 x (subset_closure ((em _).imp_left (⟨·, m⟩)))⟩
  obtain ⟨c, mc, e⟩ := SoftComplexes.lift F.soft (Z := univ) (fun x _ => by simpa using exists_compact_mem_nhds x) (subset_univ {x}) (a := cone x b)
    ⟨deg_cone hb.1, forall_eq.2 (loc_cone (hb.2 x trivial)), {x}, by simp [Cx.NullOn]⟩
  obtain ⟨β, g, r, n⟩ := mem_B.1 (h x m.2)
  have : b - d c ∈ F.B f (k + 1) x := mem_B.2 ⟨cst (b (x, [])) + cone (f x) β, add_mem (deg_cst hb.1) (deg_cone g),
    add_mem (loc_cst (loc_nil (hb.2 x trivial))) (loc_cone r), meq (add_mem (loc_cone n) (loc_d (e x rfl))) (by
      show cone x (d b) - pull f (.id W) (cone (f x) β) + _ = _
      rw [cone_d, map_add, map_sub, show pull f (.id W) (cst (b (x, []))) = cst (b (x, [])) by ext; simp [cst]]; abel)⟩
  obtain ⟨t, n, h⟩ := (hasBasis_nhds_closure x).mem_iff.1 ((B_open (sub_mem hb.1 (deg_d mc.1))).mem_nhds this)
  exact ⟨t, nhdsWithin_le_nhds n, c, mc, h⟩

end SubquotientSheaf
end ArtinSoluble.L.BerkovichSpaces.Tr
