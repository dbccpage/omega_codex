import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Boundedness.FarrellOrderP
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Bd
open Ch
open ArtinSoluble.Z.K hiding cob
variable {p : ℕ} [hp : Fact p.Prime] {Γ I L Z X : Type} [Group Γ] [MulAction Γ I] [AddCommGroup L] [DistribMulAction Γ L] [TopologicalSpace Z]
  [MulAction Γ Z] [MulAction Γ X] {δ : Γ →* Multiplicative (ZMod p)} (C : Cut Γ L Z) {𝒰 𝒱 : List I → Set Z} {b n : ℕ} {P : Set (Set Z)}

variable (Γ) in
structure Supp (𝒰 : List I → Set Z) : Prop where
  clopen : ∀ {s}, s ≠ [] → IsClopen (𝒰 s)
  anti : ∀ {t s}, t ≠ [] → t ⊆ s → 𝒰 s ⊆ 𝒰 t
  eqv : ∀ (γ : Γ) {s}, s ≠ [] → 𝒰 (s.map (γ • ·)) = γ • 𝒰 s

def Good (𝒰 : List I → Set Z) (n : ℕ) : Prop := EquivariantCochainsExactAt (⊤ : Subgroup Γ) (fun _ => ⊤) (fun s => (C.cut (𝒰 s)).ker) n

structure IsProd (P : Set (Set Z)) : Prop where
  glue : ∀ f : Set Z → L, ∃ x, ∀ W ∈ P, C.cut W x = C.cut W (f W)
  ext : ∀ x y, (∀ W ∈ P, C.cut W x = C.cut W y) → x = y

variable (I δ) in
structure Tile (P : Set (Set Z)) (b : ℕ) : Prop where
  countable : Countable Γ
  cont : ContinuousConstSMul Γ Z
  sep : TotallySeparatedSpace Z
  free : ∀ γ (i : I), δ γ = 1 → γ • i = i → γ = 1
  compact : ∀ W ∈ P, IsCompact W
  clopen : ∀ W ∈ P, IsClopen W
  part : ∀ z, ∃! W, W ∈ P ∧ z ∈ W
  smul : ∀ γ : Γ, ∀ W ∈ P, γ • W ∈ P
  dim : ∀ W ∈ P, HasHomologicalDimensionLE (MulAction.stabilizer Γ W) b

variable {C}

theorem Supp.cob (h : Supp Γ 𝒰) {e e' : List I → L} {s : List I} {x} (l : s.length = n + 2)
    (k : ∀ t, t ≠ [] → t.length = n + 1 → C.cut (𝒰 t) (e t - e' t) = 0) (z : C.cut (𝒰 s) (x - cob e s) = 0) : C.cut (𝒰 s) (x - cob e' s) = 0 := by
  rw [← sub_add_sub_cancel x (Ch.cob e s), map_add, z, zero_add, ← cob_sub]
  refine cob_mem (S := (C.cut (𝒰 s)).ker) fun t le m => ?_
  have ne : t ≠ [] := by rintro rfl; simp [l] at m
  exact C.zero_of_subset (h.clopen (List.ne_nil_of_length_eq_add_one l)) (h.clopen ne) (h.anti ne le) (k t ne (by omega))

theorem Good.union (u : Supp Γ 𝒰) (v : Supp Γ 𝒱) (a : Good C 𝒰 (n + 1)) (b : Good C 𝒱 (n + 1)) (i : Good C (fun s => 𝒰 s ∩ 𝒱 s) n) :
    Good C (fun s => 𝒰 s ∪ 𝒱 s) (n + 1) := by
  intro c hc cl
  have U {s : List I} {k} (l : s.length = k + 1) := u.clopen (List.ne_nil_of_length_eq_add_one l)
  have V {s : List I} {k} (l : s.length = k + 1) := v.clopen (List.ne_nil_of_length_eq_add_one l)
  obtain ⟨e, he, s₁⟩ := a c hc fun s l => C.zero_of_subset (U l) ((U l).union (V l)) (by simp) (cl s l)
  obtain ⟨e', he', s₂⟩ := b c hc fun s l => C.zero_of_subset (V l) ((U l).union (V l)) (by simp) (cl s l)
  obtain ⟨f, hf, s₃⟩ := i (fun s => e s - e' s) ⟨by simp, fun γ m s n => by rw [he.eqv γ m s n, he'.eqv γ m s n, smul_sub]⟩ fun s l => by
    rw [cob_sub, ← sub_sub_sub_cancel_left _ _ (c s)]
    exact sub_mem (C.zero_of_subset ((U l).inter (V l)) (V l) (by simp) (s₂ s l)) (C.zero_of_subset ((U l).inter (V l)) (U l) (by simp) (s₁ s l))
  refine ⟨fun s => e' s + cob' f s + C.cut (𝒰 s) (e s - e' s - cob' f s), ⟨by simp, fun γ m s n => ?_⟩, fun s l => ?_⟩
  · simp only [he.eqv γ m s n, he'.eqv γ m s n, cob'_mv (hf.eqv γ m), u.eqv γ n, smul_add, smul_sub, C.smul (u.clopen n)]
  have (x) (a : C.cut (𝒰 s) x = 0) (b : C.cut (𝒱 s) x = 0) : C.cut (𝒰 s ∪ 𝒱 s) x = 0 := by
    rw [← Set.union_diff_self, C.union (U l) ((V l).diff (U l)) Set.disjoint_sdiff_right, a, C.zero_of_subset ((V l).diff (U l)) (V l) (fun _ m => m.1) b, add_zero]
  refine this _ (u.cob l (fun t _ l => ?_) (s₁ s l)) (v.cob (e := fun s => e' s + cob' f s) l (fun t _ l => ?_) ?_)
  · simp only [map_sub, map_add, C.inter (U l) (U l), Set.inter_self]; abel
  · rw [sub_add_cancel_left, map_neg, C.inter (V l) (U l), Set.inter_comm, cob'_eq (by omega), neg_eq_zero]; exact s₃ t l
  · rw [cob_add, cob_cob' (by omega), add_zero]; exact s₂ s l

def lab (f : I → X) (U : X → Set Z) (s : List I) : Set Z := {z | ∃ x, (∀ v ∈ s, f v = x) ∧ z ∈ U x}

variable (Γ) in
structure IsEquivariantClopenFamily (f : I → X) (U : X → Set Z) : Prop where
  act : ∀ (γ : Γ) v, f (γ • v) = γ • f v
  clopen : ∀ x, IsClopen (U x)
  eqv : ∀ (γ : Γ) x, U (γ • x) = γ • U x

variable {f : I → X} {U : X → Set Z}

theorem label_cons (v s) : lab f U (v :: s) = if ∀ w ∈ s, f w = f v then U (f v) else ∅ := by ext; simp [lab, and_assoc]

theorem IsEquivariantClopenFamily.supp (h : IsEquivariantClopenFamily Γ f U) : Supp Γ (lab f U) where
  clopen := by rintro (_ | _) n; simp at n; rw [label_cons]; split_ifs; exacts [h.clopen _, isClopen_empty]
  anti _ le _ := fun ⟨x, a, b⟩ => ⟨x, fun v m => a v (le m), b⟩
  eqv γ := by rintro (_ | _) <;> simp [label_cons, h.act, h.eqv]

theorem IsEquivariantClopenFamily.good (h : IsEquivariantClopenFamily Γ f U) (T : Tile I δ P b) (pr : IsProd C P) (char : ∀ x : L, p • x = 0)
    (neat : ∀ (γ : Γ) v, γ ^ p = 1 → γ • f v = f v → ∀ z ∈ U (f v), γ • z = z → ∃ i, f i = f v ∧ γ • i = i) (le : b + 3 ≤ n) : Good C (lab f U) n := by
  intro c hc cl
  have := T.countable; have := T.cont; have := T.sep
  obtain ⟨e, eqv, -, sol⟩ := shapiro (X := X × Set Z) (n := n) ⊤ hc.eqv (fun _ _ _ => True)
    (fun x s y => x.2 ∈ P → (∀ v ∈ s, f v = x.1) → C.cut (U x.1 ∩ x.2) y = 0) (by simp) (fun γ x s y k m a => by
      have m : x.2 ∈ P := by simpa using T.smul γ⁻¹ _ m
      rw [Prod.smul_fst, Prod.smul_snd, h.eqv, ← Set.smul_set_inter, ← C.smul ((h.clopen _).inter (T.clopen _ m)), k m (by simpa [h.act] using a), smul_zero]) (by
    rintro ⟨x, W⟩
    obtain ⟨m, v, rfl⟩ | k := em (W ∈ P ∧ ∃ v, f v = x); swap
    · exact ⟨0, by simp, by simp, fun s l m a => (k ⟨m, (List.exists_mem_of_length_eq_add_one l).imp a⟩).elim⟩
    let H := MulAction.stabilizer Γ (f v) ⊓ MulAction.stabilizer Γ W
    let J : SubMulAction H I := ⟨{i | f i = f v}, fun γ i (e : _ = _) => (h.act γ i).trans (e ▸ γ.2.1)⟩
    let C' : Cut H L Z := ⟨C.cut, C.inter, C.union, fun u γ => C.smul u γ⟩
    have : ContinuousConstSMul H Z := ⟨fun γ => continuous_const_smul γ.1⟩
    have o := (h.clopen (f v)).inter (T.clopen _ m)
    have st (γ : H) : γ.1 • (U (f v) ∩ W) = U (f v) ∩ W := by
      rw [Set.smul_set_inter, ← h.eqv]; exact congrArg₂ (U · ∩ ·) γ.2.1 γ.2.2
    have mv (γ : H) (t : List J) : (t.map (γ • ·)).map Subtype.val = (t.map Subtype.val).map (γ.1 • ·) := by rw [List.map_map, List.map_map]; rfl
    have core : Core J (δ.comp H.subtype) (U (f v) ∩ W) := ⟨fun γ i a b => Subtype.ext (T.free γ i a (congrArg Subtype.val b)),
      (T.compact _ m).inter_left (h.clopen _).1, o, fun γ z m => (st γ).le ⟨z, m, rfl⟩, fun γ e z m k =>
        let ⟨i, a, b⟩ := neat γ v (congrArg Subtype.val e) γ.2.1 z m.1 k; ⟨⟨i, a⟩, Subtype.ext b⟩⟩
    obtain ⟨e, he, sol⟩ := core.ex C' ((T.dim W m).of_injective _ (Subgroup.inclusion_injective inf_le_right)) char le
      (fun t => C.cut (U (f v) ∩ W) (c (t.map Subtype.val)))
      ⟨fun _ _ => C'.cut_mem o le_rfl, fun γ _ t ne => by rw [Subgroup.smul_def, C.smul o, st, mv, hc.eqv _ trivial _ (mt List.map_eq_nil_iff.1 ne)]⟩ fun t l => by
        rw [← map_cob, ← cob_map]
        have l := (List.length_map Subtype.val).trans l
        exact C.zero_of_subset o (h.supp.clopen (List.ne_nil_of_length_eq_add_one l)) (fun z m => ⟨_, List.forall_mem_map.2 fun i _ => i.2, m.1⟩) (cl _ l)
    let r (i : I) : Option J := if k : i ∈ J then some ⟨i, k⟩ else none
    refine ⟨fun s => if s.filterMap r = [] then 0 else e (s.filterMap r), fun γ _ k s _ => ?_, by simp, fun s l _ a => ?_⟩
    · obtain ⟨γ, rfl⟩ : ∃ g : H, g.1 = γ := ⟨⟨γ, Prod.ext_iff.1 k⟩, rfl⟩
      have : (s.map (γ.1 • ·)).filterMap r = (s.filterMap r).map (γ • ·) := by
        rw [List.filterMap_map, List.map_filterMap]
        refine List.filterMap_congr fun i _ => ?_
        have : γ.1 • i ∈ J ↔ i ∈ J := J.smul_mem_iff' γ
        by_cases k : i ∈ J <;> simp [r, this, k, Subgroup.smul_def]
      simp only [this, List.map_eq_nil_iff]
      split_ifs with k; exacts [by simp, he.eqv γ trivial _ k]
    · obtain ⟨t, rfl⟩ : ∃ t : List J, t.map Subtype.val = s := CanLift.prf s a
      have ret (t : List J) : (t.map Subtype.val).filterMap r = t := by
        rw [List.filterMap_map, show r ∘ Subtype.val = some from funext fun i => dif_pos i.2, List.filterMap_some]
      rw [List.length_map] at l
      rw [map_sub, cob_map, map_cob, cob_congr (c' := e)]
      · exact sol t l
      intro u _ k
      have ne : u ≠ [] := by rintro rfl; simp [l] at k
      rw [ret, if_neg ne]; exact C'.cut_eq o (he.mem u ne))
  choose E hE using fun x s => pr.glue fun W => e (x, W) s
  refine ⟨fun s => s.head?.elim 0 fun v => E (f v) s, ⟨by simp, ?_⟩, ?_⟩
  · rintro γ - (_ | ⟨v, s⟩) ne
    · simp
    refine pr.ext _ _ fun W m => ?_
    obtain ⟨W, rfl⟩ := MulAction.surjective γ W
    have m' : W ∈ P := by simpa using T.smul γ⁻¹ _ m
    show C.cut _ (E _ _) = C.cut (γ • W) (γ • E _ _)
    rw [hE _ _ _ m, ← C.smul (T.clopen _ m'), hE _ _ _ m', C.smul (T.clopen _ m'), ← eqv γ trivial _ _ ne, h.act]; rfl
  rintro (_ | ⟨v, s⟩) l
  · simp at l
  rw [AddMonoidHom.mem_ker, label_cons]
  split_ifs with k; swap
  · exact C.empty
  replace k : ∀ w ∈ v :: s, f w = f v := by simpa
  refine pr.ext _ _ fun W m => ?_
  have := sol (f v, W) _ l m k
  rw [map_zero, C.inter (T.clopen _ m) (h.clopen _), Set.inter_comm]
  refine Eq.trans ?_ this
  rw [map_sub, map_sub, map_cob, map_cob]
  refine congrArg _ (cob_congr ?_)
  rintro (_ | ⟨w, t⟩) le l'
  · simp [← l'] at l
  simp [← C.inter (h.clopen _) (T.clopen _ m), hE _ _ _ m, k w (le (by simp))]

theorem Supp.iUnion {J : Type} (F : Finset J) {𝒰 : J → List I → Set Z} (h : ∀ j, Supp Γ (𝒰 j)) : Supp Γ fun s => ⋃ j ∈ F, 𝒰 j s :=
  ⟨fun n => isClopen_biUnion_finset fun j _ => (h j).clopen n, fun n le => Set.iUnion₂_mono fun j _ => (h j).anti n le,
    fun γ _ n => by simp only [Set.smul_set_iUnion, fun j => (h j).eqv γ n]⟩

variable (p Γ) in
def Simple (𝒰 : List I → Set Z) : Prop := ∃ (X : Type) (_ : MulAction Γ X) (f : I → X) (U : _), IsEquivariantClopenFamily Γ f U ∧ 𝒰 = lab f U ∧
  ∀ (γ : Γ) x, γ ^ p = 1 → γ • x = x → ∀ z ∈ U x, γ • z = z → ∀ i : I, γ • i = i

theorem Simple.supp : Simple p Γ 𝒰 → Supp Γ 𝒰 := fun ⟨_, _, _, _, h, e, _⟩ => e ▸ h.supp

theorem Simple.inter : Simple p Γ 𝒰 → Simple p Γ 𝒱 → Simple p Γ fun s => 𝒰 s ∩ 𝒱 s := by
  rintro ⟨X, _, f, U, h, rfl, neat⟩ ⟨X', _, f', U', h', rfl, -⟩
  refine ⟨X × X', inferInstance, fun i => (f i, f' i), fun x => U x.1 ∩ U' x.2, ⟨by simp [h.act, h'.act], fun _ => (h.clopen _).inter (h'.clopen _),
    by simp [h.eqv, h'.eqv, Set.smul_set_inter]⟩, ?_, fun γ x o e z m => neat γ _ o (congrArg Prod.fst e) z m.1⟩
  ext s z; simp [lab]; grind

theorem Tile.good_iUnion (T : Tile I δ P b) (pr : IsProd C P) (char : ∀ x : L, p • x = 0) {J : Type} (F : Finset J) (𝒰 : J → List I → Set Z)
    (h : ∀ j, Simple p Γ (𝒰 j)) (le : b + 3 + F.card ≤ n) : Good C (fun s => ⋃ j ∈ F, 𝒰 j s) n := by
  induction F using Finset.induction generalizing 𝒰 n with
  | empty => exact fun c hc _ => ⟨c, hc, by simp⟩
  | insert j F nm ih =>
    rw [Finset.card_insert_of_notMem nm] at le
    obtain _ | n := n
    · omega
    simp only [Finset.set_biUnion_insert]
    refine .union (h j).supp (.iUnion F fun j => (h j).supp) ?_ (ih 𝒰 h (by omega)) ?_
    · obtain ⟨X, _, f, U, h, e, neat⟩ := h j
      exact e ▸ h.good T pr char (fun γ v o e z m k => ⟨v, rfl, neat γ _ o e z m k v⟩) (by omega)
    · simp only [Set.inter_iUnion]
      exact ih (fun i s => 𝒰 j s ∩ 𝒰 i s) (fun i => (h j).inter (h i)) (by omega)

variable (p Γ P) in
structure Thin (𝒰 : List I → Set Z) (b : ℕ) : Prop extends Supp Γ 𝒰 where
  good : ∀ (L : Type) [AddCommGroup L] [DistribMulAction Γ L] (C : Cut Γ L Z), IsProd C P → (∀ x : L, p • x = 0) → ∀ n ≥ b, Good C 𝒰 n

theorem Tile.thin_univ (T : Tile I δ P b) (neat : ∀ γ : Γ, γ ^ p = 1 → ∀ z : Z, γ • z = z → ∃ i : I, γ • i = i) (r : ℕ) :
    Thin p Γ P (fun _ : List I => Set.univ) (b + 3 + r) := by
  have h : IsEquivariantClopenFamily Γ (fun _ : I => ()) fun _ => (.univ : Set Z) := ⟨fun _ _ => rfl, fun _ => isClopen_univ, by simp⟩
  convert (⟨h.supp, fun L _ _ C pr char n le => h.good T pr char (fun γ _ o _ z _ e => by simpa using neat γ o z e) (by omega)⟩ : Thin p Γ P _ (b + 3 + r))
  simp [lab]

theorem Tile.thin_cover (T : Tile I δ P b) {r} (fl : I → Set X) (c : X → Fin r) (inj : ∀ v, (fl v).InjOn c) (inv : ∀ (γ : Γ) x, c (γ • x) = c x)
    (act : ∀ (γ : Γ) v, fl (γ • v) = γ • fl v) (cl : ∀ x, IsClopen (U x)) (eqv : ∀ (γ : Γ) x, U (γ • x) = γ • U x)
    (neat : ∀ (γ : Γ) x, γ ^ p = 1 → γ • x = x → ∀ z ∈ U x, γ • z = z → ∀ i : I, γ • i = i) :
    ∃ 𝒰, Thin p Γ P 𝒰 (b + 3 + r) ∧ ∀ s, s ≠ [] → ∀ z, z ∈ 𝒰 s ↔ ∃ x, (∀ v ∈ s, x ∈ fl v) ∧ z ∈ U x := by
  have h (j) : Simple p Γ (lab (fun v => {x ∈ fl v | c x = j}) fun A => {z | ∃ x, A = {x} ∧ z ∈ U x}) := by
    refine ⟨_, inferInstance, _, _, ⟨fun γ v => ?_, fun A => ?_, fun γ A => ?_⟩, rfl, ?_⟩
    · ext; simp [act, Set.mem_smul_set_iff_inv_smul_mem, inv]
    · obtain ⟨x, rfl⟩ | k := em (∃ x, A = {x})
      · simpa using cl x
      · simpa [not_exists.1 k] using isClopen_empty
    · ext z
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_setOf, (MulAction.surjective γ).exists]
      simp only [← Set.smul_set_singleton, smul_left_cancel_iff, eqv, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_setOf]
    · rintro γ _ o e z ⟨x, rfl, m⟩; exact neat γ x o (by simpa using e) z m
  refine ⟨_, ⟨.iUnion .univ fun j => (h j).supp, fun L _ _ C pr char n le => T.good_iUnion pr char _ _ h (by simpa)⟩, fun s _ z => ?_⟩
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨j, -, _, a, x, rfl, m⟩; exact ⟨x, fun v k => ((a v k).ge rfl).1, m⟩
  · exact fun ⟨x, a, m⟩ => ⟨c x, by simp, _, fun v k => Set.eq_singleton_iff_unique_mem.2 ⟨⟨a v k, rfl⟩, fun y e => inj v e.1 (a v k) e.2⟩, x, rfl, m⟩

end ArtinAllFields.SphereSpectrum.SmithTheory.Bd
