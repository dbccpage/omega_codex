import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LatticeTower

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Set Orders Classical
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K Φ Arr B J I E : Type} [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} {Q : Set Site} {m k : ℕ}

theorem odd_even : Disjoint (range odd) (range even) := disjoint_range_iff.2 (by simp)

theorem onEven_eq (g) {t} (m : t ∈ range odd) : onEven g t = t := by obtain ⟨t, rfl⟩ := m; simp

theorem move_congr {x : Φ} {T} {J J' : Site ↪ Site} (l : Lies T x) (e : EqOn J J' T) : move J x = move J' x := by
  obtain ⟨T, sub, c, l⟩ := l.exists_countable
  obtain ⟨g, h⟩ := Site.exists_extend c J.injective.injOn
  rw [move_eq J l h, move_eq J' l fun t i => (h t i).trans (e (sub i))]

theorem move_move (J J' : Site ↪ Site) (x : Φ) : move J' (move J x) = move (J.trans J') x := by
  obtain ⟨T, -, c, l⟩ := (Nominal.lies x).exists_countable
  obtain ⟨⟨g, h⟩, g', k⟩ := And.intro (Site.exists_extend c J.injective.injOn) (Site.exists_extend (c.image J) J'.injective.injOn)
  rw [move_eq J' (lies_move J l) k, move_eq J l h, ← mul_smul, move_eq (g := g' * g) _ l fun t i => (congrArg g' (h t i)).trans (k _ ⟨t, i, rfl⟩)]

theorem smul_eq_move (g : 𝔖) (x : Φ) : g • x = move (g : Site ≃ Site).toEmbedding x := (move_eq _ (Nominal.lies x) fun _ _ => rfl).symm

theorem exists_half {J : Site ↪ Site} (a : MapsTo J (range even) (range even)) : ∃ j : Site ↪ Site, ∀ t, even (j t) = J (even t) := by
  choose j e using fun t => a (mem_range_self t)
  exact ⟨⟨j, fun s t h => even.injective (J.injective (by rw [← e, ← e, h]))⟩, e⟩

inductive Block | copy (m : ℕ) | constants | extra | spare
  deriving Countable

variable (Q) in
structure Blocks where
  of : Block → Site ↪ Site
  apart {a b : Block} {s t : Site} : of a s = of b t → a = b
  off (a : Block) (t : Site) : of a t ∉ Q
  even (a : Block) : MapsTo (of a) (range even) (range even)
  odd (a : Block) : MapsTo (of a) (range odd) (range odd)

theorem nonempty_blocks (c : Q.Countable) : Nonempty (Blocks Q) := by
  obtain ⟨f⟩ : Nonempty (Block × Site ↪ ↥(even ⁻¹' Q ∪ odd ⁻¹' Q)ᶜ) := (Cardinal.le_def ..).1 <| by
    have big : Cardinal.aleph0 < .mk Site := not_le.1 fun h => sites_large (by have := Cardinal.mk_le_aleph0_iff.1 h; exact countable_univ)
    have := Cardinal.infinite_iff.2 big.le
    rw [Cardinal.mk_compl_of_infinite _ (((c.preimage even.injective).union (c.preimage odd.injective)).le_aleph0.trans_lt big), ← Cardinal.mul_def]
    exact (mul_le_mul_left (Cardinal.mk_le_aleph0.trans big.le) _).trans (Cardinal.mul_eq_self big.le).le
  let g (a t) := if t ∈ range even then even (f (a, t)) else odd (f (a, t))
  have inj {a b s t} (e : g a s = g b t) : (a, s) = (b, t) := f.injective <| Subtype.ext <| by
    simp only [g] at e
    split_ifs at e
    exacts [even.injective e, (odd_even.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩ e.symm).elim, (odd_even.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩ e).elim, odd.injective e]
  refine ⟨fun a => ⟨g a, fun _ _ e => congr(($(inj e)).2)⟩, fun e => congr(($(inj e)).1), fun a t i => (f (a, t)).2 ?_, fun a t i => ⟨_, (ite_eq_left i).symm⟩,
    fun a t i => ⟨_, (ite_eq_right (odd_even.notMem_of_mem_left i)).symm⟩⟩
  change ite .. ∈ Q at i
  split_ifs at i
  exacts [.inl i, .inr i]

namespace Blocks

variable (b : Blocks Q) {x : Φ}

theorem disjoint {a c} (h : a ≠ c) : Disjoint (range (b.of a)) (range (b.of c)) := disjoint_range_iff.2 fun _ _ e => h (b.apart e)
theorem aside (a) : Disjoint Q (range (b.of a)) := disjoint_right.2 (forall_mem_range.2 (b.off a))

def fixing (F : Set Site) (a) (h : Disjoint F (range (b.of a))) : Site ↪ Site := ⟨fun t => if t ∈ F then t else b.of a t, fun s t e => by
  dsimp only at e
  split_ifs at e
  exacts [e, (h.ne_of_mem ‹_› ⟨_, rfl⟩ e).elim, (h.ne_of_mem ‹_› ⟨_, rfl⟩ e.symm).elim, (b.of a).injective e]⟩

def copy (m : ℕ) : Site ↪ Site := b.fixing Q (.copy m) (b.aside _)

theorem lies_copy (h : Lies Qᶜ x) : Lies (range (b.of (.copy m))) (move (b.copy m) x) := (lies_move _ h).mono (image_subset_iff.2 fun t i => ⟨t, (ite_eq_right i).symm⟩)

theorem range_copy : range (b.copy m) ⊆ Q ∪ range (b.of (.copy m)) := range_subset_iff.2 fun t => ite_mem.2 ⟨.inl, fun _ => .inr ⟨t, rfl⟩⟩

end Blocks

variable (K Φ Arr J I E) in
inductive Name
  | arr (m : ℕ) (a : Arr)
  | own (g : Gen K J ℕ (Fin 3 × I))
  | shared (m : ℕ) (b : Fin 3) (e : E)
  | ring (s : Finset ℕ) (x : Φ)

def layout (part : Fin 3 → Option B) : Layout (Name K Φ Arr J I E) Arr B where
  arr := .arr
  tag m
    | .arr j _ => if j = m then 0 else 1
    | .own (.inr (.inr (j, b, _))) | .shared j b _ => if j = m then (part b).elim 0 .of else 1
    | .ring s _ => if m ∈ s then 0 else 1
    | _ => 1
  tag_arrow _ _ _ := rfl

@[simp] theorem elim_ne_one (b : Option B) : b.elim 0 FreeRing.of ≠ 1 := fun e => by cases b <;> simpa using congr(FreeRing.lift (R := ℤ) 0 $e)

instance instNontrivialFreeRing_gaussianModel : Nontrivial (FreeRing B) := ⟨_, _, elim_ne_one none⟩

variable (Arr I E Λ Q) in
structure Letters where
  S : Set Site
  ring : Subring Φ
  isRing : Λ.IsRing S ring
  const (a : K) : ev (emb K Φ a) ∈ ring
  arrow : Arr → Φ
  central (a : Arr) : arrow a ∈ ring ∨ (∃ c, arrow a ∈ Λ.sec c) ∧ Lies ∅ (arrow a)
  J : Site ↪ Site
  fix : ∀ t ∈ S, J t = t
  keeps : MapsTo J (range even) (range even)
  aside : Disjoint Q (range J)
  subset : Q ⊆ range even
  letter : I ⊕ E → ring
  comm (i : I ⊕ E) (a : Arr) : Commute (letter i : Φ) (move J (arrow a))
  own (i : I) : Lies Qᶜ (letter (.inl i) : Φ)

theorem _root_.FormsAsCovers.Summit.Far.Degrees.IsRing.exists_eq {S A x} (h : Λ.IsRing S A) (m : x ∈ A) {J J' : Site ↪ Site} (same : EqOn J J' S) (a : MapsTo J (range even) (range even))
    (b : ∀ t, J' (even t) = even t) : ∃ y ∈ A, move J' y = move J x := by
  obtain ⟨T, sub, c, l⟩ := (h.lies m).exists_countable
  obtain ⟨j, e⟩ := exists_half a
  obtain ⟨g, k⟩ := Site.exists_extend (c.preimage even.injective) j.injective.injOn
  refine ⟨_, h.copy g m, ?_⟩
  rw [smul_eq_move, move_move]
  refine move_congr l fun t i => ?_
  obtain s | ⟨t, rfl⟩ := sub i
  · exact (congrArg J' (onEven_eq g (h.subset s))).trans (same s).symm
  · exact (congrArg J' (by simp : onEven g (even t) = even (g t))).trans ((b _).trans ((congrArg even (k t i)).trans (e t)))

namespace Letters

variable (F : Letters Arr I E Λ Q) (b : Blocks Q)

def onOdd (m : ℕ) : Site ↪ Site := ⟨fun t => if t ∈ range odd then b.of (.copy m) t else t, fun s t e => by
  dsimp only at e
  split_ifs at e with p q q
  exacts [(b.of _).injective e, (q (e ▸ b.odd _ p)).elim, (p (e ▸ b.odd _ q)).elim, e]⟩

def rings (m : ℕ) : Subring Φ := F.ring.map (moveHom (onOdd b m))
def sites (m : ℕ) : Set Site := b.of (.copy m) '' F.S

theorem onOdd_even (t) : onOdd b m (even t) = even t := ite_eq_right (odd_even.notMem_of_mem_right ⟨t, rfl⟩)

theorem isRing_rings (m) : Λ.IsRing (F.sites b m) (F.rings b m) where
  countable := F.isRing.countable.image _
  subset := ((b.odd _).mono_left F.isRing.subset).image_subset
  lies := by
    rintro _ ⟨x, i, rfl⟩
    refine (lies_move _ (F.isRing.lies i)).mono (image_subset_iff.2 ?_)
    rintro t (i | ⟨t, rfl⟩)
    exacts [.inl ⟨t, i, (ite_eq_left (F.isRing.subset i)).symm⟩, .inr ⟨t, (onOdd_even b t).symm⟩]
  copy g := by
    rintro _ ⟨x, i, rfl⟩
    rw [smul_eq_move, moveHom_apply, move_move]
    refine (F.isRing.exists_eq i (fun t i => ?_) (by
      rintro _ ⟨t, rfl⟩; exact ⟨g t, .symm ((congrArg (onEven g) (onOdd_even b t)).trans (by simp : onEven g (even t) = even (g t)))⟩) (onOdd_even b))
    exact onEven_eq g (mem_of_eq_of_mem (ite_eq_left (F.isRing.subset i)) (b.odd _ (F.isRing.subset i)))
  tame e p := (F.isRing.tame e p).imp fun c h _ _ _ _ _ G φ Z => by
    refine (G.mono_left (times_le.2 ?_)).trans ((h G (φ.comp (moveHom (onOdd b m))) Z).trans (mul_le_mul' le_rfl (G.mono_left (times_le.2 fun _ i _ => ?_))))
    · rintro _ ⟨x, i, rfl⟩ v; exact mem_times (φ := φ.comp (moveHom (onOdd b m))) i
    · exact mem_times (φ := φ) (Λ.copy _ i)

theorem copy_eq {t} (i : t ∈ F.S) : b.copy m t = b.of (.copy m) t := ite_eq_right fun q => odd_even.notMem_of_mem_left (F.isRing.subset i) (F.subset q)

theorem copy_mem {x} (i : x ∈ F.ring) : move (b.copy m) x ∈ F.rings b m := F.isRing.exists_eq i (fun _ i => (F.copy_eq b i).trans (ite_eq_left (F.isRing.subset i)).symm)
  (fun _ i => ite_mem.2 ⟨fun _ => i, fun _ => b.even _ i⟩) (onOdd_even b)

theorem move_mem {x} (i : x ∈ F.ring) : move F.J x ∈ F.ring :=
  let ⟨y, m, e⟩ := F.isRing.exists_eq i (J' := .refl _) F.fix F.keeps fun _ => rfl; e ▸ (move_eq_self (.refl _) (Nominal.lies y) fun _ _ => rfl).symm ▸ m

def value : Name K Φ Arr J I E → Φ
  | .arr m a => move (b.copy m) (move F.J (F.arrow a))
  | .own (.inl a) => move (even.trans (b.of .constants)) (emb K Φ a)
  | .own (.inr (.inl _)) => 0
  | .own (.inr (.inr (m, _, i))) => move (b.copy m) (F.letter (.inl i) : Φ)
  | .shared m _ e => move (b.copy m) (F.letter (.inr e) : Φ)
  | .ring s x => if x ∈ s.sup (F.rings b) ∧ Lies (s.sup (F.sites b) ∪ range (b.of .extra)) x then x else 0

theorem lies_range_copy_value (a) : Lies (range (b.of (.copy m))) (F.value (J := J) b (.arr m a)) := b.lies_copy ((lies_range ..).mono F.aside.subset_compl_left)

theorem lies_const (a) : Lies (range (b.of .constants)) (F.value (J := J) b (.own (.inl a))) := (lies_range ..).mono (range_comp_subset_range even _)

theorem lies_ring (s x) : Lies (s.sup (F.sites b) ∪ range (b.of .extra)) (F.value (J := J) b (.ring s x)) := by
  rw [value]; split_ifs with h
  exacts [h.2, (lying Φ _).zero_mem]

variable (part : Fin 3 → Option B)

theorem lies_value {g : Name K Φ Arr J I E} (h : (layout part).tag m g = 1) : Lies (range (b.of (.copy m)))ᶜ (F.value b g) := by
  obtain ⟨j, a⟩ | (a | _ | ⟨j, _, i⟩) | ⟨j, _, e⟩ | ⟨s, x⟩ := g
  · exact (F.lies_range_copy_value b a).mono (b.disjoint (by simpa [layout] using h)).subset_compl_right
  · exact (F.lies_const b a).mono (b.disjoint (by simp)).subset_compl_right
  · exact (lying Φ _).zero_mem
  · exact (b.lies_copy (F.own i)).mono (b.disjoint (by simpa [layout] using h)).subset_compl_right
  · exact (lies_range ..).mono (b.range_copy.trans ((b.aside _).union_left (b.disjoint (by simpa [layout] using h))).subset_compl_right)
  · refine (F.lies_ring b s x).mono (Disjoint.union_left (Finset.disjoint_sup_left.2 fun j i => ?_) (b.disjoint (by simp))).subset_compl_right
    exact (b.disjoint (a := .copy j) (c := .copy m) fun e => by cases e; simp [layout, i] at h).mono_left (image_subset_range ..)

theorem range_trans_copy_subset : range (F.J.trans (b.copy m)) ⊆ range (b.of (.copy m)) := range_subset_iff.2 fun t => ⟨F.J t, (ite_eq_right (F.aside.notMem_of_mem_right ⟨t, rfl⟩)).symm⟩

variable (J) in
def setup : Setup Λ (layout (K := K) (Φ := Φ) (Arr := Arr) (J := J) (I := I) (E := E) part) where
  S := F.sites b
  ring := F.rings b
  isRing := F.isRing_rings b
  frame := F.ring
  tame := F.isRing.tame
  arrow := F.arrow
  acts a := (F.central a).imp_right (.imp_right fun l x _ => (l.apart (Nominal.lies x) (empty_disjoint _)).commute)
  J m := F.J.trans (b.copy m)
  own m := image_subset_iff.2 fun t i => ⟨t, (congrArg (b.copy m) (F.fix t i)).trans (F.copy_eq b i)⟩
  apart _ _ ne := (b.disjoint (by simpa)).mono (F.range_trans_copy_subset b) (F.range_trans_copy_subset b)
  moved m y i := move_move F.J (b.copy m) y ▸ F.copy_mem b (F.move_mem i)
  x := F.value b
  arr _ _ := move_move ..
  mem {s g} h := by
    have letter {j y} (i : y ∈ F.ring) (ne : (layout part).tag j g ≠ 1) : Acts Λ (s.sup (F.rings b)) (move (b.copy j) y) :=
      .inl (s.le_sup (f := F.rings b) (not_not.1 (mt (h j) ne)) (F.copy_mem b i))
    obtain ⟨j, a⟩ | (a | _ | ⟨j, _, i⟩) | ⟨j, _, e⟩ | ⟨t, x⟩ := g
    · obtain i | ⟨⟨c, i⟩, l⟩ := F.central a
      · exact letter (F.move_mem i) (by simp [layout])
      · exact .inr ⟨⟨c, Λ.copy _ (Λ.copy _ i)⟩, fun x _ => ((lies_move _ (lies_move _ l)).apart (Nominal.lies x) (by simp)).commute⟩
    · obtain rfl | ⟨j, i⟩ := s.eq_empty_or_nonempty
      · exact .inr ⟨⟨0, Λ.copy _ (Λ.const 0 a)⟩, fun _ i => let ⟨n, e⟩ := Subring.mem_bot.1 i; e ▸ Int.commute_cast _ n⟩
      · obtain ⟨e, eq⟩ := exists_half (b.even .constants)
        refine .inl (s.le_sup (f := F.rings b) i ⟨_, F.const (move e a), ?_⟩)
        rw [map_move e (emb K Φ) (by simp), ev, moveHom_apply, moveHom_apply, move_move, move_move]
        exact move_congr (Nominal.lies _) fun t _ => (onOdd_even b _).trans (eq t)
    · exact .inl (zero_mem _)
    · exact letter (F.letter _).2 (by simp [layout])
    · exact letter (F.letter _).2 (by simp [layout])
    · exact .inl (ite_mem.2 ⟨fun i => Finset.sup_mono (f := F.rings b) (fun j i => not_not.1 (mt (h j) (by simp [layout, i]))) i.1, fun _ => zero_mem _⟩)
  comm m g ne a := by
    by_cases h : (layout part).tag m g = 1
    · exact ((F.lies_value b part h).apart (F.lies_range_copy_value b a) disjoint_compl_left).commute
    obtain ⟨j, a⟩ | (a | _ | ⟨j, _, i⟩) | ⟨j, _, e⟩ | ⟨t, x⟩ := g <;> simp [layout] at h ne <;> try contradiction
    all_goals subst h; simp only [value, layout, ← moveHom_apply]; exact (F.comm _ a).map _
  off h := (F.lies_value b part h).mono (compl_subset_compl.2 (F.range_trans_copy_subset b))
  shared := Q
  aside _ := (b.aside _).mono_right (F.range_trans_copy_subset b)

def early (k : ℕ) (P : Set Site) : Set (Name K Φ Arr J I E) := {g | match g with | .own g => g ∈ on P True (Iio k) | .shared m _ _ => m < k | _ => False}

def late (k : ℕ) (P : Set Site) : Set (Name K Φ Arr J I E) :=
  {g | match g with | .own g => g ∈ on Pᶜ False (Ici k) | .arr m _ => k ≤ m | .ring s _ => ∀ m ∈ s, k ≤ m | _ => False}

theorem cut (k n P) : (F.setup J b part).Cut k n (early k P) (late k P) := by
  refine ⟨?_, ?_, by rintro _ ⟨m, i, a, rfl⟩; exact (List.mem_range'_1.1 i).1, ?_⟩
  · rintro (_ | (_ | _ | ⟨j, _, _⟩) | _ | _) h m l <;> simp_all [early, layout] <;> omega
  · rintro (_ | (_ | _ | ⟨j, _, _⟩) | _ | _) h m l <;> simp_all [late, layout] <;> grind
  let C := even.trans (b.of .constants)
  let bad := Q ∪ (⋃ m < k, range (b.of (.copy m))) ∪ C '' P
  have block {a} (p : ∀ m < k, .copy m ≠ a) (q : .constants ≠ a) : Disjoint bad (range (b.of a)) :=
    ((b.aside a).union_left (t := ⋃ m < k, range (b.of (.copy m))) (disjoint_iUnion₂_left.2 fun m l => b.disjoint (p m l))).union_left ((b.disjoint q).mono_left ((image_subset_range C P).trans (range_comp_subset_range even (b.of .constants))))
  let good := (bad ∪ range (b.of .spare))ᶜ
  let M := b.fixing good .spare (disjoint_compl_left.mono_right subset_union_right)
  have avoids : Disjoint bad (range M) := disjoint_right.2 <| forall_mem_range.2 fun t =>
    (@ite_mem _ _ _ (t ∈ good) (propDecidable _) _ _ badᶜ).2 ⟨mt .inl, fun _ => (block (by simp) (by simp)).notMem_of_mem_right ⟨t, rfl⟩⟩
  have fix (t) (i : t ∈ good) : M t = t := ite_eq_left i
  have before {m} (l : m < k) : Q ∪ range (b.of (.copy m)) ⊆ bad := fun _ i => .inl (i.imp_right (mem_biUnion l))
  have after {m} (l : k ≤ m) : range (b.of (.copy m)) ⊆ good := ((block (by grind) (by simp)).union_left (b.disjoint (by simp))).subset_compl_left
  have extra {s : Finset ℕ} (h : ∀ m ∈ s, k ≤ m) : s.sup (F.sites b) ∪ range (b.of .extra) ⊆ good :=
    union_subset (Finset.sup_le fun m i => (image_subset_range ..).trans (after (h m i))) ((block (by simp) (by simp)).union_left (b.disjoint (by simp))).subset_compl_left
  have ge (m) (i : m ∈ Finset.Ico k (k + n)) := (Finset.mem_Ico.1 i).1
  refine ⟨M, ((Finset.Ico k (k + n)).sup (F.sites b) ∪ range (b.of .extra))ᶜ, avoids.mono_left fun _ i => .inl (.inl i),
    fun m l => avoids.mono_left fun _ i => before l (.inr (F.range_trans_copy_subset b i)), fun g i => .mono (?_ : Lies bad _) avoids.subset_compl_right, fun g i => ?_, fun c => ?_,
    disjoint_compl_right.mono_left subset_union_left, fun t i => fix t (extra ge (not_not.1 i)),
    fun a i l => ⟨.ring (.Ico k (k + n)) a, ge, fun _ h => ite_eq_right h, ite_eq_left ⟨i, l.mono (compl_compl _).le⟩⟩⟩
  · obtain _ | (a | _ | ⟨j, _, e⟩) | _ | _ := g
    exacts [i.elim, (lies_move C (lies_emb i)).mono subset_union_right, (lying Φ _).zero_mem, (lies_range ..).mono (b.range_copy.trans (before i)),
      (lies_range ..).mono (b.range_copy.trans (before i)), i.elim]
  · suffices Lies good (F.value b g) from ⟨move_eq_self M this fix, this.mono fun t i => ⟨t, fix t i⟩⟩
    obtain _ | (a | _ | ⟨j, _, e⟩) | _ | _ := g
    exacts [(F.lies_range_copy_value b _).mono (after i), (lies_move C (lies_emb i)).mono (by
      rintro _ ⟨t, no, rfl⟩ (((q | q) | q) | ⟨_, q⟩)
      exacts [b.off _ _ q, let ⟨_, _, _, q⟩ := mem_iUnion₂.1 q; absurd (b.apart (b := .constants) (t := even t) q) (by simp), no (C.injective.mem_set_image.1 q),
        absurd (b.apart (b := .constants) (t := even t) q) (by simp)]), i.elim,
      (b.lies_copy (F.own e)).mono (after i), i.elim, (F.lies_ring b _ _).mono (extra i)]
  · obtain ⟨e, eq⟩ := exists_half (b.even .extra)
    exact sites_large ((c.preimage e.injective).mono fun t _ => by simp [eq])

end Letters

end FormsAsCovers.Summit.Far.Words
