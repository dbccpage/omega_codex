import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Defs
import Gln.GaussianModel.AllRanks.Transport.Matching

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal

variable {K Ψ R N N' : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Ring R] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
  {φ : Ψ →+* Module.End R N} {φ' : Ψ →+* Module.End R N'} {G : Gauge R} {L L' : Set Ψ} {Z Z' : Submodule R N} {A A' : Subring Ψ} {x : Ψ}
  {S S' T Q : Set Site} {B : Degrees K Ψ}

theorem times_le : times φ L Z ≤ Z' ↔ ∀ x ∈ L, ∀ v ∈ Z, φ x v ∈ Z' := by
  simp only [times, iSup₂_le_iff, Submodule.map_le_iff_le_comap]; rfl

theorem mem_times (m : x ∈ L) {v} (k : v ∈ Z) : φ x v ∈ times φ L Z := times_le.1 le_rfl x m v k

@[gcongr] theorem times_mono (l : L ⊆ L') (k : Z ≤ Z') : times φ L Z ≤ times φ L' Z' := times_le.2 fun _ m _ i => mem_times (l m) (k i)

theorem times_times {M} (h : ∀ x ∈ L, ∀ y ∈ L', x * y ∈ M) : times φ L (times φ L' Z) ≤ times φ M Z :=
  times_le.2 fun x m => times_le (Z' := (times φ M Z).comap (φ x)).2 fun y k v i => by simpa using mem_times (φ := φ) (h x m y k) i

theorem le_times (m : 1 ∈ L) : Z ≤ times φ L Z := fun v i => by simpa using mem_times (φ := φ) m i

theorem times_sup : times φ L (Z ⊔ Z') = times φ L Z ⊔ times φ L Z' := by simp only [times, Submodule.map_sup, iSup_sup_eq]

theorem times_finite {r} (h : ∀ t : Finset A, G (⨆ x ∈ t, Z.map (φ x)) Z' ≤ r) : G (times φ A Z) Z' ≤ r := by
  have e : times φ A Z = ⨆ x : A, Z.map (φ x) := iSup_subtype'
  have m : Monotone fun t : Finset A => ⨆ x ∈ t, Z.map (φ x) := fun _ _ l => iSup_mono fun _ => iSup_const_mono (l ·)
  rw [e, iSup_eq_iSup_finset, G.iSup_left m.directed_le]
  exact iSup_le h

theorem le_word : Z ≤ word G φ A Z := (le_times A.one_mem).trans (G.le_closure _)

@[gcongr] theorem word_mono (l : A ≤ A') (k : Z ≤ Z') : word G φ A Z ≤ word G φ A' Z' := G.closure_mono (times_mono l k)

theorem closure_le_comap {f : N →ₗ[R] N'} {Y} (h : G (Z.map f) Y = 0) : G.closure Z ≤ (G.closure Y).comap f := by
  rwa [← G.closure_comap, G.le_closure_iff, G.closure_left, ← G.map_left]

theorem mem_word (m : x ∈ A) {v} (k : v ∈ word G φ A Z) : φ x v ∈ word G φ A Z :=
  closure_le_comap (G.eq_zero (Submodule.map_le_iff_le_comap.2 (times_le.1 (times_times fun _ a _ b => A.mul_mem a b) x m))) k

theorem word_le (c : G.Closed Z') (l : Z ≤ Z') (h : ∀ x ∈ A, ∀ v ∈ Z', φ x v ∈ Z') : word G φ A Z ≤ Z' :=
  c.closure_eq ▸ G.closure_mono (times_le.2 fun x m v i => h x m v (l i))

variable (φ Z) in
def subspaceStabilizer₂ : Subring Ψ where
  carrier := {x | ∀ v ∈ Z, φ x v ∈ Z}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' a b v m := by simpa using add_mem (a v m) (b v m)
  mul_mem' a b v m := by simpa using a _ (b v m)

variable (K φ) in
def IsFull (T : Set Site) (Z : Submodule R N) : Prop := ∀ a : K, Lies Tᶜ a → emb K Ψ a ∈ subspaceStabilizer₂ φ Z

theorem lies_emb {a : K} (l : Lies T a) : Lies T (emb K Ψ a) := l.of fun g e => by rw [← map_smul, e]

theorem sites_large : ¬(univ : Set Site).Countable := Cardinal.not_countable_real

theorem exists_avoiding {O : Set Site} (c : T.Countable) (sub : T ⊆ O) (big : ¬O.Countable) : ∃ J : Site ↪ Site, (∀ t ∉ O, J t = t) ∧ ∀ t, J t ∉ T := by
  classical
  rw [← Cardinal.le_aleph0_iff_set_countable, not_le] at big
  obtain ⟨e⟩ : Cardinal.mk O ≤ Cardinal.mk ↥(O \ T) :=
    not_lt.1 fun l => (Cardinal.add_lt_of_lt big.le l (c.le_aleph0.trans_lt big)).ne (Cardinal.mk_sdiff_add_mk sub)
  refine ⟨⟨fun t => if m : t ∈ O then e ⟨t, m⟩ else t, fun a b => ?_⟩, fun t m => dite_eq_right m, fun t => ?_⟩
  · dsimp only
    split_ifs with m k k <;> intro h
    exacts [congr($(e.injective (Subtype.ext h)).1), (k (h ▸ (e _).2.1)).elim, (m (h ▸ (e _).2.1)).elim, h]
  · show dite .. ∉ T
    split_ifs with m
    exacts [(e _).2.2, fun k => m (sub k)]

namespace Degrees.IsRing

variable (h : B.IsRing S A)
include h

theorem exists_off (c : ¬(even ⁻¹' Q)ᶜ.Countable) (d : Disjoint S Q) (t : Finset A) : ∃ g : 𝔖, ∀ x ∈ t, Lies Qᶜ (onEven g • x.1) := by
  choose U sub k l using fun x : A => (h.lies x.2).exists_countable
  obtain ⟨g, -, m⟩ := Grand.Transport.exists_perm_into (O := (even ⁻¹' Q)ᶜ) countable_empty
    ((t.countable_toSet.biUnion fun x _ => k x).preimage even.injective) c
  refine ⟨g, fun x i => lies_smul_iff.2 <| (l x).mono fun s j => ?_⟩
  obtain o | ⟨s, rfl⟩ := sub x j
  · obtain ⟨s, rfl⟩ := h.subset o
    simpa using disjoint_left.1 d o
  · simpa using (m ⟨s, ⟨mem_biUnion i j, id⟩, rfl⟩).1

theorem tame_off (c : T.Countable) (sub : T ⊆ range odd \ S) {e : ℝ≥0∞} (p : 1 < e) :
    ∃ c, ∀ ⦃R N : Type⦄ [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) (φ : Ψ →+* Module.End R N) (Z),
      G (times φ A Z) ⊥ ≤ e * G (times φ {x ∈ B.sec c | Lies Tᶜ x} Z) ⊥ := by
  obtain ⟨J, fix, off⟩ := exists_avoiding c sub fun k => Grand.Transport.odd_large (k.of_sdiff h.countable)
  refine (h.tame e p).imp fun c k R N _ _ _ G φ Z => le_trans ?_ ((k G (φ.comp (moveHom J)) Z).trans (mul_le_mul' le_rfl (G.mono_left ?_)))
  · refine G.mono_left (times_le.2 fun x m v i => ?_)
    have := mem_times (φ := φ.comp (moveHom J)) (L := A) m i
    rwa [RingHom.comp_apply, moveHom_apply, move_eq_self J (h.lies m) fun s m => fix s fun k => m.elim k.2 (disjoint_left.1 disjoint_halves · k.1)] at this
  · exact times_le.2 fun x m v => mem_times (φ := φ) (L := {x ∈ B.sec c | Lies Tᶜ x}) (x := move J x)
      ⟨B.copy _ m, (lies_move J (Nominal.lies x)).mono (image_subset_iff.2 fun t _ => off t)⟩

variable [Serves K Ψ]

theorem fresh_of_large (c : ¬(even ⁻¹' Q)ᶜ.Countable) (d : Disjoint S Q) (k : T.Countable) (sub : T ⊆ range odd) (full : IsFull K φ T Z) (fin : G (word G φ A Z) ⊥ ≠ ∞) :
    G (times φ A Z) (times φ {x ∈ A | Lies Qᶜ x} Z) = 0 := by
  classical
  have le : times φ {x ∈ A | Lies Qᶜ x} Z ≤ times φ A Z := times_mono (fun _ => And.left) le_rfl
  rw [word, G.closure_left] at fin
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (G.mono_left le)) ?_)
  rw [G.add_of_le le bot_le, zero_add]
  refine times_finite fun t => ?_
  obtain ⟨g, off⟩ := h.exists_off c d t
  obtain ⟨x, cover⟩ := countable_iff_exists_subset_range.1 t.countable_toSet
  obtain ⟨_, ⟨θ, rfl⟩, l, e⟩ := Serves.out (K := K) (F := Ψ) (onEven g) T (x · |>.1) k fun s m => by obtain ⟨s, rfl⟩ := sub m; simp
  rw [← G.map_eq (f := φ (emb K Ψ θ)) ((Module.End.isUnit_iff _).1 ((θ.isUnit.map (emb K Ψ)).map φ)).1 _ ⊥, Submodule.map_bot]
  refine G.mono_left (Submodule.map_le_iff_le_comap.2 <| iSup₂_le fun y m => Submodule.map_le_iff_le_comap.2 fun v i => ?_)
  obtain ⟨n, rfl⟩ := cover m
  replace e : emb K Ψ θ * x n = onEven g • (x n).1 * emb K Ψ θ := e n
  have := congr(φ $e v)
  simp only [map_mul, Module.End.mul_apply] at this
  rw [Submodule.mem_comap, Submodule.mem_comap, this]
  exact mem_times (L := {x ∈ A | Lies Qᶜ x}) ⟨h.copy g (x n).2, off _ m⟩ (full θ l v i)

theorem fresh (c : Q.Countable) (d : Disjoint S Q) (k : T.Countable) (sub : T ⊆ range odd) (full : IsFull K φ T Z) (fin : G (word G φ A Z) ⊥ ≠ ∞) :
    G (times φ A Z) (times φ {x ∈ A | Lies Qᶜ x} Z) = 0 :=
  h.fresh_of_large (fun k => sites_large (by simpa using k.union (c.preimage even.injective))) d k sub full fin

theorem natural (f : N →ₗ[R] N') (c : Q.Countable) (d : Disjoint S Q) (comm : ∀ x ∈ A, Lies Qᶜ x → ∀ v, f (φ x v) = φ' x (f v)) (k : T.Countable)
    (sub : T ⊆ range odd) (full : IsFull K φ T Z) (fin : G (word G φ A Z) ⊥ ≠ ∞) {Y : Submodule R N'} (l : ∀ v ∈ Z, f v ∈ Y) :
    word G φ A Z ≤ (word G φ' A Y).comap f := by
  refine closure_le_comap (Z := times φ A Z) (Y := times φ' A Y) ?_
  rw [G.map_left]
  refine G.zero_trans (h.fresh c d k sub full fin) (G.eq_zero ?_)
  rw [times_le]
  intro x m v i
  rw [Submodule.mem_comap, comm x m.1 m.2 v]
  exact mem_times (φ := φ') (L := A) m.1 (l v i)

theorem natural_off (off : Lies Sᶜ x) (k : T.Countable) (sub : T ⊆ range odd) (full : IsFull K φ T Z) (fin : G (word G φ A Z) ⊥ ≠ ∞)
    (l : ∀ v ∈ Z, φ x v ∈ Z') : word G φ A Z ≤ (word G φ A Z').comap (φ x) := by
  obtain ⟨Q, s, c, on⟩ := off.exists_countable
  refine h.natural _ c (subset_compl_iff_disjoint_left.1 s) (fun y _ o v => ?_) k sub full fin l
  exact congr($(((on.apart o disjoint_compl_right).commute.map φ).eq) v)

theorem sup (k : B.IsRing S' A') (d : Disjoint S S') : B.IsRing (S ∪ S') (A ⊔ A') where
  countable := h.countable.union k.countable
  subset := union_subset h.subset k.subset
  lies := sup_le (c := lying Ψ _) (fun _ m => (h.lies m).mono (by gcongr; simp)) fun _ m => (k.lies m).mono (by gcongr; simp)
  copy g := sup_le (c := (A ⊔ A').comap (MulSemiringAction.toRingHom 𝔖 Ψ (onEven g))) (fun _ m => le_sup_left (a := A) (h.copy g m))
    fun _ m => le_sup_right (b := A') (k.copy g m)
  tame e p := by
    have root : 1 < e ^ (2⁻¹ : ℝ) := ENNReal.one_lt_rpow p (by norm_num)
    obtain ⟨a, first⟩ := h.tame _ root
    obtain ⟨b, second⟩ := k.tame_off h.countable (subset_sdiff.2 ⟨h.subset, d⟩) root
    refine ⟨a + (b + 0), fun R N _ _ _ G φ Z => ?_⟩
    by_cases top : e * G (times φ (B.sec (a + (b + 0))) Z) ⊥ = ∞
    · exact top ▸ le_top
    have one (c) : 1 ∈ B.sec c := by simpa using B.const c 1
    set Z₀ := times φ (B.sec 0) Z
    have full : IsFull K φ ∅ Z₀ := fun x _ => times_le.1 (times_times fun _ m _ i => B.mul (a := 0) m i) _ (B.const 0 x)
    have wide : e ^ (2⁻¹ : ℝ) * G (word G φ A (times φ (B.sec b) Z₀)) ⊥ ≤ e * G (times φ (B.sec (a + (b + 0))) Z) ⊥ := by
      grw [word, G.closure_left, first, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), show Z₀ = _ from rfl,
        times_times (L := B.sec b) fun _ m _ i => B.mul m i, times_times fun _ m _ i => B.mul m i]
      norm_num
    have fin : G (word G φ A Z₀) ⊥ ≠ ∞ :=
      ne_top_of_le_ne_top top (((G.mono_left (word_mono le_rfl (le_times (one b)))).trans (le_mul_of_one_le_left' root.le)).trans wide)
    have bound : G (word G φ A' (word G φ A Z₀)) ⊥ ≤ e * G (times φ (B.sec (a + (b + 0))) Z) ⊥ := by
      grw [← wide, word, G.closure_left, second]
      gcongr _ * G ?_ ⊥
      exact times_le.2 fun x m => h.natural_off m.2 countable_empty (empty_subset _) full fin fun v => mem_times m.1
    refine (G.mono_left (times_le.2 fun x m v i => sup_le (c := subspaceStabilizer₂ φ (word G φ A' (word G φ A Z₀))) (fun x m => ?_) (fun _ m _ => mem_word m) m v
      (le_word (le_word (le_times (one 0) i))))).trans bound
    refine k.natural_off ((h.lies m).mono (union_subset d.subset_compl_right (disjoint_halves.mono_right k.subset).subset_compl_right)) h.countable h.subset
      (fun a l => ?_) (ne_top_of_le_ne_top top bound) fun _ => mem_word m
    exact h.natural_off (lies_emb l) countable_empty (empty_subset _) full fin (full a (by simpa using Nominal.lies a))

end Degrees.IsRing

end FormsAsCovers.Summit.Far
