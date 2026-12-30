import Gln.GaussianModel.Foundations.Sites.Words
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace Grand.Sections

open GaussianFoundations Finset Lin.Sub

variable {L : Lin} [Tensor L] {A B M N X Y Z : L.Sub Unit} {R S T : Set Site} {g h : ℕ → Equiv.Perm Site} {n k l : ℕ}

def Spaced (R : Set Site) (g : ℕ → Equiv.Perm Site) : Prop := Pairwise fun a b => Disjoint (g a '' R) (g b '' R)

def upTo (g : ℕ → Equiv.Perm Site) (R : Set Site) (n : ℕ) : Set Site := ⋃ a < n, g a '' R

def join (g : ℕ → Equiv.Perm Site) (B : L.Sub Unit) (n : ℕ) : L.Sub Unit := (range n).sup fun a => perm (g a) B

def meet (g : ℕ → Equiv.Perm Site) (N : L.Sub Unit) (n : ℕ) : L.Sub Unit := (range n).inf fun a => perm (g a) N

def words (g : ℕ → Equiv.Perm Site) (Y : L.Sub Unit) (n k : ℕ) : L.Sub Unit := atLeast (range n) (fun a => perm (g a) Y) k

theorem Spaced.mono (d : Spaced R g) (s : S ⊆ R) : Spaced S g := fun _ _ n => (d n).mono (Set.image_mono s) (Set.image_mono s)

theorem Spaced.copies (d : Spaced R g) : Copies ∅ R g := ⟨by simp, by simp, d⟩

theorem exists_spaced (c : R.Countable) : ∃ g, Spaced R g :=
  (exists_copies ℕ Set.countable_empty c c (Set.empty_disjoint R)).imp fun _ h => h.1.pairwise

theorem subset_upTo (l : k < n) : g k '' R ⊆ upTo g R n := Set.subset_iUnion₂_of_subset k l le_rfl

theorem countable_upTo (c : R.Countable) : (upTo g R n).Countable := Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => c.image _

theorem Spaced.upTo (d : Spaced R g) (n) : Disjoint (upTo g R n) (g n '' R) := Set.disjoint_iUnion₂_left.2 fun _ l => d l.ne

@[simp] theorem join_zero : join g B 0 = ⊥ := rfl
@[simp] theorem meet_zero : meet g B 0 = ⊤ := rfl
@[simp] theorem meet_top : meet g (⊤ : L.Sub Unit) n = ⊤ := by simp [meet]
@[simp] theorem words_zero : words g B n 0 = ⊤ := atLeast_zero
theorem words_eq_bot (l : n < k) : words g B n k = ⊥ := atLeast_eq_bot (by simpa)
theorem join_succ : join g B (n + 1) = join g B n ⊔ perm (g n) B := by simp [join, range_add_one, sup_comm]
theorem meet_succ : meet g B (n + 1) = meet g B n ⊓ perm (g n) B := by simp [meet, range_add_one, inf_comm]
theorem meet_le_words (l : k ≤ n) : meet g Y n ≤ words g Y n k := inf_le_atLeast subset_rfl (by simpa)

theorem words_succ (d : Spaced R g) (o : On R Y) : words g Y (n + 1) (k + 1) = words g Y n (k + 1) ⊔ words g Y n k ⊓ perm (g n) Y := by
  rw [words, range_add_one]
  exact atLeast_insert_indep (by simp) fun a m => d.copies.indep o o (mem_range.1 m).ne

@[gcongr] theorem join_mono (l : A ≤ B) : join g A n ≤ join g B n := sup_mono_fun fun _ _ => by simpa

@[gcongr] theorem words_mono (y : X ≤ Y) (h : l ≤ k) : words g X n k ≤ words g Y n l :=
  (atLeast_antitone _ _ h).trans (atLeast_mono subset_rfl (fun _ _ => by simpa) _)

theorem on_join (o : On R B) (g n) : On (upTo g R n) (join g B n) := Class.finsetSup _ fun _ m => On.mono (On.image o _) (subset_upTo (mem_range.1 m))
theorem on_meet (o : On R B) (g n) : On (upTo g R n) (meet g B n) := Class.finsetInf _ fun _ m => On.mono (On.image o _) (subset_upTo (mem_range.1 m))
theorem on_words (o : On R B) (g n k) : On (upTo g R n) (words g B n k) := Class.atLeast _ fun _ m => On.mono (On.image o _) (subset_upTo (mem_range.1 m))

theorem rk_join (d : Spaced R g) (o : On R B) : rk (join g B n) = 1 - (1 - rk B) ^ n := by
  simp [join, rk_finsetSup_indep ((d.copies.indep o o).set_pairwise _)]

theorem rk_words (d : Spaced R g) (o : On R B) : rk (words g B n k) = binTail (rk B) n k := by
  simpa [words] using rk_atLeast (s := range n) (p := rk B) ((d.copies.indep o o).set_pairwise _) (by simp) k

section
variable (a : On S A) (m : On S M) (b : On T B) (o : On T N) (d : Disjoint S T)
include a m b o d

theorem sup_inf_sup_le : (M ⊔ A) ⊓ (N ⊔ B) ≤ M ⊓ N ⊔ (A ⊔ B) := by
  rw [Indep.sup_inf (by sites) (by sites), Indep.inf_sup (by sites) (by sites)]
  order

theorem sup_inf_inf : (A ⊔ B) ⊓ (M ⊓ N) = A ⊓ M ⊓ N ⊔ M ⊓ (B ⊓ N) := by
  have e : A ⊓ M ⊔ B = (A ⊔ B) ⊓ (M ⊔ B) := by simpa using inf_sup_pow (X := A) (X' := M) (Q := B) (by sites) (by sites)
  have f : B ⊓ N ⊔ A ⊓ M = (B ⊔ A ⊓ M) ⊓ (N ⊔ A ⊓ M) := by simpa using inf_sup_pow (X := B) (X' := N) (Q := A ⊓ M) (by sites) (by sites)
  have := RankLattice.isModular (α := L.Sub Unit)
  refine le_antisymm ?_ (by order)
  have u : (A ⊔ B) ⊓ (M ⊓ N) ≤ A ⊓ M ⊔ B := e ▸ inf_le_inf_left _ (inf_le_left.trans le_sup_left)
  calc _ ≤ (A ⊓ M ⊔ B ⊓ N) ⊓ M ⊓ N := by
        rw [sup_comm (A ⊓ M), f, inf_assoc _ M]
        exact le_inf (le_inf (u.trans (sup_comm ..).le) (by order)) inf_le_right
    _ = _ := by rw [sup_inf_assoc_of_le _ inf_le_right, sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans inf_le_right), sup_comm, inf_comm M]

end

variable (d : Spaced R g)
include d

theorem meet_sup_join (x : On R X) (z : On R Z) (e : X ⊔ Z = ⊤) (n) : meet g X n ⊔ join g Z n = ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [meet_succ, join_succ, eq_top_iff]
    refine le_trans ?_ (sup_inf_sup_le (on_join z g n) (on_meet x g n) (On.image z _) (On.image x _) (d.upTo n))
    simpa [ih] using congrArg (perm (g n) ·) e

theorem join_sup_words (b : On R B) (y : On R Y) (e : B ⊔ Y = ⊤) (l : k ≤ n) : join g B n ⊔ words g Y n k = ⊤ := by
  rw [sup_comm] at e ⊢
  exact top_unique (meet_sup_join d y b e n ▸ sup_le_sup_right (meet_le_words l) _)

theorem words_sup_le (o : On R N) (y : On R Y) (z : On R Z) (e : N ⊔ Z = ⊤) (l : Y ≤ N) :
    ∀ n k, words g (Y ⊔ Z) n k ≤ meet g N n ⊓ words g Y n k ⊔ join g Z n
  | n, 0 => by simp [meet_sup_join d o z e]
  | 0, k + 1 => by simp [words_eq_bot]
  | n + 1, k + 1 => by
    have u (k) {X} (x : On R X) : words g (Y ⊔ Z) n k ⊓ perm (g n) (X ⊔ Z) ≤ meet g N n ⊓ words g Y n k ⊓ perm (g n) X ⊔ join g Z (n + 1) := by
      rw [join_succ]
      exact (inf_le_inf (words_sup_le o y z e l n k) (by simp)).trans
        (sup_inf_sup_le (on_join z g n) (Class.inf _ (on_meet o g n) (on_words y g n k)) (On.image z _) (On.image x _) (d.upTo n))
    have w := u (k + 1) o
    have p : perm (g n) Y ≤ perm (g n) N := by simpa
    rw [e, show perm (g n) (⊤ : L.Sub Unit) = ⊤ by simp, inf_top_eq] at w
    rw [words_succ d (Class.sup _ y z), words_succ d y, meet_succ]
    exact sup_le (w.trans (sup_le_sup_right (by clear * -; order) _)) ((u k y).trans (sup_le_sup_right (by clear * - p; order) _))

theorem join_inf_meet (a : On R A) (b : On R B) (o : On R N) (e : A ⊓ N = B ⊓ N) (n) : join g A n ⊓ meet g N n = join g B n ⊓ meet g N n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u {X} (x : On R X) := sup_inf_inf (on_join x g n) (on_meet o g n) (On.image x (g n)) (On.image o _) (d.upTo n)
    have f : perm (g n) A ⊓ perm (g n) N = perm (g n) B ⊓ perm (g n) N := by simpa using congrArg (perm (g n) ·) e
    rw [join_succ, join_succ, meet_succ, u a, u b, ih, f]

omit d

def blocks (h g : ℕ → Equiv.Perm Site) (n k : ℕ) : Equiv.Perm Site := h (k / n) * g (k % n)

theorem perm_blocks (l : k < n) (a) : perm (blocks h g n (a * n + k)) X = perm (h a) (perm (g k) X) := by
  rw [blocks, perm_mul, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt l, Nat.mod_eq_of_lt l, zero_add]

theorem Spaced.blocks (d : Spaced R g) (e : Spaced (Sections.upTo g R n) h) (p : 0 < n) : Spaced R (blocks h g n) := fun a b ne => by
  simp only [Sections.blocks, Equiv.Perm.coe_mul, Set.image_comp]
  by_cases q : a / n = b / n
  · exact q ▸ (Set.disjoint_image_iff (h _).injective).2 (d fun r => ne (Nat.ext_div_mod q r))
  · exact (e q).mono (Set.image_mono (subset_upTo (a.mod_lt p))) (Set.image_mono (subset_upTo (b.mod_lt p)))

theorem join_join (a) : join h (join g B n) a = join (blocks h g n) B (a * n) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [join_succ, ih, add_one_mul, join, join, join, range_add, sup_union, sup_map]
    congr 1
    exact Eq.trans (by simp) (sup_congr rfl fun k m => perm_blocks (mem_range.1 m) a).symm

theorem atLeast_inf_le {F : ℕ → L.Sub Unit} (i : Pairwise fun a b => Indep (F a) (F b)) {s t : Finset ℕ} (d : Disjoint s t) :
    atLeast s F k ⊓ atLeast t F l ≤ atLeast (s ∪ t) F (k + l) := by
  have j {p q} (x : p ∈ s.powersetCard k) (y : q ∈ t.powersetCard l) : Indep (p.inf F) (q.inf F) :=
    .finsetInf fun a m => .symm <| .finsetInf fun b n => i (d.forall_ne_finset ((mem_powersetCard.1 x).1 m) ((mem_powersetCard.1 y).1 n)).symm
  refine (isProduct_inf.finsetSup fun p x => .symm <| .finsetSup fun q y => (j x y).symm).trans_le (Finset.sup_le fun p x => ?_)
  refine (isProduct_inf.flip.finsetSup fun q y => j x y).trans_le (Finset.sup_le fun q y => ?_)
  rw [mem_powersetCard] at x y
  rw [← inf_union]
  exact inf_le_atLeast (union_subset_union x.1 y.1) (by rw [card_union_of_disjoint (d.mono x.1 y.1), x.2, y.2])

theorem words_words (e : Spaced (upTo g R n) h) (d : Spaced R (blocks h g n)) (y : On R Y) :
    ∀ a l, words h (words g Y n k) a l ≤ words (blocks h g n) Y (a * n) (l * k)
  | a, 0 => by simp
  | 0, l + 1 => by simp [words_eq_bot]
  | a + 1, l + 1 => by
    rw [words_succ e (on_words y ..)]
    refine sup_le ((words_words e d y a _).trans (atLeast_mono (by gcongr; simp) (by simp) _)) ?_
    rw [add_one_mul, add_one_mul]
    conv_rhs => rw [words, range_add]
    refine (inf_le_inf (words_words e d y a l) ?_).trans (atLeast_inf_le (d.copies.indep y y) (disjoint_range_addLeftEmbedding ..))
    rw [atLeast_map]
    exact le_trans (by simp [words]) (atLeast_congr (fun k m => perm_blocks (mem_range.1 m) a) k).ge

end Grand.Sections
