import Gln.GaussianModel.AllRanks.Weight.Curve
import Gln.GaussianModel.AllRanks.Weight.Sections.Heights

noncomputable section

namespace Grand.HasZeros

open GaussianFoundations GaussianFoundations.Galois Maass Finset Sections

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Maass.Curve Ω G P} {v : C.Var}
  {B B' N N' Y Y' : Ω.Sub Unit} {m m' D D' : ℝ} {R : Set Site} {g : ℕ → Equiv.Perm Site}

theorem words_le (h : HasZeros v N B Y m D) (o : On R N) (b : On R B) (y : On R Y) (d : Spaced R g) (n i : ℕ) :
    v.ht (join g B n ⊓ (meet g N n ⊓ words g Y n (n - i))) ≤ (rk N - rk B) ^ n * (n * (v.ht B / (rk N - rk B) - m) + i * D) := h.ht_le o b y d n i

theorem words_le_top (h : HasZeros v ⊤ B Y m D) (b : On R B) (y : On R Y) (d : Spaced R g) (n i : ℕ) :
    v.ht (join g B n ⊓ words g Y n (n - i)) ≤ (1 - rk B) ^ n * (n * (v.ht B / (1 - rk B) - m) + i * D) := by
  simpa using h.words_le (Class.top _) b y d n i

theorem of_copies (c : v.const Y) (l : Y ≤ N) (p : 0 ≤ D) (o : On R N) (b : On R B) (y : On R Y) (d : Spaced R g) (h : ∀ n i : ℕ,
    v.ht (join g B n ⊓ (meet g N n ⊓ words g Y n (n - i))) ≤ (rk N - rk B) ^ n * (n * (v.ht B / (rk N - rk B) - m) + i * D)) : HasZeros v N B Y m D := by
  refine ⟨c, l, p, fun {S f} o' b' y' e n i => le_of_eq_of_le ?_ (h n i)⟩
  obtain ⟨T, t, _, _, _⟩ := Site.exists_large ((eventually_on N).and ((eventually_on B).and (eventually_on Y)))
  obtain ⟨k, -, q⟩ := (d.mono (S := T ∩ (R ∩ S)) fun _ m => m.2.1).copies.exists_conj (Spaced.mono e fun _ m => m.2.2).copies Set.countable_empty
    (t.mono Set.inter_subset_left)
  have u {X : Ω.Sub Unit} (x : On (T ∩ (R ∩ S)) X) a : perm k (perm (g a) X) = perm (f a) X := by
    rw [← perm_mul]; exact On.congr x fun s m => q a s (.inr m)
  conv_rhs => rw [← v.ht_perm k]
  congr 1
  simp [join, meet, words, u (On.inter ‹_› (On.inter o o')), u (On.inter ‹_› (On.inter b b')), u (On.inter ‹_› (On.inter y y'))]

theorem of_top (c : v.const Y) (p : 0 ≤ D) (b : On R B) (y : On R Y) (d : Spaced R g) (h : ∀ n i : ℕ,
    v.ht (join g B n ⊓ words g Y n (n - i)) ≤ (1 - rk B) ^ n * (n * (v.ht B / (1 - rk B) - m) + i * D)) : HasZeros v ⊤ B Y m D :=
  of_copies c le_top p (Class.top _) b y d (by simpa using h)

theorem top (b : v.Subbundle₃ B) (n : B ≠ ⊤) : HasZeros v ⊤ B ⊤ 0 0 :=
  ⟨Class.top _, le_rfl, le_rfl, fun _ o _ d k i =>
    (ht_inf_const (bdl_join_of_bdl b) (Class.inf _ (mem_meet (Class.top _)) (mem_words (Class.top _)))).trans (by simp [ht_join b n d o])⟩

theorem mono (h : HasZeros v N B Y m D) (b : v.Subbundle₃ B) (n : v.const N) (l : B < N) (c : v.const Y') (y : Y' ≤ Y) (p : m' ≤ m) (q : D ≤ D') :
    HasZeros v N B Y' m' D' := by
  obtain ⟨R, r, o, ob, oy, oz⟩ := Site.exists_large ((eventually_on N).and ((eventually_on B).and ((eventually_on Y).and (eventually_on Y'))))
  obtain ⟨g, d⟩ := exists_spaced r
  have u := sub_nonneg.2 (rk_mono l.le)
  exact of_copies c (y.trans h.le) (h.nonneg.trans q) o ob oz d fun k i =>
    (degree_mono (bdl_join_of_bdl b) (Class.inf _ (mem_meet n) (mem_words h.const)) (Class.inf _ (mem_meet n) (mem_words c))
      (inf_le_inf_left _ (words_mono y le_rfl))).trans ((h.words_le o ob oy d k i).trans (by gcongr))

theorem copy (h : HasZeros v N B Y m D) (g) : HasZeros v (perm g N) (perm g B) (perm g Y) m D :=
  ⟨by simpa using h.const, by simpa using h.le, h.nonneg, fun {R f} o b y d n i => by
    simpa [perm_mul] using h.ht_le (g := fun a => f a * g) (on_perm.1 o) (on_perm.1 b) (on_perm.1 y)
      (by simpa only [Equiv.Perm.coe_mul, Set.image_comp, Equiv.image_preimage] using d) n i⟩

theorem _root_.Grand.Sections.sup_compl (b : v.Subbundle₃ B) (n : v.const N) (l : B ≤ N) (n' : v.const N') (c : IsCompl N N') :
    (B ⊔ N') ⊓ N = B ∧ v.ht (B ⊔ N') = v.ht B ∧ 1 - rk (B ⊔ N') = rk N - rk B := by
  have := RankLattice.isModular (α := Ω.Sub Unit)
  have e : (B ⊔ N') ⊓ N = B := by rw [sup_inf_assoc_of_le _ l, c.symm.inf_eq_bot, sup_bot_eq]
  refine ⟨e, (ht_sup_const b n').antisymm (by simpa only [e] using ht_inf_const (Class.sup _ b (bundle_of_const n')) n), ?_⟩
  have u := rk_sup_add_inf N N'
  have w := rk_sup_add_inf B N'
  simp [c.inf_eq_bot, c.sup_eq_top, (c.disjoint.mono_left l).eq_bot, rk_bot] at u w
  linarith

theorem compl_iff (b : v.Subbundle₃ B) (n : v.const N) (l : B ≤ N) (n' : v.const N') (c : IsCompl N N') (y : v.const Y) (s : Y ≤ N) :
    HasZeros v ⊤ (B ⊔ N') (Y ⊔ N') m D ↔ HasZeros v N B Y m D := by
  obtain ⟨R, r, o, ob, oy, oz⟩ := Site.exists_large ((eventually_on N).and ((eventually_on B).and ((eventually_on Y).and (eventually_on N'))))
  obtain ⟨g, d⟩ := exists_spaced r
  obtain ⟨e, t, u⟩ := sup_compl b n l n' c
  have b' := Class.sup _ b (bundle_of_const n')
  have y' := Class.sup _ y n'
  have key j k : v.ht (join g (B ⊔ N') j ⊓ words g (Y ⊔ N') j k) = v.ht (join g B j ⊓ (meet g N j ⊓ words g Y j k)) := by
    rw [← inf_assoc, join_inf_meet d ob (Class.sup _ ob oz) o (by rw [e, inf_eq_left.2 l]), inf_assoc]
    have x : v.const (meet g N j ⊓ words g Y j k) := Class.inf _ (mem_meet n) (mem_words y)
    exact (degree_le (bdl_join_of_bdl b') x (mem_words y') (mem_join n') (join_mono le_sup_right) (words_sup_le d o oy oz c.sup_eq_top s j k)).antisymm
      (degree_mono (bdl_join_of_bdl b') (mem_words y') x (inf_le_right.trans (words_mono le_sup_left le_rfl)))
  exact ⟨fun h => of_copies y s h.nonneg o ob oy d (by simpa only [key, t, u] using h.words_le_top (Class.sup _ ob oz) (Class.sup _ oy oz) d),
    fun h => of_top y' h.nonneg (Class.sup _ ob oz) (Class.sup _ oy oz) d (by simpa only [key, t, u] using h.words_le o ob oy d)⟩

theorem compl (h : HasZeros v N B Y m D) (b : v.Subbundle₃ B) (n : v.const N) (l : B < N) (n' : v.const N') (c : IsCompl N N') :
    HasZeros v ⊤ (B ⊔ N') (Y ⊔ N') m D := (compl_iff b n l.le n' c h.const h.le).2 h

theorem mul (h : HasZeros v ⊤ B Y m D) (h' : HasZeros v ⊤ B' Y' m' D') (b : v.Subbundle₃ B) (b' : v.Subbundle₃ B') (n : B ≠ ⊤) (n' : B' ≠ ⊤)
    (o : On R B ∧ On R Y) (o' : On Rᶜ B' ∧ On Rᶜ Y') : HasZeros v ⊤ (B ⊔ B') (Y ⊓ Y') (m + m') (D + D') := by
  obtain ⟨U, r, ob, oy, ob', oy'⟩ := Site.exists_large ((eventually_on B).and ((eventually_on Y).and ((eventually_on B').and (eventually_on Y'))))
  obtain ⟨g, d⟩ := exists_spaced r
  have y := Class.inf _ h.const h'.const
  refine of_top y (add_nonneg h.nonneg h'.nonneg) (Class.sup _ ob ob') (Class.inf _ oy oy') d fun k i => ?_
  have e : Disjoint (upTo g (U ∩ R) k) (upTo g (U ∩ Rᶜ) k) := Set.disjoint_iUnion₂_left.2 fun a _ => Set.disjoint_iUnion₂_right.2 fun c _ => by
    obtain rfl | ne := eq_or_ne a c
    · exact (Set.disjoint_image_iff (g a).injective).2 (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
    · exact (d ne).mono (Set.image_mono Set.inter_subset_left) (Set.image_mono Set.inter_subset_left)
  refine (degree_mono (bdl_join_of_bdl (Class.sup _ b b')) (Class.inf _ (mem_words h.const) (mem_words h'.const)) (mem_words y)
    (le_inf (words_mono inf_le_left le_rfl) (words_mono inf_le_right le_rfl))).trans ?_
  have u := unit_pos n
  have u' := unit_pos n'
  have j := On.indep_compl o.1 o'.1
  rw [show join g (B ⊔ B') k = join g B k ⊔ join g B' k by simp [join, ← sup_sup, Pi.sup_def]]
  grw [degree_inf_le (bdl_join_of_bdl b) (bdl_join_of_bdl b') (mem_words h.const) (mem_words h'.const) (on_join (On.inter ob o.1) ..) (on_words (On.inter oy o.2) ..)
    (on_join (On.inter ob' o'.1) ..) (on_words (On.inter oy' o'.2) ..) e]
  simp only [rk_join d ob, rk_join d ob', j.rk_sup, ht_sup_of_indep b b' j, sub_sub_cancel, mul_pow]
  grw [h.words_le_top ob oy d, h'.words_le_top ob' oy' d]
  exact le_of_eq (by field)

theorem pow {g : ℕ → Equiv.Perm Site} (h : HasZeros v ⊤ B Y m D) (b : v.Subbundle₃ B) (t : B ≠ ⊤) (o : On R B) (o' : On R Y)
    (d : Pairwise fun a b => Disjoint (g a '' R) (g b '' R)) (n i : ℕ) :
    HasZeros v ⊤ ((range n).sup fun a => perm (g a) B) (atLeast (range n) (fun a => perm (g a) Y) (n - i)) (n * m - i * D) (n * D) := by
  have p := h.nonneg
  obtain rfl | pos := n.eq_zero_or_pos
  · have z := ne_top_of_le_ne_top t bot_le
    exact (top (Class.bot _) z).mono (Class.bot _) (Class.top _) z.lt_top (mem_words h.const) le_top (by simp; positivity) (by simp)
  wlog r : R.Countable generalizing R
  · obtain ⟨U, r, ob, oy⟩ := Site.exists_large ((eventually_on B).and (eventually_on Y))
    exact this (On.inter o ob) (On.inter o' oy) (Spaced.mono d Set.inter_subset_left) (r.mono Set.inter_subset_right)
  obtain ⟨f, e⟩ := exists_spaced (countable_upTo (g := g) (n := n) r)
  have s := Spaced.blocks d e pos
  change HasZeros v ⊤ (join g B n) (words g Y n (n - i)) _ _
  refine of_top (mem_words h.const) (by positivity) (on_join o g n) (on_words o' ..) e fun a j => ?_
  have l : a * n - (a * i + j * n) ≤ (a - j) * (n - i) := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.sub_sub]; gcongr; omega
  rw [join_join]
  refine (degree_mono (bdl_join_of_bdl b) (mem_words h.const) (mem_words (mem_words h.const)) ((words_words e s o' a _).trans (words_mono le_rfl l))).trans
    ((h.words_le_top o o' s ..).trans_eq ?_)
  have u := unit_pos t
  rw [ht_join b t d o, rk_join d o, sub_sub_cancel, pow_mul']
  push_cast; field

end Grand.HasZeros
