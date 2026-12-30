import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LatticeMeans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.FlagLayers

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Pair Finset
open Tiles (cone sum_inf_chain gauge_sup_le)
open scoped ENNReal NNReal

variable {K F N G Arr B : Type} [OpField K] [OpField F] [Consts K F] {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] (Λ : Degrees K F) (A : Subring F)
  (φ : F →+* Module.End V.R N) {Y Y' Z Z' Z'' : Submodule V.R N}

def Stable (Z : Submodule V.R N) : Prop := ∀ ⦃c x⦄, x ∈ Λ.sec c → Z.map (φ x) ≤ Z

def wordLen (Z Z' : Submodule V.R N) : ℝ≥0∞ := length V (times φ A Z) (times φ A Z')

structure IsGauge (C : ℝ≥0) (q : Submodule V.R N → Submodule V.R N → ℝ) : Prop where
  mem (Z Z' : Submodule V.R N) : q Z Z' ∈ Set.Icc 0 (C * (wordLen A φ Z Z').toReal)
  sub ⦃Z Z' Z'' : Submodule V.R N⦄ : Stable Λ φ Z → Stable Λ φ Z' → Stable Λ φ Z'' → Z' ≤ Z → Z'' ≤ Z' → wordLen A φ Z Z'' ≠ ∞ → q Z Z'' ≤ q Z Z' + q Z' Z''
  onto ⦃Y Y' Z Z' : Submodule V.R N⦄ ⦃c : Module.End V.R N⦄ : Stable Λ φ Y → Stable Λ φ Y' → Stable Λ φ Z → Stable Λ φ Z' → wordLen A φ Y Y' ≠ ∞ → (∀ a, Commute c (φ a)) →
    Y.map c ≤ Z → Y'.map c ≤ Z' → Z ≤ Y.map c ⊔ Z' → q Y Y' - q Z Z' ∈ Set.Icc 0 (C * ((wordLen A φ Y Y').toReal - (wordLen A φ Z Z').toReal))
  congr ⦃Y Y' Z Z' : Submodule V.R N⦄ : word (length V) φ A Y = word (length V) φ A Z → word (length V) φ A Y' = word (length V) φ A Z' → q Y Y' = q Z Z'

variable {Λ A φ}

theorem Stable.sup (h : Stable Λ φ Y) (k : Stable Λ φ Z) : Stable Λ φ (Y ⊔ Z) := fun _ _ m => (Submodule.map_sup ..).trans_le (sup_le_sup (h m) (k m))
theorem Stable.inf (h : Stable Λ φ Y) (k : Stable Λ φ Z) : Stable Λ φ (Y ⊓ Z) := fun _ _ m => (Submodule.map_inf_le _).trans (inf_le_inf (h m) (k m))

theorem Stable.keeps (h : Stable Λ φ Z) {x} (a : Acts Λ A x) : word (length V) φ A Z ≤ (word (length V) φ A Z).comap (φ x) :=
  closure_le_comap <| Gauge.eq_zero _ <| Submodule.map_le_iff_le_comap.2 <| times_le.2 fun b i v j => by
    obtain m | ⟨⟨c, m⟩, comm⟩ := a
    · simpa using mem_times (φ := φ) (L := A) (mul_mem m i) j
    · rw [Submodule.mem_comap, ← Module.End.mul_apply, ((comm b i).map φ).eq]; exact mem_times (φ := φ) (L := A) i (h m ⟨v, j, rfl⟩)

theorem times_map {c : Module.End V.R N} (h : ∀ a, Commute c (φ a)) : times φ A (Z.map c) = (times φ A Z).map c := by
  simp only [times, Submodule.map_iSup, Tiles.map_comm (h _)]

theorem wordLen_le (a : Z ≤ Y ⊔ Z') (b : Y' ≤ Z') : wordLen A φ Z Z' ≤ wordLen A φ Y Y' :=
  (Gauge.mono_left _ ((times_mono le_rfl a).trans_eq times_sup)).trans ((Gauge.sup_self ..).trans_le (Gauge.anti_right _ (times_mono le_rfl b)))

def wordPair (h : wordLen A φ Z Z' ≠ ∞) : Pair N V :=
  ⟨word (length V) φ A Z, word (length V) φ A Z', show length V _ _ ≠ ∞ by rwa [word, word, Gauge.closure_left, Gauge.closure_right]⟩

theorem hi_wordPair (h : wordLen A φ Z Z' ≠ ∞) : (wordPair h).hi = word (length V) φ A Z := rfl

theorem wordPair_le (h : wordLen A φ Y Y' ≠ ∞) (k : wordLen A φ Z Z' ≠ ∞) (a : Y ≤ Z) (b : Y' ≤ Z') : wordPair h ≤ wordPair k := ⟨word_mono le_rfl a, word_mono le_rfl b⟩

theorem len_wordPair (h : wordLen A φ Z Z' ≠ ∞) : (wordPair h).space.len = (wordLen A φ Z Z').toReal := by simp [len_eq, wordPair, word, Gauge.real, wordLen]

variable (R : Rule Arr B) (L : Layout G Arr B) (l : List ℕ) (y : FreeRing G) (x : G → F)

open Classical in
variable (A φ) in
def gaugeOf (Z Z' : Submodule V.R N) : ℝ := if h : wordLen A φ Z Z' ≠ ∞ then R.gauge L l y ((wordPair h).ops (φ <| x ·)) else 0

theorem gaugeOf_eq (h : wordLen A φ Z Z' ≠ ∞) : gaugeOf A φ R L l y x Z Z' = R.gauge L l y ((wordPair h).ops (φ <| x ·)) := dite_eq_left h

theorem gauge_pair {W : Pair N V} (a : W.hi = word (length V) φ A Z) (b : W.lo = word (length V) φ A Z') : R.gauge L l y (W.ops (φ <| x ·)) = gaugeOf A φ R L l y x Z Z' := by
  have h : length V W.hi W.lo ≠ ∞ := W.finite
  rw [a, b, word, word, Gauge.closure_left, Gauge.closure_right] at h
  rw [gaugeOf_eq R L l y x h, eq_of (Q := wordPair h) a b]

variable {L} in
theorem gauge_onto {X W : Ops G V} (v : L.Valid X) (w : L.Valid W) {f} (hom : X.IsHom W .univ f) (small : codim f ≤ 0) :
    R.gauge L l y X - R.gauge L l y W ∈ Set.Icc 0 (R.C ^ l.length * (X.space.len - W.space.len)) := by
  have ker : X.Stable f.ker := Ops.Stable.bot.comap hom
  have size : X.space.dim f.ker = X.space.len - W.space.len := by linarith [codim_eq f, codim_nonneg f]
  let g : ker.quot.M →ₗ[V.R] W.M := f.ker.liftQ f le_rfl
  have same := Ops.IsHom.type_eq (X := ker.quot) (Y := W) (f := g) (fun a m => (Submodule.mkQ_surjective _).forall.2 (hom a m))
    ⟨(codim_comp (P := X.space) (Q := ker.quot.space) f.ker.mkQ g).1.trans small, by rw [ker.len_quot, size, sub_sub_cancel]⟩
  rw [← size, R.gauge_congr w (v.quot ker) one_pos (same.symm.trans (one_smul ..).symm), one_mul]
  exact (R.gauge_exact (v.sub ker) v (v.quot ker) ker.subtype ker.mkQ (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) l y).imp_right
    (·.trans (R.gauge_mem (v.sub ker) l y).2)

theorem codim_le {P Q : Pair N V} {c} (takes : Takes P Q c) : codim (Pair.map takes) ≤ (length V).real Q.hi (P.hi.map c ⊔ Q.lo) := by
  let W : Pair N V := ⟨P.hi.map c, Q.lo, ne_top_of_le_ne_top Q.finite ((length V).mono_left (Submodule.map_le_iff_le_comap.2 takes.1))⟩
  have l : W ≤ Q := ⟨Submodule.map_le_iff_le_comap.2 takes.1, le_rfl⟩
  refine le_trans (sub_le_sub_left (Q.space.dim_mono ?_) _) (codim_incl l).le
  exact Set.range_subset_iff.2 (W.cls_surjective.forall.2 fun ⟨_, v, m, e⟩ => ⟨P.cls ⟨v, m⟩, congrArg Q.cls (Subtype.ext e)⟩)

theorem gaugeOf_congr (a : word (length V) φ A Y = word (length V) φ A Z) (b : word (length V) φ A Y' = word (length V) φ A Z') :
    gaugeOf A φ R L l y x Y Y' = gaugeOf A φ R L l y x Z Z' := by
  have e : wordLen A φ Y Y' = wordLen A φ Z Z' := by
    have := congrArg₂ (length V · ·) a b
    rwa [word, word, word, word, Gauge.closure_left, Gauge.closure_right, Gauge.closure_left, Gauge.closure_right] at this
  by_cases h : wordLen A φ Y Y' ≠ ∞
  exacts [(gaugeOf_eq R L l y x h).trans (gauge_pair R L l y x (W := wordPair h) a b), by rw [gaugeOf, gaugeOf, dite_eq_right h, dite_eq_right (e ▸ h)]]

theorem isHom_map {P Q : Pair N V} {c} (takes : Takes P Q c) {ω : G → Module.End V.R N} (a : ∀ g, ω g ∈ P.ring) (b : ∀ g, ω g ∈ Q.ring) (comm : ∀ g, Commute c (ω g)) :
    (P.ops ω).IsHom (Q.ops ω) .univ (Pair.map takes) := fun g _ => P.cls_surjective.forall.2 fun v => (congrArg (Pair.map takes) (act_cls (a g) v)).trans <|
  .trans (by exact congrArg Q.cls (Subtype.ext (LinearMap.congr_fun (comm g) v.1))) (act_cls (b g) ⟨_, takes.1 v v.2⟩).symm

theorem gauge_pairs {P Q W : Pair N V} {ω : G → Module.End V.R N} (valid : ∀ P : Pair N V, L.Valid (P.ops ω)) (a : ∀ g, ω g ∈ P.ring) (b : ∀ g, ω g ∈ Q.ring)
    (c : ∀ g, ω g ∈ W.ring) (u : P ≤ Q) (v : Q ≤ W) (lo : P.hi = W.lo) (hi : W.hi = Q.hi) : R.gauge L l y (Q.ops ω) ≤ R.gauge L l y (W.ops ω) + R.gauge L l y (P.ops ω) :=
  sub_le_iff_le_add'.1 (R.gauge_exact (valid P) (valid Q) (valid W) (f := incl u) (g := incl v) (fun g _ => incl_act u (a g) (b g)) (fun g _ => incl_act v (b g) (c g))
    (exact_incl u v (lo ▸ (inf_eq_right.2 u.1).symm)) (incl_surjective v (hi.trans_le le_sup_left)) l y).2

variable {L x} in
theorem isGauge (acts : ∀ g, Acts Λ A (x g)) (comm : ∀ m g, L.tag m g ≠ 0 → ∀ a, Commute (x g) (x (L.arr m a))) : IsGauge Λ A φ (R.C ^ l.length) (gaugeOf A φ R L l y x) := by
  have valid (Q : Pair N V) : L.Valid (Q.ops (φ <| x ·)) := Q.valid fun m g n a => (comm m g n a).map φ
  have ring {Z Z'} (h : wordLen A φ Z Z' ≠ ∞) (a : Stable Λ φ Z) (b : Stable Λ φ Z') (g) : φ (x g) ∈ (wordPair h).ring := ⟨a.keeps (acts g), b.keeps (acts g)⟩
  refine ⟨fun Z Z' => ?_, fun Z Z' Z'' a b c p q h => ?_, fun Y Y' Z Z' c a a' b b' h central p q onto => ?_, fun _ _ _ _ => gaugeOf_congr R L l y x⟩
  · by_cases h : wordLen A φ Z Z' ≠ ∞
    · rw [gaugeOf_eq (h := h), ← len_wordPair h, NNReal.coe_pow]; exact R.gauge_mem (valid _) l y
    · rw [show gaugeOf A φ R L l y x Z Z' = 0 from dite_eq_right h]; exact ⟨le_rfl, by positivity⟩
  · have i := ne_top_of_le_ne_top h (wordLen_le le_sup_left q)
    have j := ne_top_of_le_ne_top h (wordLen_le (le_sup_of_le_left p) le_rfl)
    rw [gaugeOf_eq (h := h), gaugeOf_eq (h := i), gaugeOf_eq (h := j)]
    exact gauge_pairs R L l y valid (ring j b c) (ring h a c) (ring i a b) (wordPair_le j h p le_rfl) (wordPair_le h i le_rfl q) (hi_wordPair j)
      ((hi_wordPair i).trans (hi_wordPair h).symm)
  have k : wordLen A φ Z Z' ≠ ∞ := ne_top_of_le_ne_top h ((wordLen_le onto q).trans (by rw [wordLen, times_map central, times_map central]; exact Gauge.map_le ..))
  have span {Y Z : Submodule V.R N} (l : Y.map c ≤ Z) : word (length V) φ A Y ≤ (word (length V) φ A Z).comap c :=
    closure_le_comap (Gauge.eq_zero _ ((times_map central).ge.trans (times_mono le_rfl l)))
  have takes : Takes (wordPair h) (wordPair k) c := ⟨span p, span q⟩
  rw [gaugeOf_eq (h := h), gaugeOf_eq (h := k), ← len_wordPair h, ← len_wordPair k, NNReal.coe_pow]
  exact gauge_onto R l y (valid _) (valid _) (isHom_map takes (ring h a a') (ring k b b') fun _ => central _) <| (codim_le takes).trans_eq <|
    congrArg ENNReal.toReal (a₂ := 0) <| (Gauge.closure_left ..).trans <| Gauge.eq_zero _ <|
    (times_mono le_rfl onto).trans (times_sup.trans_le (sup_le_sup ((times_map central).trans_le (Submodule.map_mono (Gauge.le_closure ..))) (Gauge.le_closure ..)))

variable {C : ℝ≥0} {q : Submodule V.R N → Submodule V.R N → ℝ} {P Q H : ℕ → Submodule V.R N} {r M : ℕ}

theorem IsGauge.le_sum (h : IsGauge Λ A φ C q) (s : ∀ j, Stable Λ φ (Q j)) (anti : Antitone Q) (fin : wordLen A φ (Q 0) (Q M) ≠ ∞) :
    q (Q 0) (Q M) ≤ ∑ j ∈ range M, q (Q j) (Q (j + 1)) := by
  induction M with
  | zero => simpa [wordLen] using (h.mem (Q 0) (Q 0)).2
  | succ n k =>
    grw [sum_range_succ, ← k (ne_top_of_le_ne_top fin (wordLen_le le_sup_left (anti n.le_succ)))]
    exact h.sub (s _) (s _) (s _) (anti n.zero_le) (anti n.le_succ) fin

variable (Λ A φ P Q H r M) in
structure IsFlag : Prop where
  flag (i : ℕ) : Stable Λ φ (P i)
  layer (j : ℕ) : Stable Λ φ (Q j) ∧ Stable Λ φ (H j)
  mono : Monotone P
  spans (j : ℕ) : H j ⊔ Q (j + 1) = Q j
  bot : P 0 = Q M
  top : P r = Q 0
  le (i : ℕ) : P i ≤ Q 0
  finite (j : ℕ) : length V (Q 0) (Q j) ≠ ∞ ∧ wordLen A φ (Q 0) (Q j) ≠ ∞ ∧ wordLen A φ (H j) (H j ⊓ Q (j + 1)) ≠ ∞

variable (P Q H) in
def induced (i j : ℕ) : Submodule V.R N := H j ⊓ (P i ⊔ Q (j + 1))

namespace IsFlag

variable (h : IsFlag Λ A φ P Q H r M)
include h

theorem anti : Antitone Q := antitone_nat_of_succ_le fun j => le_sup_right.trans (h.spans j).le
theorem stable (i j) : Stable Λ φ (induced P Q H i j) := (h.layer j).2.inf ((h.flag i).sup (h.layer _).1)

theorem induced_sup (i j) : induced P Q H i j ⊔ Q (j + 1) = P i ⊓ Q j ⊔ Q (j + 1) := by
  rw [induced, sup_comm, ← sup_inf_assoc_of_le _ le_sup_right, sup_comm, h.spans, inf_comm, sup_comm, sup_inf_assoc_of_le _ (h.anti j.le_succ), sup_comm]

theorem cones_le {n c b} (m : c ∈ Λ.sec n) (k : ∀ j, cone (length V) (φ c) (Q j) (Q (j + r)) ≤ b) :
    ∑ i ∈ range r, ∑ j ∈ range M, cone (length V) (φ c) (induced P Q H (i + 1) j) (induced P Q H i j) ≤ (M + r) * b := by
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_).trans (Tiles.sum_cells_le _ h.mono h.anti (h.flag · m) (fun j => (h.layer j).1 m)
    (fun i j => ne_top_of_le_ne_top (h.finite j).1 (Gauge.mono_left _ (h.anti i.zero_le))) k M)
  refine (Gauge.anti_right _ (Y' := induced P Q H (i + 1) j ⊓ ((induced P Q H (i + 1) j).map (φ c) ⊔ (P i ⊔ Q (j + 1)))) ?_).trans ?_
  · rw [inf_comm, sup_inf_assoc_of_le _ (h.stable _ _ m), inf_comm]; exact sup_le_sup_left (inf_le_inf_right _ inf_le_left) _
  rw [Gauge.self_inf]
  refine (Gauge.mono _ (le_sup_left.trans (h.induced_sup ..).le) (sup_le ?_ le_sup_right)).trans (gauge_sup_le (le_sup_of_le_right le_sup_right))
  exact (Submodule.map_mono (le_sup_left.trans (h.induced_sup ..).ge)).trans ((Submodule.map_sup ..).trans_le (sup_le_sup_left (le_sup_of_le_right ((h.layer _).1 m)) _))

theorem sum_layers : ∑ i ∈ range r, ∑ j ∈ range M, wordLen A φ (P (i + 1) ⊓ Q j ⊔ Q (j + 1)) (P i ⊓ Q j ⊔ Q (j + 1)) = wordLen A φ (Q 0) (Q M) := by
  refine sum_comm.trans <| (sum_congr rfl fun j _ => ?_).trans ((length V).sum_chain (X := (times φ A <| Q ·)) (fun _ _ l => times_mono le_rfl (h.anti l)) M)
  refine ((length V).sum_chain' (show Monotone fun i => times φ A (P i ⊓ Q j ⊔ Q (j + 1)) from fun _ _ l => times_mono le_rfl (by grw [h.mono l])) r).trans ?_
  rw [h.top, h.bot, inf_eq_right.2 (h.anti j.zero_le), sup_eq_left.2 (h.anti j.le_succ), sup_eq_right.2 (inf_le_left.trans (h.anti (mem_range.1 ‹_›)))]

theorem le_words : wordLen A φ (Q 0) (Q M) ≤ ∑ i ∈ range r, ∑ j ∈ range M, wordLen A φ (induced P Q H (i + 1) j) (induced P Q H i j) :=
  h.sum_layers.ge.trans <| sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    wordLen_le ((h.induced_sup ..).ge.trans (sup_le_sup_left le_sup_right _)) (le_sup_left.trans (h.induced_sup ..).le)

theorem le_induced (g : IsGauge Λ A φ C q) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (pure : length V (Q 0) (Q M) ≤ wordLen A φ (Q 0) (Q M) + .ofReal x)
    (top : ∀ j, length V (times φ A (Q j)) (Q j ⊔ times φ A (Q (j + 1))) ≤ .ofReal y) (whole : ∀ i, length V (times φ A (P i)) (P i ⊔ times φ A (Q M)) ≤ .ofReal x) :
    ∑ i ∈ range r, q (P (i + 1)) (P i) ≤ ∑ i ∈ range r, ∑ j ∈ range M, q (induced P Q H (i + 1) j) (induced P Q H i j) + C * (x + r * (x + (x + M * y))) := by
  have y1 : 0 ≤ M * y := by positivity
  have x1 : 0 ≤ x + (x + M * y) := by positivity
  let Y (i j) := P i ⊓ Q j
  let W := wordLen A φ
  have lv (j) := (h.layer j).1
  have lat (i j) : Stable Λ φ (Y i j) := (h.flag i).inf (lv j)
  have low (i) : Q M ≤ P i := h.bot.ge.trans (h.mono i.zero_le)
  have fin {Z Z'} (a : Z ≤ Q 0) (b : Q M ≤ Z') : W Z Z' ≠ ∞ := ne_top_of_le_ne_top (h.finite M).2.1 (wordLen_le (le_sup_of_le_left a) b)
  have mid (i) {j} (l : j ∈ range M) := fin (Z := Y (i + 1) j) (Z' := Y i j ⊔ Y (i + 1) (j + 1)) (inf_le_left.trans (h.le _)) (le_sup_of_le_left (le_inf (low i) (h.anti (mem_range.1 l).le)))
  have one (i j) (l : j ∈ range M) : q (Y (i + 1) j ⊔ P i) (Y (i + 1) (j + 1) ⊔ P i) ≤ q (induced P Q H (i + 1) j) (induced P Q H i j) +
      C * ((W (Y (i + 1) j) (Y i j ⊔ Y (i + 1) (j + 1))).toReal - (W (Y (i + 1) j ⊔ Q (j + 1)) (Y i j ⊔ Q (j + 1))).toReal) := by
    have incl {Y Y' Z Z'} (a b c d e) := @g.onto Y Y' Z Z' .id a b c d e fun _ => .one_left _
    simp only [Submodule.map_id] at incl
    linarith [(incl (lat _ _) ((lat _ _).sup (lat _ _)) ((lat (i + 1) j).sup (h.flag i)) ((lat (i + 1) (j + 1)).sup (h.flag i)) (mid i l) le_sup_left
        (sup_le (le_sup_of_le_right inf_le_left) le_sup_left) (sup_le_sup_left le_sup_right _)).1,
      (incl (lat _ _) ((lat _ _).sup (lat _ _)) ((lat (i + 1) j).sup (lv (j + 1))) ((lat i j).sup (lv (j + 1))) (mid i l) le_sup_left (sup_le_sup_left inf_le_right _)
        (sup_le_sup_left le_sup_right _)).2,
      (incl (h.stable (i + 1) j) (h.stable i j) ((lat (i + 1) j).sup (lv (j + 1))) ((lat i j).sup (lv (j + 1)))
        (ne_top_of_le_ne_top (h.finite j).2.2 (wordLen_le (le_sup_of_le_left inf_le_left) (inf_le_inf_left _ le_sup_right))) (le_sup_left.trans (h.induced_sup ..).le)
        (le_sup_left.trans (h.induced_sup ..).le) ((h.induced_sup ..).ge.trans (sup_le_sup_left le_sup_right _))).1]
  have split (Z Y : Submodule V.R N) : length V (times φ A Z) Y = length V Z Y + length V (times φ A Z) (Z ⊔ Y) := by rw [← Gauge.sup_left, sup_of_le_right (le_times A.one_mem)]
  have inner (Z Y : Submodule V.R N) : length V Z Y = length V Z (times φ A Y) + length V (Z ⊓ times φ A Y) Y := by rw [← Gauge.inf_right, inf_of_le_right (le_times A.one_mem)]
  have chain {Z : ℕ → Submodule V.R N} (a : Antitone Z) : ∑ j ∈ range M, W (Z j) (Z (j + 1)) = W (Z 0) (Z M) :=
    (length V).sum_chain (X := (times φ A <| Z ·)) (fun _ _ l => times_mono le_rfl (a l)) M
  have impure : ∑ j ∈ range M, length V (Q j ⊓ times φ A (Q (j + 1))) (Q (j + 1)) ≤ .ofReal (x + M * y) := by
    have := sum_le_sum (s := range M) fun j _ => show W (Q j) (Q (j + 1)) + length V (Q j ⊓ times φ A (Q (j + 1))) (Q (j + 1)) ≤ length V (Q j) (Q (j + 1)) + .ofReal y by
      unfold W wordLen; grw [split, top, add_right_comm, ← inner]
    grw [sum_add_distrib, sum_add_distrib, Gauge.sum_chain _ h.anti, chain h.anti, pure, add_assoc, sum_const, ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add x0 (nsmul_nonneg y0 _)] at this
    simpa only [card_range, nsmul_eq_mul] using ENNReal.le_of_add_le_add_left (h.finite M).2.1 this
  have each (i) : ∑ j ∈ range M, W (Y (i + 1) j) (Y i j ⊔ Y (i + 1) (j + 1)) ≤ .ofReal (x + (x + M * y)) + length V (P (i + 1)) (P i) := by
    have := sum_le_sum (s := range M) fun j _ => show length V (P i ⊓ Q j) (Q (j + 1)) + W (Y (i + 1) j) (Y i j ⊔ Y (i + 1) (j + 1)) ≤
        W (Y (i + 1) j) (Y (i + 1) (j + 1)) + length V (Q j ⊓ times φ A (Q (j + 1))) (Q (j + 1)) by
      have e := (length V).sup_left (times φ A (Y i j)) (times φ A (Y (i + 1) j)) (times φ A (Y (i + 1) (j + 1)))
      rw [← times_sup, ← times_sup, sup_eq_right.2 (inf_le_inf_right _ (h.mono i.le_succ))] at e
      rw [inner, add_right_comm]
      exact add_le_add (e.ge.trans' (add_le_add_left (Gauge.mono _ (le_times A.one_mem) (times_mono le_rfl inf_le_right)) _)) (Gauge.mono_left _ (inf_le_inf_right _ inf_le_right))
    rw [sum_add_distrib, sum_add_distrib, sum_inf_chain h.anti (h.le i), chain (Z := Y (i + 1)) fun _ _ l => inf_le_inf_left _ (h.anti l)] at this
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (h.finite M).1 (Gauge.mono_left _ (h.le i))) (this.trans ?_)
    simp only [Y, inf_eq_left.2 (h.le _), inf_eq_right.2 (low _), W, wordLen]
    grw [split, whole, impure, Gauge.anti_right _ (le_times (Z := Q M) A.one_mem), ← Gauge.add_of_le _ (h.mono i.le_succ) (low i), ENNReal.ofReal_add (q := x + _) x0 (by positivity)]
    exact le_of_eq (by ring)
  have total := sum_le_sum fun i (_ : i ∈ range r) => each i
  grw [sum_add_distrib, Gauge.sum_chain' _ h.mono, h.top, h.bot, pure, sum_const, ← ENNReal.ofReal_nsmul, add_comm, add_assoc, ← ENNReal.ofReal_add x0 (nsmul_nonneg x1 _)] at total
  have real {f : ℕ → ℕ → ℝ≥0∞} (p : ∑ i ∈ range r, ∑ j ∈ range M, f i j ≠ ∞) : (∑ i ∈ range r, ∑ j ∈ range M, f i j).toReal = ∑ i ∈ range r, ∑ j ∈ range M, (f i j).toReal := by
    simp only [← sum_product'] at p ⊢; exact ENNReal.toReal_sum (ENNReal.sum_ne_top.1 p)
  have le := ENNReal.toReal_le_add total (h.finite M).2.1 ENNReal.ofReal_ne_top
  rw [real (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(h.finite M).2.1, ENNReal.ofReal_ne_top⟩) total), ← h.sum_layers, real (h.sum_layers.trans_ne (h.finite M).2.1),
    ENNReal.toReal_ofReal (add_nonneg x0 (nsmul_nonneg x1 _)), card_range, nsmul_eq_mul] at le
  have := sum_le_sum fun i (_ : i ∈ range r) => (g.le_sum (Q := (Y (i + 1) · ⊔ P i)) (M := M) (fun j => (lat _ j).sup (h.flag i))
    (fun _ _ l => sup_le_sup_right (inf_le_inf_left _ (h.anti l)) _) (fin (sup_le inf_le_right (h.le i)) (le_sup_of_le_right (low i)))).trans (sum_le_sum (one i))
  simp only [show ∀ i, Y (i + 1) 0 ⊔ P i = P (i + 1) from fun i => by simp [Y, h.le, h.mono i.le_succ], show ∀ i, Y (i + 1) M ⊔ P i = P i from fun i => by simp [Y, low],
    sum_add_distrib, ← mul_sum, sum_sub_distrib] at this
  linarith [mul_le_mul_of_nonneg_left le C.coe_nonneg]

end IsFlag

end FormsAsCovers.Summit.Far.Boxes
