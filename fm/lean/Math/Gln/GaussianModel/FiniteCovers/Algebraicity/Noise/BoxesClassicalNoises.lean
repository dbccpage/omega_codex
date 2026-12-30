import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Layer
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.CellsProgressions
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.TameIntegers
open scoped FiniteCoverTheory.Flags

noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter
open scoped Pointwise

theorem FiniteCoverTheory.Shtuka₂.System.sheared_read_le (S : System) {Ω A : Type} [Finite Ω] [Nonempty Ω] [AddCommGroup A] [Finite A]
    {q : Setoid Ω} {q' : Setoid A} (h : IsEquipartitionReading q) (h' : IsEquipartitionReading q') {f : Ω → A} {k : ℕ}
    (few : ∀ x y, (Quotient.mk q' '' {z | ∃ x' y', q x' x ∧ q' y' y ∧ z = y' + f x'}).ncard ≤ k) :
    S.sheared f (S.read q) (S.read q') ^ 2 ≤ 2e8 * Real.log k := by
  let F (z : Ω × A) := (Quotient.mk q z.1, Quotient.mk q' (z.2 + f z.1))
  let G (z : Ω × A) := (Quotient.mk q z.1, Quotient.mk q' z.2)
  have eG : Setoid.ker G = q.prod q' := Setoid.ext fun _ _ => Prod.ext_iff.trans (and_congr Quotient.eq Quotient.eq)
  have eF : Setoid.ker F = (q.prod q').comap (DivisibilityMarkings.gate (-f ·)).symm :=
    Setoid.ext fun _ _ => by simp [Setoid.ker_def, F, Quotient.eq, Setoid.prod_apply, Setoid.comap_rel]
  have := S.dist_read_le_sqrt_log_of_entropy_eq (f := F) (g := G) (m := k) (eF ▸ (h.prod h').comap _) (eG ▸ h.prod h') (by rw [eF, eG, ent_comap]) fun z => by
    refine (Set.ncard_le_ncard ?_).trans ((Set.ncard_image_le (f := Prod.mk (Quotient.mk q z.1))).trans (few z.1 z.2))
    rintro _ ⟨w, e, rfl⟩
    obtain ⟨a, b⟩ := Prod.ext_iff.1 e
    exact ⟨_, ⟨_, ⟨w.1, w.2, Quotient.exact a, Quotient.exact b, rfl⟩, rfl⟩, Prod.ext a.symm rfl⟩
  rw [eF, eG, ← S.move_read _ (h.prod h'), ← S.oplus_read h h'] at this
  rw [← S.sheared_neg]
  refine (pow_le_pow_left₀ dist_nonneg this 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

namespace FiniteCoverTheory.DivisibilityMarkings

def Slices.rays {S : System} (s : Slices S) {A J : Type} [AddCommGroup A] [Fintype J] (α : J → A) (W : J → ℝ) : S.Flag A :=
  let d (j) := ⌊Real.exp (W j)⌋₊ + 1
  s.push 1 (fun x : J → ZMod (Nat.card A * ∏ j, d j) => ∑ j, (x j).val • α j)
    (S.read (boxCells (.refl _) d) + S.whole _ (-1)) 0

@[irreducible] def Slices.ray {S : System} (s : Slices S) {A : Type} [AddCommGroup A] (α : A) (W : ℝ) : S.Flag A :=
  s.rays (fun _ : Unit => α) fun _ => W

variable {I : Index}

theorem log_floor_exp (W : ℝ) : Real.log (⌊Real.exp W⌋₊ + 1 : ℕ) ∈ Set.Icc (max W 0) (max W 0 + 1) := by
  refine ⟨max_le ((Real.le_log_iff_exp_le (by positivity)).2 (by simpa using (Nat.lt_floor_add_one _).le))
    (Real.log_natCast_nonneg _), (Real.log_le_iff_le_exp (by positivity)).2 ?_⟩
  rw [Real.exp_add, Nat.cast_succ]
  nlinarith [Nat.floor_le (Real.exp_pos W).le, Real.exp_le_exp.2 (le_max_left W 0), Real.one_le_exp (le_max_right W 0),
    Real.add_one_le_exp 1]

namespace Fibre
variable {φ ψ : Fibre I} {Ω : Space I} {A B : FinAb I} {s t : ∀ i, Set (A i)} {Y Z : φ.State A}

def read (φ : Fibre I) (Ω : Space I) (q : ∀ i, Setoid (Ω i)) : φ.Flag Ω := φ.cls Ω fun i => (φ.S i).read (q i)

section
variable {q : ∀ i, Setoid (Ω i)} (h : ∀ i, IsEquipartitionReading (q i))
include h

theorem is_read : (φ.read Ω q).RepresentsFlag fun i => (φ.S i).read (q i) := by
  refine Tame.is ⟨Ω.tame.of_le (.of_forall fun i => ?_), by simpa [(φ.S _).len_read (h _)] using I.tiny_zero⟩
  have := I.U_pos i
  rw [abs_of_nonneg (by positivity), (φ.S i).size_read_sq (h i), (h i).ent_eq]
  have : Nonempty (Quotient (q i)) := ⟨⟦Classical.arbitrary _⟧⟩
  gcongr
  exacts [mod_cast Nat.card_pos, Nat.card_le_card_of_surjective _ Quotient.mk_surjective]

theorem pair_read_one (b : I.K) : (φ.read Ω q).pair (φ.one Ω b) = -b * (φ.read Ω q).pair (φ.read Ω q) :=
  ((is_read h).pair (is_one b.is_out)).unique (b.is_out.neg.mul (is_read h).size) (.of_forall fun i => by
    rw [(φ.S i).pair_read_whole _ (h i), (φ.S i).size_read_sq (h i), mul_div_assoc])

theorem mor_read {q' : ∀ i, Setoid (A i)} (h' : ∀ i, IsEquipartitionReading (q' i)) {f : ∀ i, Ω i → A i} {k : I → ℕ}
    (tiny : I.Tiny fun i => Real.log (k i) / I.U i) (few : ∀ᶠ i in I.𝒰, ∀ x y,
      (Quotient.mk (q' i) '' {z | ∃ x' y', q i x' x ∧ q' i y' y ∧ z = y' + f i x'}).ncard ≤ k i) :
    Flag.Mor f (φ.read Ω q) (φ.read A q') := by
  rw [(is_read h).mor_iff (is_read h')]
  refine ((I.tame_const 2e8).mul_tiny tiny).of_le (few.mono fun i k => ?_)
  have := I.U_pos i
  rw [abs_of_nonneg (by positivity), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((φ.S i).sheared_read_le (h i) (h' i) k) this.le

end

@[simp] theorem read_top : φ.read Ω (fun _ => ⊤) = 0 := (is_read fun _ => isReading_top).unique (by simpa using Flag.is_zero)

@[simp] theorem read_bot : φ.read Ω (fun _ => ⊥) = φ.one Ω (-1) :=
  (is_read fun _ => isReading_bot).unique (by simpa using is_one I.is_one.neg)

theorem mor_read_zero {q : ∀ i, Setoid (Ω i)} (h : ∀ i, IsEquipartitionReading (q i)) (f : ∀ i, Ω i → A i) : Flag.Mor f (φ.read Ω q) 0 := by
  rw [← read_top]
  refine mor_read h (fun _ => isReading_top) (k := 1) (by simpa using I.tiny_zero) (.of_forall fun i x y => ?_)
  exact (Set.ncard_le_one).2 fun _ ⟨_, _, a⟩ _ ⟨_, _, b⟩ => a ▸ b ▸ Quotient.sound trivial

def State.Receives (Y : φ.State A) (s : ∀ i, Set (A i)) : Prop :=
  ∀ (Ω : Space I) (f : ∀ i, Ω i → A i), (∀ᶠ i in I.𝒰, ∀ x, f i x ∈ s i) → Flag.Mor f (φ.one Ω 1) Y.flag

def State.Spans (Y : φ.State A) (s : ∀ i, Set (A i)) : Prop := ∀ Z, Y ≤ Z ↔ Z.Receives s

namespace State

theorem Receives.mono (h : Y.Receives s) (le : Y ≤ Z) (k : ∀ᶠ i in I.𝒰, t i ⊆ s i) : Z.Receives t := fun Ω f m =>
  Flag.Mor.comp (g := .id A) (le_iff_mor.1 le) (h Ω f ((k.and m).mono fun _ k x => k.1 (k.2 x)))

theorem receives_one : Receives (1 : φ.State A) s := fun _ f _ => Flag.mor_one f le_rfl

theorem receives_of_tiny (h : I.Tiny fun i => Real.log (s i).ncard / I.U i) : Y.Receives s := by
  refine Receives.mono (Y := ⊥) (s := s) (fun Ω f m => ?_) bot_le (by simp)
  have := mor_read (φ := φ) (f := f) (fun _ => isReading_top) (fun _ => isReading_bot) h (m.mono fun i m x y =>
    (Set.ncard_image_le (Set.toFinite _)).trans <| (Set.ncard_le_ncard (t := (y + ·) '' s i)
      (by rintro _ ⟨x', y', -, rfl : y' = y, rfl⟩; exact ⟨_, m x', rfl⟩)).trans (Set.ncard_image_le (Set.toFinite _)))
  simpa using this.sum (Flag.mor_one f (le_refl 1))

theorem Receives.add (h : Y.Receives s) (k : Y.Receives t) : Y.Receives fun i => s i + t i := fun Ω f m => by
  choose! a ha b hb e using fun i x (m : f i x ∈ s i + t i) => m
  exact ((h Ω a (m.mono fun i m x => ha i x (m x))).add (k Ω b (m.mono fun i m x => hb i x (m x)))).congr
    (m.mono fun i m x => e i x (m x))

theorem Receives.neg (h : Y.Receives s) : Y.Receives fun i => -s i := fun Ω f m => by
  simpa using (h Ω (fun i x => -f i x) m).neg

theorem Receives.sub (h : Y.Receives s) (k : Y.Receives t) : Y.Receives fun i => s i - t i := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Receives.map (h : Y.Receives s) (f : A.Hom B) : (Y.map f).Receives fun i => f i '' s i := fun Ω g m => by
  choose! a ha e using fun i x (m : g i x ∈ f i '' s i) => m
  exact ((mor_iff.2 le_rfl).comp (h Ω a (m.mono fun i m x => ha i x (m x)))).congr (m.mono fun i m x => e i x (m x))

theorem Receives.pull {f : A.Hom B} {Z : φ.State B} (h : Y.Receives s) (k : Z.Receives fun i => f i '' s i) :
    (Y.pull f Z).Receives s := fun Ω g m => by
  obtain ⟨a, a0, la⟩ := Y.exists_le_smul_one
  obtain ⟨b, -, lb⟩ := Z.exists_le_smul_one
  have e := graph_gate_add_eq_pull_oplus_sup f (le_max_of_le_left a0) (la.trans (smul_le_smul (le_max_left a b) le_rfl))
    (lb.trans (smul_le_smul (le_max_right a b) le_rfl))
  have p := (mor_iff (Y := Y.prod Z) (f := (FinAb.Hom.fst A B).prod (f.coprod (.id B))).2 le_rfl).comp
    ((h Ω g m).prod (k Ω (fun i x => f i (g i x)) (m.mono fun _ m x => ⟨_, m x, rfl⟩)).neg)
  rw [flag_shear] at p
  have o (c) := (Flag.mor_inl (φ := φ) (B := B) (X := 0)).2 (Flag.mor_one g (le_refl c))
  have := ((p.congr (by simp)).sum (o (max a b))).sum (o (-max a b))
  rw [e, Flag.mor_inl] at this
  simpa using this

theorem Receives.inf (h : Y.Receives s) (k : Z.Receives s) : (Y ⊓ Z).Receives s := by
  simpa using h.pull (f := .id A) (by simpa using k)

theorem Receives.sum {J : I → Type} [∀ i, Nonempty (J i)] {T : ∀ i, Finset (J i)} (few : I.Tame fun i => (T i).card)
    {s : ∀ i, J i → Set (A i)} (h : ∀ j : ∀ i, J i, (∀ᶠ i in I.𝒰, j i ∈ T i) → Y.Receives fun i => s i (j i)) :
    Y.Receives fun i => ∑ j ∈ T i, s i j := fun Ω f m => by
  classical
  choose! g hg e using fun i x (m : f i x ∈ ∑ j ∈ T i, s i j) => (Set.mem_finsetSum ..).1 m
  have iff (f) := (is_one (Ω := Ω) I.is_one).mor_iff (f := f) Y.flag.is_out
  let d (i j) := (φ.S i).sheared (g i · j) ((φ.S i).whole (Ω i) (-1)) (Y.flag.out i)
  obtain ⟨t, tiny, -, le⟩ := Index.tiny_uniform (I := I) (e := fun i j => if j ∈ T i then d i j ^ 2 / I.U i else 0) fun j => by
    rcases I.𝒰.em fun i => j i ∈ T i with k | k
    · exact ((iff _).1 (h j k Ω (fun i x => g i x (j i)) ((m.and k).mono fun i m x => hg i x (m.1 x) m.2))).mono
        (k.mono fun i k => by simp [k, d])
    · exact I.tiny_zero.mono (k.mono fun i k => by simp [k])
  refine (iff _).2 ((few.mul_tiny (few.mul_tiny tiny)).of_le ?_)
  filter_upwards [m, le] with i m le
  have := I.U_pos i
  rw [abs_of_nonneg (by positivity), show f i = _ from funext fun x => (e i x (m x)).symm]
  calc _ ≤ (T i).card * (∑ j ∈ T i, d i j ^ 2) / I.U i := div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ dist_nonneg ((φ.S i).sheared_sum_le ..) 2).trans sq_sum_le_card_mul_sum_sq) this.le
    _ ≤ _ := by
      rw [mul_div_assoc, Finset.sum_div, ← nsmul_eq_mul _ (t i)]
      gcongr
      exact Finset.sum_le_card_nsmul _ _ _ fun j m => (le_abs_self _).trans (by simpa [m] using le j)

theorem Receives.red (r : ∀ i, (φ.S i).Hom (ψ.S i)) (h : Y.Receives s) : (Y.red r).Receives s := fun Ω f m => by
  simpa using (h Ω f m).red r

theorem Spans.receives (h : Y.Spans s) : Y.Receives s := (h Y).1 le_rfl
theorem Spans.le (h : Y.Spans s) (k : Z.Receives t) (sub : ∀ᶠ i in I.𝒰, s i ⊆ t i) : Y ≤ Z := (h Z).2 (k.mono le_rfl sub)
theorem Spans.unique (h : Y.Spans s) (k : Z.Spans s) : Y = Z := eq_of_forall_ge_iff fun X => (h X).trans (k X).symm

theorem Spans.congr (h : Y.Spans s) (e : ∀ᶠ i in I.𝒰, s i = t i) : Y.Spans t := fun _ =>
  ⟨fun le => h.receives.mono le (e.mono fun _ => Eq.ge), fun k => h.le k (e.mono fun _ => Eq.le)⟩

theorem Spans.map (h : Y.Spans s) (f : A.Hom B) : (Y.map f).Spans fun i => f i '' s i := fun _ =>
  ⟨fun le => (h.receives.map f).mono le (by simp), fun k => (le_pull_iff.1 ((h _).2 (h.receives.pull k))).2⟩

end State

structure _root_.FiniteCoverTheory.DivisibilityMarkings.IsCells (q : ∀ i, Setoid (A i)) : Prop where
  reading (i) : IsEquipartitionReading (q i)
  few : ∃ k : I → ℕ, (I.Tiny fun i => Real.log (k i) / I.U i) ∧
    ∀ i y, (Quotient.mk (q i) '' ({y} + cellDiffs (q i) + cellDiffs (q i))).ncard ≤ k i

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.isCells_leftRel (H : ∀ i, AddSubgroup (A i)) : IsCells fun i => QuotientAddGroup.leftRel (H i) := by
  refine ⟨fun _ => isReading_leftRel _, 1, by simpa using I.tiny_zero, fun i y =>
    (Set.ncard_le_ncard (t := {Quotient.mk _ y}) ?_).trans (Set.ncard_singleton _).le⟩
  rw [cellDiffs_leftRel]
  rintro _ ⟨_, ⟨_, ⟨y, rfl, a, ha, rfl⟩, b, hb, rfl⟩, rfl⟩
  exact (Quotient.sound (QuotientAddGroup.leftRel_apply.2 (by simpa [add_assoc] using (H i).add_mem ha hb))).symm

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.isCells_boxCells {J : I → Type} [∀ i, Fintype (J i)] (few : I.Tame fun i => Fintype.card (J i)) {N : I → ℕ}
    [∀ i, NeZero (N i)] (e : ∀ i, A i ≃+ (J i → ZMod (N i))) {d : ∀ i, J i → ℕ} (h : ∀ i j, d i j ∣ N i) :
    IsCells fun i => boxCells (e i) (d i) :=
  ⟨fun i => boxCells_isReading _ (h i), _, by simpa using (few.mul (I.tame_const (Real.log 5))).div_U, fun i => ncard_boxCells_image_le_five_pow _ (h i)⟩

section
variable {q : ∀ i, Setoid (A i)} (h : IsCells q)
include h

theorem mor_cells {p : ∀ i, Setoid (Ω i)} (hp : ∀ i, IsEquipartitionReading (p i)) {f : ∀ i, Ω i → A i}
    (k : ∀ᶠ i in I.𝒰, ∀ x, ∃ a, ∀ x', p i x' x → f i x' - a ∈ cellDiffs (q i)) :
    Flag.Mor f (φ.read Ω p + φ.one Ω 1) (φ.read A q + φ.one A 1) := by
  obtain ⟨n, tiny, few⟩ := h.few
  refine (mor_read hp h.reading tiny (k.mono fun i k x y => ?_)).sum (Flag.mor_one f le_rfl)
  obtain ⟨a, k⟩ := k x
  refine (Set.ncard_le_ncard (Set.image_mono ?_)).trans (few i (y + a))
  rintro _ ⟨x', y', hx, hy, rfl⟩
  exact ⟨_, ⟨_, rfl, _, ⟨y', y, hy, rfl⟩, rfl⟩, _, k x' hx, by beta_reduce; abel⟩

private theorem pair_cells (b : I.K) :
    (φ.read A q + φ.one A 1).pair (φ.one A b) = b * (A.size - (φ.read A q).pair (φ.read A q)) := by
  have a (c) := Flag.le_pair_add (φ.read A q) (φ.one A 1) (φ.one A c)
  have s := Flag.le_pair_add (φ.one A b) (φ.one A (-b)) (φ.read A q + φ.one A 1)
  simp only [Flag.one_add_one, add_neg_cancel, Flag.one_zero, Flag.pair_comm _ (_ + _), Flag.pair_zero] at s
  simp only [pair_read_one h.reading, Flag.pair_one] at a
  linarith [a b, a (-b)]

variable (φ) in
def cells : φ.State A where
  flag := φ.read A q + φ.one A 1
  nonneg := by
    simpa using mor_cells (φ := φ) h (Ω := A) (fun _ => isReading_bot) (f := fun _ x => x)
      (.of_forall fun i x => ⟨x, fun _ (e : _ = x) => by simp [e, zero_mem_cellDiffs]⟩)
  isState := by
    refine ⟨mor_cells h h.reading (.of_forall fun i x => ⟨x, fun x' e => ⟨x', x, e, rfl⟩⟩), ⟨1, ?_, ?_⟩, ?_⟩
    · refine Flag.Mor.comp (g := .id A) (mor_cells (φ := φ) h (Ω := A) (fun _ => isReading_bot)
        (.of_forall fun i x => ⟨x, fun _ (e : _ = x) => by simp [e, zero_mem_cellDiffs]⟩)) ?_
      rw [read_bot, Flag.one_add_one]
      exact Flag.mor_one _ (by simp)
    · simpa using (mor_read_zero (φ := φ) h.reading (A := A) fun _ x => x).sum (Flag.mor_one _ (le_refl 1))
    · rw [pair_cells h, pair_cells h]
      ring

theorem is_cells : (φ.cells h).RepresentsState fun i => (((φ.S i).read (q i)) + ((φ.S i).whole (A i) (-1))) :=
  (is_read h.reading).add (is_one I.is_one)

theorem receives_cells : (φ.cells h).Receives fun i => cellDiffs (q i) := fun Ω f m => by
  simpa [cells] using mor_cells (φ := φ) h (fun _ => isReading_top) (f := f) (m.mono fun i m _ => ⟨0, fun x _ => by simpa using m x⟩)

theorem spans_cells : (φ.cells h).Spans fun i => cellDiffs (q i) := fun Z => by
  refine ⟨fun le => (receives_cells h).mono le (by simp), fun k => State.le_iff_mor.2 ?_⟩
  let high (i) (x : A i) := (Quotient.mk (q i) x).out
  have a := (mor_read_zero (φ := φ) h.reading _).sum
    (k A (fun i x => x - high i x) (.of_forall fun i x => ⟨x, _, (q i).symm (Quotient.mk_out x), rfl⟩))
  have b := (mor_read (φ := φ) (A := A) h.reading (fun _ => isReading_bot) (f := high) (k := 1) (by simpa using I.tiny_zero)
    (.of_forall fun i x y => (Set.ncard_le_ncard (t := {Quotient.mk _ (y + high i x)}) (by
      rintro _ ⟨_, ⟨x', y', hx, rfl : y' = y, rfl⟩, rfl⟩
      simp only [high, Quotient.sound hx, Set.mem_singleton_iff])).trans (Set.ncard_singleton _).le)).sum (Flag.mor_one _ (le_refl 1))
  rw [read_bot, Flag.one_add_one, neg_add_cancel, Flag.one_zero] at b
  rw [zero_add] at a
  exact (a.add (Flag.Mor.comp (g := .id A) Z.nonneg b)).congr (by simp)

theorem isSelfPairedNoise_cells : (φ.cells h).IsSelfPairedStateNoise := by
  refine ⟨(spans_cells h 1).2 State.receives_one, (Flag.pair_add_add ..).trans (Eq.trans ?_ (pair_cells h 1).symm)⟩
  rw [pair_read_one h.reading, Flag.pair_one]
  ring

theorem is_dim_cells : I.IsTameRepresentative (fun i => Real.log (Nat.card {y // q i 0 y}) / I.U i) (φ.cells h).dim := by
  rw [show (φ.cells h).dim = _ from pair_cells h 1, one_mul]
  refine (A.tame.is.sub (is_read h.reading).size).congr (.of_forall fun i => ?_)
  have e := (h.reading i).card_eq 0
  have ne := mul_ne_zero_iff.1 (e ▸ Nat.card_pos.ne')
  rw [(φ.S i).size_read_sq (h.reading i), (h.reading i).ent_eq, e, Nat.cast_mul, Real.log_mul (mod_cast ne.1) (mod_cast ne.2)]
  ring

@[simp] theorem red_cells (r : ∀ i, (φ.S i).Hom (ψ.S i)) : (φ.cells h).red r = ψ.cells h :=
  (State.eq_of_dim_le ((spans_cells h _).2 ((receives_cells h).red r))
    (by rw [State.dim_red, (is_dim_cells (φ := φ) h).unique (is_dim_cells (φ := ψ) h) (by simp)])).symm

end

theorem exists_cells (φ : Fibre I) {q : ∀ i, Setoid (A i)} (h : IsCells q) : ∃ Y : φ.State A, Y.IsSelfPairedStateNoise ∧
    (Y.RepresentsState fun i => (((φ.S i).read (q i)) + ((φ.S i).whole (A i) (-1)))) ∧ Y.Spans fun i => cellDiffs (q i) :=
  ⟨_, isSelfPairedNoise_cells h, is_cells h, spans_cells h⟩

theorem cells_leftRel (H : ∀ i, AddSubgroup (A i)) : φ.cells (isCells_leftRel H) = φ.subgroup H :=
  State.ext ((is_cells _).unique (State.is_subgroup H))

theorem spans_subgroup (H : ∀ i, AddSubgroup (A i)) : (φ.subgroup H).Spans fun i => H i := by
  simpa only [cells_leftRel, cellDiffs_leftRel] using spans_cells (φ := φ) (isCells_leftRel H)

@[simp] theorem red_subgroup (r : ∀ i, (φ.S i).Hom (ψ.S i)) (H : ∀ i, AddSubgroup (A i)) : (φ.subgroup H).red r = ψ.subgroup H := by
  rw [← cells_leftRel, red_cells, cells_leftRel]

theorem exists_rays (φ : Fibre I) {J : I → Type} [∀ i, Fintype (J i)] (few : I.Tame fun i => Fintype.card (J i))
    (α : ∀ i, J i → A i) {W : ∀ i, J i → ℝ} {n : I.K} (hn : I.IsTameRepresentative (fun i => (∑ j, max (W i j) 0) / I.U i) n) :
    ∃ Y : φ.State A, Y.IsSelfPairedStateNoise ∧ Y.dim ≤ n ∧ (Y.RepresentsState fun i => (φ.slices i).rays (α i) (W i)) ∧
      Y.Spans fun i => ∑ j, mults (α i j) (Real.exp (W i j)) := by
  let d (i j) := ⌊Real.exp (W i j)⌋₊ + 1
  let N (i) := Nat.card (A i) * ∏ j, d i j
  have d0 (i) : 0 < ∏ j, d i j := by positivity
  have nz (i) : NeZero (N i) := ⟨(Nat.mul_pos Nat.card_pos (d0 i)).ne'⟩
  have hd : I.IsTameRepresentative (fun i => Real.log (∏ j, d i j : ℕ) / I.U i) n := by
    refine hn.squeeze (by simpa using hn.add (Index.is_zero_iff.2 few.div_U)) (.of_forall fun i => ?_)
    rw [Nat.cast_prod, Real.log_prod fun _ _ => by positivity, ← add_div]
    simp only [div_le_div_iff_of_pos_right (I.U_pos i)]
    exact ⟨Finset.sum_le_sum fun j _ => (log_floor_exp _).1,
      (Finset.sum_le_sum fun j _ => (log_floor_exp _).2).trans (by simp [Finset.sum_add_distrib])⟩
  let B : FinAb I := ⟨⟨fun i => J i → ZMod (N i), (few.mul (A.tame.add hd.tame)).mono (.of_forall fun i => by
    rw [Nat.card_fun, Nat.card_zmod, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (mod_cast Nat.card_pos.ne')
      (mod_cast (d0 i).ne'), Nat.card_eq_fintype_card (α := J i), mul_div_assoc, add_div])⟩⟩
  have val (i) (m : ℤ) (a : A i) : (m : ZMod (N i)).val • a = m • a := by
    rw [← natCast_zsmul, ZMod.val_intCast, Int.emod_def, sub_smul, mul_smul, natCast_zsmul, mul_smul, card_nsmul_eq_zero', sub_zero]
  let f : B.Hom A := fun i => AddMonoidHom.mk' (fun x : J i → ZMod (N i) => ∑ j, (x j).val • α i j) fun x y => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_smul, natCast_zsmul] using!
      val i ((x j).val + (y j).val) (α i j)
  have dvd (i j) : d i j ∣ N i := (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_left _
  have c := isCells_boxCells (A := B) few (fun i => AddEquiv.refl (J i → ZMod (N i))) dvd
  refine ⟨(φ.cells c).map f, (isSelfPairedNoise_cells c).map f, (State.dim_map_le ..).trans_eq
    ((is_dim_cells c).unique hd (.of_forall fun i => by rw [card_boxCells _ (dvd i)])), ?_, ((spans_cells c).map f).congr ?_⟩
  · have := State.is_push (Z' := ⊥) (is_cells (φ := φ) c) Flag.is_zero I.is_one zero_le_one
      (by simpa using (isSelfPairedNoise_cells c).le_one) bot_le f
    rwa [sup_bot_eq] at this
  · refine .of_forall fun i => Set.ext fun x => ?_
    have lt (m : ℤ) (j) : |m| < d i j ↔ |m| ≤ Real.exp (W i j) := by
      rw [Nat.cast_succ, Int.lt_add_one_iff, Int.natCast_floor_eq_floor (Real.exp_pos _).le, Int.le_floor]
    have app (m : J i → ℤ) : f i (fun j => (m j : ZMod (N i))) = ∑ j, m j • α i j := Finset.sum_congr rfl fun j _ => val ..
    simp only [sum_mults, Set.mem_image, mem_cellDiffs_boxCells _ (dvd i), lt]
    exact ⟨fun ⟨y, ⟨m, le, e⟩, e'⟩ => ⟨m, le, by rw [← app, ← e, ← e']; rfl⟩,
      fun ⟨m, le, e⟩ => ⟨fun j => (m j : ZMod (N i)), ⟨m, le, rfl⟩, e ▸ app m⟩⟩

variable {α α' : ∀ i, A i} {w w' : I.K} {W W' : I → ℝ}

private theorem is_max (h : I.IsTameRepresentative (fun i => W i / I.U i) w) : I.IsTameRepresentative (fun i => max (W i) 0 / I.U i) (max w 0) :=
  (h.max I.is_zero).congr (.of_forall fun i => by rw [← max_div_div_right (I.U_pos i).le, zero_div])

theorem State.receives_mults (h : I.IsTameRepresentative (fun i => W i / I.U i) w) (le : w ≤ 0) :
    Y.Receives fun i => mults (α i) (Real.exp (W i)) := by
  refine receives_of_tiny (((Index.is_zero_iff.1 (max_eq_right le ▸ is_max h)).add (I.tame_const 2).div_U).of_le (.of_forall fun i => ?_))
  have := I.U_pos i
  rw [abs_of_nonneg (by positivity), ← add_div, div_le_div_iff_of_pos_right this,
    Real.log_le_iff_le_exp (mod_cast (Set.ncard_pos).2 ⟨0, zero_mem_mults (Real.exp_pos _).le⟩), Real.exp_add]
  nlinarith [ncard_mults (α := α i) (Real.exp_pos (W i)).le, Real.exp_le_exp.2 (le_max_left (W i) 0),
    Real.one_le_exp (le_max_right (W i) 0), Real.add_one_le_exp 2]

private theorem divide {N : ℤ} (h : N ≠ 0) {A : Type} [AddCommGroup A] (a : A) (W : ℝ) :
    mults a (Real.exp W) ⊆ mults (N • a) (Real.exp (W - Real.log N)) + mults a (|N| - 1) := by
  rw [Real.exp_sub, Real.exp_log_eq_abs (mod_cast h), ← Int.cast_abs]
  exact mults_subset h

theorem State.Receives.narrow (k : Y.Receives fun i => mults (α i) (Real.exp (W i))) (h : I.IsTameRepresentative (fun i => W i / I.U i) w)
    (h' : I.IsTameRepresentative (fun i => W' i / I.U i) w') (le : w' ≤ w) : Y.Receives fun i => mults (α i) (Real.exp (W' i)) := by
  let N (i) : ℤ := (⌊Real.exp (W i)⌋₊ + 1 : ℕ)
  refine ((receives_mults (α := fun i => N i • α i) (W := fun i => W' i - W i) (by simpa only [sub_div] using h'.sub h)
    (sub_nonpos.2 le)).add k).mono le_rfl (.of_forall fun i => (divide (N := N i) (by positivity) _ _).trans ?_)
  refine Set.add_subset_add (mults_mono (Real.exp_le_exp.2 (sub_le_sub_left ?_ _))) (mults_mono ?_)
  · exact Int.cast_natCast (R := ℝ) _ ▸ (le_max_left ..).trans (log_floor_exp _).1
  · rw [Nat.abs_cast]
    simpa using Nat.floor_le (Real.exp_pos (W i)).le

private theorem is_mul_U (w : I.K) : I.IsTameRepresentative (fun i => w.out i * I.U i / I.U i) w :=
  w.is_out.congr (.of_forall fun i => (mul_div_cancel_right₀ _ (I.U_pos i).ne').symm)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.exists_nat_of_size (h : 0 ≤ w) : ∃ L : I → ℕ, (∀ i, 2 ≤ L i) ∧ I.IsTameRepresentative (fun i => Real.log (L i) / I.U i) w := by
  have m := max_eq_left h ▸ is_max (max_eq_left h ▸ is_max (is_mul_U w))
  refine ⟨fun i => ⌊Real.exp (max (w.out i * I.U i) 0)⌋₊ + 1, fun i => by simp [Nat.one_le_floor_iff], ?_⟩
  refine m.squeeze (by simpa only [add_zero] using m.add (Index.is_zero_iff.2 (I.tame_const 1).div_U)) (.of_forall fun i => ?_)
  simpa only [← add_div, div_le_div_iff_of_pos_right (I.U_pos i)] using! log_floor_exp _

private theorem exists_ray (φ : Fibre I) (α : ∀ i, A i) (h : I.IsTameRepresentative (fun i => W i / I.U i) w) : ∃ Y : φ.State A, Y.IsSelfPairedStateNoise ∧
    Y.dim ≤ max w 0 ∧ (Y.RepresentsState fun i => (φ.slices i).ray (α i) (W i)) ∧ Y.Spans fun i => mults (α i) (Real.exp (W i)) := by
  unfold Slices.ray
  simpa only [Finset.univ_unique, Finset.sum_singleton] using
    φ.exists_rays (J := fun _ => Unit) (I.tame_const _) (fun i _ => α i) (W := fun i _ => W i) (by simpa using is_max h)

@[irreducible] def ray (φ : Fibre I) (α : ∀ i, A i) (w : I.K) : φ.State A := (exists_ray φ α (is_mul_U w)).choose

theorem isSelfPairedNoise_ray : (φ.ray α w).IsSelfPairedStateNoise := by unfold ray; exact (exists_ray φ α (is_mul_U w)).choose_spec.1
theorem dim_ray_le : (φ.ray α w).dim ≤ max w 0 := by unfold ray; exact (exists_ray φ α (is_mul_U w)).choose_spec.2.1

theorem spans_mults (h : I.IsTameRepresentative (fun i => W i / I.U i) w) : (φ.ray α w).Spans fun i => mults (α i) (Real.exp (W i)) := fun Z => by
  unfold ray
  exact ((exists_ray φ α (is_mul_U w)).choose_spec.2.2.2 Z).trans ⟨(·.narrow (is_mul_U w) h le_rfl), (·.narrow h (is_mul_U w) le_rfl)⟩

theorem spans_ray {W : I → ℝ} (h : I.IsTameRepresentative (fun i => W i / I.U i) w) :
    (φ.ray α w).Spans fun i => {x | ∃ n : ℤ, |n| ≤ Real.exp (W i) ∧ x = n • α i} := spans_mults h

theorem is_ray {W : I → ℝ} (h : I.IsTameRepresentative (fun i => W i / I.U i) w) : (φ.ray α w).RepresentsState fun i => (φ.slices i).ray (α i) (W i) :=
  let ⟨_, _, _, is, k⟩ := exists_ray φ α h; k.unique (spans_mults h) ▸ is

@[gcongr] theorem ray_mono (h : w ≤ w') : φ.ray α w ≤ φ.ray α w' :=
  (spans_mults (is_mul_U w) _).2 ((spans_mults (is_mul_U w')).receives.narrow (is_mul_U w') (is_mul_U w) h)

theorem ray_nonpos (h : w ≤ 0) : φ.ray α w = ⊥ := le_bot_iff.1 ((spans_mults (is_mul_U w) _).2 (State.receives_mults (is_mul_U w) h))

theorem ray_congr (h : ∀ᶠ i in I.𝒰, α i = α' i) : φ.ray α w = φ.ray α' w :=
  ((spans_mults (is_mul_U w)).congr (h.mono fun i e => by rw [e])).unique (spans_mults (is_mul_U w))

@[simp] theorem map_ray (f : A.Hom B) : (φ.ray α w).map f = φ.ray (fun i => f i (α i)) w :=
  (((spans_mults (is_mul_U w)).map f).congr (.of_forall fun i => image_mults (f i))).unique (spans_mults (is_mul_U w))

@[simp] theorem ray_zero : φ.ray (A := A) (fun _ => 0) w = ⊥ := (map_ray (α := 0) (0 : A.Hom A)).symm.trans State.map_zero

theorem ray_add_le : φ.ray (α + α') w ≤ φ.ray α w ⊔ φ.ray α' w := by
  have := State.map_add_le (Y := φ.ray (A := A.prod A) (fun i => (α i, α' i)) w) (f := .fst A A) (.snd A A)
  rwa [map_ray, map_ray, map_ray] at this

theorem ray_le_subgroup {H : ∀ i, AddSubgroup (A i)} (h : ∀ᶠ i in I.𝒰, α i ∈ H i) : φ.ray α w ≤ φ.subgroup H :=
  (spans_mults (is_mul_U w)).le (spans_subgroup H).receives (h.mono fun i m _ ⟨n, _, e⟩ => e ▸ (H i).zsmul_mem m n)

theorem ray_smul_le {N : I.Z} (h : w + N.size ≤ w') : φ.ray (fun i => N.out i • α i) w ≤ φ.ray α w' := by
  refine ((spans_mults (is_mul_U w)).le (spans_mults (W := fun i => w.out i * I.U i + Real.log (N.out i))
    (by simpa only [add_div] using (is_mul_U w).add N.is_size)).receives (.of_forall fun i => ?_)).trans (ray_mono h)
  rintro _ ⟨n, le, rfl⟩
  refine ⟨n * N.out i, ?_, smul_smul ..⟩
  rw [abs_mul, Int.cast_mul, Real.exp_add, Int.cast_abs (a := N.out i), ← Real.log_abs]
  exact mul_le_mul le (Real.le_exp_log _) (abs_nonneg _) (Real.exp_pos _).le

theorem ray_divide' {N : I → ℤ} {n : I.K} (h : ∀ᶠ i in I.𝒰, N i ≠ 0) (k : I.IsTameRepresentative (fun i => Real.log (N i) / I.U i) n) :
    φ.ray α w ≤ φ.ray (fun i => N i • α i) (w - n) ⊔ φ.ray α n := by
  have a := spans_mults (φ := φ) (α := fun i => N i • α i) (W := fun i => w.out i * I.U i - Real.log (N i))
    (by simpa only [sub_div] using (is_mul_U w).sub k)
  refine (spans_mults (is_mul_U w)).le ((a _).1 le_sup_left |>.add <| (spans_mults k _).1 le_sup_right)
    (h.mono fun i h => (divide h _ _).trans (Set.add_subset_add_left (mults_mono ?_)))
  rw [Real.exp_log_eq_abs (mod_cast h)]
  simp

theorem ray_divide {N : I.Z} (h : N ≠ 0) : φ.ray α (w + N.size) ≤ φ.ray (fun i => N.out i • α i) w ⊔ φ.ray α N.size := by
  simpa using ray_divide' (φ := φ) (α := α) (w := w + N.size) (Index.Z.ne_zero_iff.1 h) N.is_size

theorem dim_ray {n : I.K} (h : 0 ≤ w) (k : I.IsTameRepresentative (fun i => Real.log (addOrderOf (α i)) / I.U i) n) : (φ.ray α w).dim = min w n := by
  have d := (State.is_dim_subgroup (φ := φ) fun i => .zmultiples (α i)).unique k (by simp [Nat.card_zmultiples])
  have all : n ≤ (φ.ray α n).dim := d.ge.trans <| State.dim_mono <| (spans_subgroup _).le (spans_mults k).receives <| .of_forall fun i => by
    rintro _ ⟨m, rfl⟩
    have pos : (0 : ℤ) < addOrderOf (α i) := mod_cast addOrderOf_pos _
    refine ⟨m % addOrderOf (α i), ?_, (mod_addOrderOf_zsmul ..).symm⟩
    rw [Real.exp_log (mod_cast pos), abs_of_nonneg (Int.emod_nonneg _ pos.ne')]
    exact_mod_cast (Int.emod_lt_of_pos m pos).le
  refine le_antisymm (le_min (dim_ray_le.trans (by simpa)) (d ▸ State.dim_mono (ray_le_subgroup (by simp)))) ?_
  rcases le_total n w with le | le
  · exact (min_le_right ..).trans (all.trans (State.dim_mono (ray_mono le)))
  obtain ⟨L, two, hL⟩ := exists_nat_of_size h
  let N (i) : ℤ := L i
  have a := State.dim_mono (ray_divide' (φ := φ) (α := α) (w := n) (N := N) (n := w)
    (.of_forall fun i => Int.natCast_ne_zero.2 (Nat.ne_zero_of_lt (two i))) (by simpa [N] using hL))
  have b := dim_ray_le (φ := φ) (α := fun i => N i • α i) (w := n - w)
  rw [max_eq_left (sub_nonneg.2 le)] at b
  generalize φ.ray (fun i => N i • α i) (n - w) = X at a b
  linarith [min_le_left w n, X.dim_sup_add_inf (φ.ray α w), (X ⊓ φ.ray α w).dim_nonneg]

@[simp] theorem red_ray (r : ∀ i, (φ.S i).Hom (ψ.S i)) : (φ.ray α w).red r = ψ.ray α w := by
  rcases le_total w 0 with h | h
  · simp [ray_nonpos h]
  have k := State.is_dim_subgroup (φ := φ) fun i => .zmultiples (α i)
  simp only [Nat.card_zmultiples] at k
  exact (State.eq_of_dim_le ((spans_mults (is_mul_U w) _).2 ((spans_mults (is_mul_U w)).receives.red r))
    (by rw [State.dim_red, dim_ray h k, dim_ray h k])).symm

theorem internal_ray {T : Type*} [Plots I T] {α : T → ∀ i, A i} {w : T → I.K} (h : Indexed α) (k : Internal w) :
    Internal fun x => φ.ray (α x) (w x) := by
  refine ⟨fun p => ⟨?_, 1, fun j => by simpa using isSelfPairedNoise_ray.le_one⟩⟩
  obtain ⟨a, ha⟩ := h.plot p
  obtain ⟨g, hg⟩ := k.plot p
  refine ⟨fun i j => (φ.slices i).ray (a i j) (g i j * I.U i), fun j => ?_⟩
  exact (is_ray (W := fun i => g i (j i) * I.U i) ((hg j).congr (.of_forall fun i => (mul_div_cancel_right₀ _ (I.U_pos i).ne').symm))).congr
    ((ha j).mono fun i e => by simp only [e])

@[fun_prop] theorem internal_ray_width {T : Type*} [Plots I T] (α : ∀ i, A i) {w : T → I.K} (k : Internal w) :
    Internal fun x => φ.ray α (w x) := internal_ray (indexed_const α) k

theorem State.receives_sum {J : I → Type} [∀ i, Fintype (J i)] (few : I.Tame fun i => Fintype.card (J i))
    {α : ∀ i, J i → A i} {w : ∀ i, J i → ℝ} (h : ∀ j : ∀ i, Option (J i), ∃ v,
      I.IsTameRepresentative (fun i => (j i).elim 0 (w i)) v ∧ φ.ray (fun i => (j i).elim 0 (α i)) v ≤ Y) :
    Y.Receives fun i => {x | ∃ n : J i → ℤ, (∀ j, |n j| ≤ Real.exp (w i j * I.U i)) ∧ x = ∑ j, n j • α i j} := by
  refine (Receives.sum (T := fun i => (.univ : Finset (Option (J i)))) (by simpa using few.add (I.tame_const 1))
    (s := fun i j => mults (j.elim 0 (α i)) (Real.exp (j.elim 0 (w i) * I.U i))) fun j _ => ?_).mono le_rfl (.of_forall fun i => ?_)
  · obtain ⟨v, is, le⟩ := h j
    exact (spans_mults (is.congr (.of_forall fun i => (mul_div_cancel_right₀ _ (I.U_pos i).ne').symm)) _).1 le
  · rw [← sum_mults, Fintype.sum_option]
    exact Set.subset_add_right _ (zero_mem_mults (Real.exp_pos _).le)

end Fibre
end FiniteCoverTheory.DivisibilityMarkings
