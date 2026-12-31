import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Seesaw.ShearedDirectSums
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Seesaw
open Shtuka₂ FiniteCoverTheory.Flags Filter Av Fibre Carrier Heights

variable {I : Index} {X : Primes} {W : Ground X.G} {L : X.Laws W} {ι : Type} [Fintype ι] {R A : Carrier I} {B B' : FinAb I}

def multiples (I : Index) : Filter (Modulus I) where
  sets := {S | ∃ n ≠ 0, ∀ N : Modulus I, n ∣ N.int → N ∈ S}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨n, ne, h⟩ le => ⟨n, ne, fun N k => le (h N k)⟩
  inter_sets := fun ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, mul_ne_zero a b, fun N d =>
    ⟨h N (dvd_of_mul_right_dvd d), k N (dvd_of_mul_left_dvd d)⟩⟩

instance : (multiples I).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨n, ne, h⟩ =>
  let N : Modulus I := ⟨n.nat, Index.Tame.mono n.short ((Index.Z.nat_eq ne).mono fun i e => by simp [e, Nat.cast_natAbs])⟩
  ⟨N, h N (Index.Z.dvd_iff_out.2 ((N.out_int.and (Index.Z.nat_eq ne)).mono fun i e => by rw [e.1]; simp [N, e.2]))⟩

theorem eventually_size (s : I.K) : ∀ᶠ N in multiples I, s ≤ N.int.size :=
  let ⟨n, ne, e⟩ := Index.Z.exists_size (abs_nonneg s)
  ⟨n, ne, fun N d => (le_abs_self s).trans (e ▸ Index.Z.size_le_of_dvd d N.int_ne_zero)⟩

theorem eventually_box (Y : (W.gen I).Noise A) : ∀ᶠ N in multiples I, Y ≤ (W.gen I).box 0 N.int.size :=
  let ⟨s, h⟩ := (W.gen I).le_box Y; (eventually_size s).mono fun _ k => le_trans h (Model.box_mono k)

theorem eventually_cells (W : Ground X.G) (w : A.Widths) (t : I.K) : ∀ᶠ N in multiples I, ∃ d : ∀ i, A.J i → ℕ,
    (∀ i j, d i j ∣ N.val i) ∧ (∀ᶠ i in I.𝒰, ∀ j, |Real.log (d i j) - max ((w.out i j + t.out i) * I.U i) 0| ≤ 1) ∧
    (((W.gen I).box w t).state (A.toQuot N)).RepresentsState fun i => W.cellFlag (boxCells (.refl _) (d i)) := by
  obtain ⟨r, tame, le⟩ := w.tame
  have o : I.Short fun i => (2 ^ bits ((r i + t.out i) * I.U i) : ℕ) :=
    ((tame.add t.is_out.tame).abs.add (I.tame_const 1)).of_le <| .of_forall fun i => by
      have := I.U_pos i
      rw [Int.cast_natCast, abs_of_nonneg (by positivity), div_le_iff₀ this, add_mul _ 1, one_mul]
      exact (log_bits _).2.trans (add_le_add (max_le (by gcongr; exact le_abs_self _) (by positivity)) (I.one_le i))
  replace o := Index.Z.out_mk o
  refine ⟨_, Index.Z.ne_zero_iff.2 (o.mono fun _ e => e.trans_ne (by positivity)), fun N k => ?_⟩
  let d (i j) := side (N.val i) ((w.out i j + t.out i) * I.U i)
  have near : ∀ᶠ i in I.𝒰, ∀ j, |Real.log (d i j) - max ((w.out i j + t.out i) * I.U i) 0| ≤ 1 := by
    filter_upwards [o, Index.Z.dvd_iff_out.1 k, N.out_int] with i e k n j
    rw [e, n, Int.natCast_dvd_natCast] at k
    exact log_side (.trans (pow_dvd_pow 2 (bits_mono (by have := I.U_pos i; gcongr; exact le_of_abs_le (le i j)))) k)
  have cell : IsCells (A := A.quot N) fun i => boxCells (.refl _) (d i) :=
    Packing.isCells (fun _ => isCell_boxCells _ fun _ => side_dvd ..) A.tame
  refine ⟨d, fun _ _ => side_dvd .., near, ?_⟩
  rw [(spans_boxCells (B := A.quot N) (fun _ => .refl _) (π := A.toQuot N) (.of_forall fun _ _ _ => rfl) t.is_out
    (fun _ _ => side_dvd ..) near).unique (spans_cells cell)]
  exact is_cells cell

structure Rep (N : Modulus I) (Y : (W.gen I).Noise A) where
  flag : ∀ i, W.Flag (A.quot N i)
  is : (Y.state (A.toQuot N)).RepresentsState flag
  chart (i) : IsChartFlag W.toSystem (flag i)

abbrev Rep.marks {N} {Y : (W.gen I).Noise A} (r : Rep N Y) (d : Weights W I) : Marks W (A.quot N) :=
  d.marks r.is (Y.isSelfPairedNoise_state _).le_one (.of_forall fun i => (r.chart i).neutral)

theorem eventually_rep (W : Ground X.G) (w : A.Widths) (t) : ∀ᶠ N in multiples I, Nonempty (Rep N ((W.gen I).box w t)) :=
  (eventually_cells W w t).mono fun _ ⟨_, k, _, is⟩ =>
    ⟨_, is, fun i => (isChartFlag_chart _ (boxCells_isReading _ (k i)).isChart _).isChartFlag_add_whole _⟩

theorem state_full (N : Modulus I) : ((W.gen I).box 0 N.int.size).state (A.toQuot N) = 1 := by
  refine (Model.Noise.isSelfPairedNoise_state _ _).le_one.antisymm ?_
  have := Model.Noise.spans_box (φ := W.generic I) (w := (0 : A.Widths)) (t := N.int.size)
    (v := fun i _ => Real.log (N.val i) / I.U i) (A.toQuot N) ⟨_, (N.is_size.tiny_sub (Index.K.is_out _)).abs, .of_forall fun i j =>
      (abs_max_sub_max_le_abs ..).trans (by rw [show (0 : A.Widths).out i j = 0 from rfl, zero_add])⟩
  rw [← State.map_id (Y := 1), ← State.subgroup_range]
  refine (spans_subgroup _ _).2 (((this _).1 le_rfl).mono le_rfl (.of_forall fun i x _ =>
    ⟨(A.coord i).symm fun j => (x j).val, fun j => ?_, by simp [toQuot, modAt]⟩))
  rw [div_mul_cancel₀ _ (I.U_pos i).ne', Real.exp_log (mod_cast NeZero.pos _), AddEquiv.apply_symm_apply, Nat.abs_cast]
  exact mod_cast (x j).val_le

theorem state_prod (Y : (W.gen I).Noise R) (Z : (W.gen I).Noise A) (N) :
    (Y.prod Z).state (toProd R A N) = (Y.state (R.toQuot N)).prod (Z.state (A.toQuot N)) := by
  rw [Model.Noise.prod, Model.Noise.state_sup, Model.Noise.state_map, Model.Noise.state_map,
    ← Model.Noise.map_state (π := R.toQuot N) (g := .inl _ _) (.of_forall fun i _ => by exact Prod.ext rfl (A.toQuot N i).map_zero.symm),
    ← Model.Noise.map_state (π := A.toQuot N) (g := .inr _ _) (.of_forall fun i _ => by exact Prod.ext (R.toQuot N i).map_zero.symm rfl),
    ← State.map_coprod]
  exact (State.map_congr (by simp)).trans State.map_id

theorem eventually_digits (W : Ground X.G) {t : I.K} (ht : 0 ≤ t) : ∀ᶠ N in multiples I, ∃ (Ω' Ω : Space I)
    (e : ∀ i, Ω' i × Ω i ≃ (int I).quot N i) (a : ∀ i, Ω' i → ℤ) (b : ∀ i, Ω i → ℤ), Ω.size = t ∧
    (∀ i x, e i x = (int I).toQuot N i (a i x.1 + b i x.2)) ∧ (∀ i x, |b i x| ≤ Nat.card (Ω i)) ∧
    (((W.gen I).box 0 t).state ((int I).toQuot N)).RepresentsState fun i => W.move (e i) (W.oplus 0 (W.whole _ (-1))) := by
  refine (eventually_cells W (0 : (int I).Widths) t).mono fun N ⟨d, dvd, near, is⟩ => ?_
  choose k hk using fun i => dvd i ()
  have ne (i) := mul_ne_zero_iff.1 (hk i ▸ NeZero.ne (N.val i))
  have _ (i) : NeZero (d i ()) := ⟨(ne i).1⟩
  have _ (i) : NeZero (k i) := ⟨(ne i).2⟩
  have tame {n : I → ℕ} (h : ∀ i, n i ∣ N.val i) : I.Tame fun i => Real.log (Nat.card (Fin (n i))) / I.U i :=
    N.tame.of_le <| .of_forall fun i => by
      have := I.U_pos i
      rw [abs_of_nonneg (by positivity), Nat.card_fin]
      gcongr
      exacts [mod_cast Nat.pos_of_dvd_of_pos (h i) (NeZero.pos _), Nat.le_of_dvd (NeZero.pos _) (h i)]
  let f (i) (x : Fin (k i) × Fin (d i ())) : Unit → ZMod (N.val i) := fun _ => (finProdFinEquiv x : ℕ)
  have val (i x j) : (f i x j).val = finProdFinEquiv x := ZMod.val_cast_of_lt (by rw [hk, mul_comm (d i ())]; exact Fin.is_lt _)
  let e (i) := Equiv.ofBijective (f i) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun x y h => finProdFinEquiv.injective (Fin.ext (by rw [← val i x (), h, val i y ()])),
      by simp only [Fintype.card_fun, ZMod.card]; simp [hk, mul_comm]⟩)
  refine ⟨⟨fun i => Fin (k i), tame fun i => Dvd.intro_left _ (hk i).symm⟩, ⟨fun i => Fin (d i ()), tame (dvd · ())⟩, e,
    fun i x => d i () * x.1, fun _ x => x.1, ?_, fun i x => funext fun _ => ?_, fun i x => by simp, is.congr (.of_forall fun i => ?_)⟩
  · refine (t.is_out.of_near (I.tame_const 1).div_U ?_).eq
    filter_upwards [near, t.out_nonneg ht] with i near ht
    have U := I.U_pos i
    have := near ()
    rw [show (0 : (int I).Widths).out i () = 0 from rfl, zero_add, max_eq_left (by positivity)] at this
    rw [div_sub' U.ne', abs_div, abs_of_pos U, Nat.card_fin, mul_comm]; gcongr
  · change ((finProdFinEquiv x : ℕ) : ZMod (N.val i)) = ((d i () * x.1.1 + x.2.1 : ℤ) : ZMod (N.val i))
    simp [add_comm]
  · have : W.read (boxCells (.refl _) (d i)) = W.move (e i) (W.oplus (W.whole _ 1) 0) := by
      rw [← W.move_symm_move (e i).symm (W.read _), W.move_read _ (boxCells_isReading _ (dvd i)), ← W.read_bot, ← W.read_top,
        W.oplus_read isReading_bot isReading_top]
      refine congrArg (W.move _ <| W.read ·) (Setoid.ext fun x y => ?_)
      change (fun j => (f i x j).val / d i ()) = (fun j => (f i y j).val / d i ()) ↔ x.1 = y.1 ∧ True
      simp [val, funext_iff, Nat.add_mul_div_left _ _ (NeZero.pos _), Nat.div_eq_of_lt, Fin.ext_iff]
    rw [System.cellFlag, this, ← W.move_whole (-1) (e i), ← W.move_add₂, ← W.oplus_whole, W.oplus_add_oplus₂ _ _ _ _ W.exact]
    simp [W.whole_add_whole]

variable (W) in
structure Fits (M : Marking X ι A) (t : I.K) (N : Modulus I) : Prop where
  dvd (b γ) : ∀ p ∈ M.primes b, (M.mark b γ).modulus p ∣ N.int
  le : (W.gen I).box M.width t ≤ (W.gen I).box 0 N.int.size
  pole (b γ) : ∀ p ∈ M.primes b, ∀ x ∈ (W.gen I).box M.width t, (M.mark b γ).pole p x ∈ (W.gen I).box 0 N.int.size

theorem eventually_fits (L : X.Laws W) (E : Extension X ι R A) (t : I.K) : ∀ᶠ N in multiples I, Fits W E.sub t N := by
  obtain ⟨n, ne, dvd⟩ := E.sub.exists_multiple E.few
  obtain ⟨s, le⟩ := (W.gen I).le_box ((W.gen I).box E.sub.width t)
  obtain ⟨e, h⟩ : ∃ e, ∀ b γ, ∀ p ∈ E.sub.primes b, ((W.gen I).box 0 s).map ((E.sub.mark b γ).pole p) ≤ (W.gen I).box 0 e :=
    ⟨_, fun b γ p m => ((L.suits E.sub t.is_out t.is_out).cond b γ p m).1 s⟩
  filter_upwards [show ∀ᶠ N in multiples I, n ∣ N.int from ⟨n, ne, fun _ => id⟩, eventually_box ((W.gen I).box E.sub.width t),
    eventually_size e] with N a b c
  exact ⟨fun b γ p m => (dvd b γ p m).trans a, b, fun b γ p m x k => Model.box_mono c (h b γ p m (Model.Noise.app_mem_map _ (le x k)))⟩

theorem Fits.total {E : Extension X ι R A} {t N w} (h : Fits W E.sub t N) (le : (W.gen I).box w t ≤ (W.gen I).box 0 N.int.size) :
    Fits W (E.total w) t N := by
  have e : (0 : (R.prod A).Widths) = .prod 0 0 := by
    unfold Widths.prod; change Widths.mk _ _ = _; congr; ext i (_ | _) <;> rfl
  refine ⟨h.dvd, ?_, fun b γ p m x k => ?_⟩
  · rw [e, Extension.total_width, Model.box_prod, Model.box_prod]; exact Model.Noise.prod_mono le h.le
  · rw [Extension.total_width, Model.box_prod, Model.Noise.mem_prod] at k
    simpa [e, zero_mem] using h.pole b γ p m _ k.2

variable (L) in
structure Frame (s : ι → PrimeSet I) where
  q : I → ℕ
  good (i) : L.Good (q i)
  fresh (i b) : q i ∉ (s b).set i
  Δ : I.K

namespace Frame
variable {s : ι → PrimeSet I} (K : Frame L s) {N : Modulus I} {t u : I.K} {Y : (W.gen I).Noise A}

def supp (i : I) : Finset ℕ := insert (K.q i) (.biUnion .univ fun b => (s b).set i)

theorem notMem_supp {i k} : k ∉ K.supp i ↔ k ≠ K.q i ∧ ∀ b, k ∉ (s b).set i := by simp [supp]

def weights : Weights W I := ⟨fun i => only X.G (K.q i) |K.Δ.out i|, fun _ _ => by unfold only; positivity,
  fun _ => isMarking_only .., by simpa using K.Δ.is_out.tame.abs⟩

theorem weights_val (i v) : K.weights.val i v = if v.1 = K.q i then |K.Δ.out i| else 0 := rfl

@[simp] theorem total_weights : K.weights.total = |K.Δ| :=
  K.weights.is_total.unique K.Δ.is_out.abs (.of_forall fun _ => mass_only ..)

@[simps] def twisted (M : Marking X ι A) (e : M.primes = s) (r : Rep N Y) : Twisted L.toLaws K.supp (A.quot N) where
  marks := (M.subgroups L.split (A.toQuot N)).marks.add (r.marks K.weights)
  twist := congruenceDepths L M (A.toQuot N) + K.weights
  marked := M.out_good.mono fun i h => ⟨fun k m => (Finset.mem_insert.1 m).elim (· ▸ K.good i) fun m =>
      let ⟨b, _, m⟩ := Finset.mem_biUnion.1 m; (L.good (h b k (e ▸ m))).1, fun v k => by
    rw [K.notMem_supp] at k
    rw [Marks.add_flag, ClassicalMarkFamily.marks_flag, localValue_eq_zero_of_notMem_primes L _ _ (e ▸ k.2)]
    simp [weights_val, k.1, dil_nonpos le_rfl], (Marks.isMarking _ i).unsplit⟩
  zero := .of_forall fun i v k => by
    rw [K.notMem_supp] at k
    exact (congrArg₂ (· + ·) (congrArg WeightedNestedPair.down (localValue_eq_zero_of_notMem_primes L M _ (e ▸ k.2))) (ite_eq_right k.1)).trans (add_zero 0)
  chart := .of_forall fun i v => by
    rw [Marks.add_flag, ClassicalMarkFamily.marks_flag]
    by_cases k : v.1 = K.q i
    · rw [localValue_eq_zero_of_notMem_primes L _ _ (e ▸ k ▸ K.fresh i)]; simpa using (r.chart i).dil _
    · simpa [weights_val, k, dil_nonpos le_rfl] using WeightedNestedPair.isChartFlag _ _

theorem realises {M : Marking X ι A} (e : M.primes = s) (fit : Fits W M t N) {π : A.To B} {C : Marks W B} {c}
    (hπ : ∀ᶠ i in I.𝒰, ∀ a, π i a = 0 ↔ ∃ b, a = N.int.out i • b) (is : (((W.gen I).box M.width t).state π).RepresentsState c)
    (k : ∀ i, IsChartFlag W.toSystem (c i)) (lt : M.up + u < |K.Δ|) (eq : ∀ᶠ i in I.𝒰, ∀ v,
      C.flag i v = ((((M.subgroups L.split π).pile i v).flag W.toSystem) + ((K.weights.val i v : ℝ) • c i : GaussianFoundations.Flag _) : GaussianFoundations.Flag _)) :
    C.Realises M t π (M.down + |K.Δ|) u := by
  have n := ((W.gen I).box M.width t).isSelfPairedNoise_state π
  have k : ∀ᶠ i in I.𝒰, Neutral (L := W.L _) (c i) := .of_forall fun i => (k i).neutral
  have faithful := Model.Noise.faithful fit.le ⟨_, N.int_ne_zero, le_rfl, hπ.mono fun _ h a => (h a).1⟩
  have eq (σ) : ∀ᶠ i in I.𝒰, ∀ v, (C.turn σ).flag i v =
    (((M.subgroups L.split π).marks.turn σ).add (K.weights.marks is n.le_one k)).flag i v := eq.mono fun _ h _ => h _
  refine ⟨by linarith [M.up_nonneg, M.down_nonneg], faithful, fun σ ξ Y le => ?_, fun {σ ξ u N} l le => ?_⟩
  · rw [loc_congr (eq σ), Marks.loc_add, Marks.loc_marks_of_le _ _ _ _ (Y.isSelfPairedNoise_state _) (Model.Noise.state_mono le),
      M.loc_subgroups L.split N.int_ne_zero hπ fit.dvd (le.trans fit.le) fun b γ p m x h =>
        sub_mem (fit.le (le h)) (fit.pole b γ p m x (le h)), K.total_weights, (faithful.mono le).dim_state]
    · ring
    refine .of_forall fun i v => (em (v.1 = K.q i)).imp (fun h => ?_) fun h => by simp [weights_val, h, dil_nonpos le_rfl]
    exact (congrArg (WeightedNestedPair.flag _) (localValue_eq_zero_of_notMem_primes L M π (v := (v.1, _)) (e ▸ h ▸ K.fresh i))).trans (WeightedNestedPair.flag_zero _)
  · refine Marks.le_of_isLayer _ _ is n.le_one k n (Marks.average_congr₂ (eq σ) ▸ l) ?_
    rw [Marks.turn_weight, Weights.total_turn, Marking.Frames.total_eq]
    linarith

theorem realises_extend {E : Extension X ι R A} (e : E.sub.primes = s) {w f} (fit : Fits W (E.total w) t N) (hf : IsShear E N f)
    (r : Rep N ((W.gen I).box w t)) (b : Rep N Y) (hY : Y = (W.gen I).box E.sub.width t) (lt : E.sub.up + u < |K.Δ|)
    (C : Marks W (R.quot N))
    (eq : ∀ i v, C.flag i v = (W.whole _ (-(congruenceDepths L E.sub (A.toQuot N)).val i v) + ((K.weights.val i v : ℝ) • r.flag i))) :
    (extend C (K.twisted E.sub e b).marks f).Realises (E.total w) t (toProd R A N) (E.sub.down + |K.Δ|) u := by
  subst hY
  refine K.realises (M := E.total w) e fit (toProd_eq_zero N) ?_ (fun i => (r.chart i).oplus (b.chart i)) lt ?_
  · rw [Extension.total_width, Model.box_prod, state_prod]; exact r.is.oplus b.is
  filter_upwards [hf.flag_eq L w, hf.zero] with i h z v
  rw [h, extend_flag, eq, twisted_marks, Marks.add_flag, ← W.oplus_add_oplus₂ _ _ _ _ W.exact, W.move_add₂]
  refine congrArg _ ?_
  by_cases k : v.1 = K.q i
  · rw [z v.1 (e ▸ k ▸ K.fresh i), show ⇑(0 : R.quot N i →+ A.quot N i) = 0 from rfl]; simp [W.dil_oplus]
  · simp [weights_val, k, dil_nonpos le_rfl]

theorem graded {E : Extension X ι R A} (e : E.sub.primes = s) {f} (hf : IsShear E N f) (b : Rep N Y) :
    ∀ᶠ i in I.𝒰, ∀ v, f i v.1 = 0 ∨ W.sheared (fun x => x) 0 ((K.twisted E.sub e b).marks.flag i v) ≤ 0 := by
  refine eventually_primes E.sub (hf.zero.mono fun _ h _ k => .inl (h _ k)) fun c γ p m => ?_
  filter_upwards [eventually_localValue_eq L _ (A.toQuot N) m γ, m] with i h m
  have ne : p.out i ≠ K.q i := fun k => K.fresh i c (k ▸ congrFun e c ▸ m)
  rw [twisted_marks, Marks.add_flag, ClassicalMarkFamily.marks_flag, show (E.sub.subgroups L.split (A.toQuot N)).pile i _ = _ from h]
  exact .inr (by simpa [weights_val, ne, dil_nonpos le_rfl] using sheared_zero_subgroup_flag_nonpos W.exact _ _ _ _)

theorem lifts {F G : Extension X ι R A} (h : F.Tighter G) (e : G.sub.primes = s) (b : Rep N Y) {x : I → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 1 2) : I.Tiny fun i => (mass fun v => W.sheared (fun x => x)
      ((x i : ℝ) • ((K.twisted F.sub (h.primes.trans e) b).flag i v)) ((K.twisted G.sub e b).flag i v)) ^ 2 / I.U i := by
  have is := (b.is.smul K.Δ.is_out.abs).add (Fibre.is_one K.Δ.is_out.abs.neg)
  have hs := ((I.tame_const 2).of_le (f := x) (.of_forall fun i => abs_le.2 ⟨by linarith [(hx i).1], (hx i).2⟩)).is
  have state := (|K.Δ| • Y.state (A.toQuot N)).isState.add (Flag.isState_one (-|K.Δ|))
  have neg := (State.le_iff_mor.1 (State.smul_le_smul (le_refl |K.Δ|) (Y.isSelfPairedNoise_state (A.toQuot N)).le_one)).sum
    (Flag.mor_one _ (le_refl (-|K.Δ|)))
  rw [State.flag_smul_one (abs_nonneg _), Flag.one_add_one, add_neg_cancel, Flag.one_zero] at neg
  have mor := (state.refl.smul 1).sum (neg.smul (I.st x - 1))
  rw [← Flag.add_smul zero_le_one (sub_nonneg.2 (I.is_one.le hs (.of_forall fun i => (hx i).1))), add_sub_cancel,
    Flag.smul_zero, add_zero, Flag.one_smul] at mor
  refine (((is.smul hs).mor_iff is).1 mor).mono (Eventually.mono (eventually_primes G.sub (Q := fun i v =>
    W.sheared (fun x => x) ((x i : ℝ) • ((K.twisted F.sub (h.primes.trans e) b).flag i v)) ((K.twisted G.sub e b).flag i v) =
      only X.G (K.q i) (W.sheared (fun x => x) ((x i : ℝ) • (((|K.Δ.out i| : ℝ) • b.flag i) + W.whole _ |K.Δ.out i|))
        (((|K.Δ.out i| : ℝ) • b.flag i) + W.whole _ |K.Δ.out i|)) v) (.of_forall fun i v k => ?_) fun c γ p m => ?_)
    fun i k => by rw [funext k, mass_only, neg_neg])
  all_goals simp only [Twisted.flag, twisted_marks, twisted_twist, Marks.add_flag, Weights.val_add]
  · rw [ClassicalMarkFamily.marks_flag, ClassicalMarkFamily.marks_flag, congruenceDepths_val, congruenceDepths_val, localValue_eq_zero_of_notMem_primes L _ _ k, localValue_eq_zero_of_notMem_primes L F.sub _ (h.primes ▸ k)]
    by_cases k : v.1 = K.q i <;> simp [weights_val, only, k, dil_nonpos le_rfl, sheared_zero_zero]
  filter_upwards [eventually_localValue_eq L _ (A.toQuot N) m γ, eventually_localValue_eq L F.sub (A.toQuot N) (h.primes ▸ m) γ, m, F.sub.out_nonneg, G.sub.out_nonneg,
    Index.K.le_iff_out.1 ((two_mul _).ge.trans (h.up c γ)), Index.K.out_add (F.sub.mark c γ).up (F.sub.mark c γ).up,
    Index.K.le_iff_out.1 (h.down c γ)] with i a a' m n' n up two down
  have ne : p.out i ≠ K.q i := fun k => K.fresh i c (k ▸ congrFun e c ▸ m)
  rw [ClassicalMarkFamily.marks_flag, ClassicalMarkFamily.marks_flag, congruenceDepths_val, congruenceDepths_val, show (G.sub.subgroups L.split (A.toQuot N)).pile i _ = _ from a,
    show (F.sub.subgroups L.split (A.toQuot N)).pile i _ = _ from a']
  simp only [Weights.marks_flag, weights_val, only, ne, ite_false, dil_nonpos le_rfl, FiniteCoverTheory.Flags.coneAdd_zero₂, add_zero]
  refine sheared_subgroup_flag_add_whole_eq_zero W.exact ?_ _ _ _ _ _ (by linarith [(hx i).1]) ?_ ?_
  · simp only [Mark.cond, h.pole, h.form, h.modulus]
  all_goals simp only [abs_of_nonneg, n c γ, n' c γ, h.primes, ← mul_div_assoc]; gcongr; nlinarith [(hx i).1, (hx i).2, n' c γ]

end Frame
end FiniteCoverTheory.DivisibilityMarkings.Seesaw
