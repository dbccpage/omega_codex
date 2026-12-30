import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.LocalTermSum
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Av Fibre Carrier Heights

structure Plan (ι G A J : Type) [AddCommGroup A] where
  table : Table ι G A
  red (N : ℕ) : A →+ J → ZMod N
  base : ℕ
  width : J → ℝ
  margin : ℝ
  q : ℕ
  Δ : ℝ

namespace Plan
variable {ι G A J : Type} [AddCommGroup A] [Fintype J] (P : Plan ι G A J)

def modulus : ℕ := max P.base 1 * 2 ^ bits (∑ j, |P.width j| + |P.margin|)

instance : NeZero P.modulus := ⟨by simp [modulus]⟩

theorem dvd {x} (h : x ≤ ∑ j, |P.width j| + |P.margin|) : 2 ^ bits x ∣ P.modulus := (pow_dvd_pow 2 (bits_mono h)).mul_left _

theorem le_sum (j) : P.width j ≤ ∑ j, |P.width j| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := (|P.width ·|)) (by simp) (by simp))

def shape (c : Cond A) : Shape (J → ZMod P.modulus) (Fintype.card J) :=
  if c.modulus ∣ P.modulus then c.subgroups (P.red _) _ else .multiples J _ c.modulus (∑ j, |P.width j|)

def box : Shape (J → ZMod P.modulus) (Fintype.card J) := .ofCell (isCell_boxCells (.refl _) fun j => side_dvd _ (P.width j))

variable [Group G] (W : Ground G)

def pile (v : ℕ × G) : WeightedNestedPair (J → ZMod P.modulus) (Fintype.card J) :=
  if v.1 = P.q then ⟨P.box, 0, |P.Δ|, le_rfl, abs_nonneg _⟩ else P.table.indexedNestedPair W.Split P.shape v

def flag (v : ℕ × G) : W.Flag (J → ZMod P.modulus) := (P.pile W v).flag _

def excess (u : ℝ) : ℝ := W.excess u (translateAverage (P.flag W) (Real.exp 0) 1)

def piece [Finite G] (U u ξ : ℝ) : W.Flag (J → ZMod P.modulus) :=
  W.piece U (mass fun v => (P.pile W v).up + (P.pile W v).down) u ξ fun v => P.flag W (v.1, v.2 * 1⁻¹)

variable [Fintype ι]

def supp : Finset ℕ := insert P.q (.biUnion .univ P.table.set)

theorem markedAt {Good : ℕ → Prop} (h : ∀ q ∈ P.supp, Good q) : MarkedAt W.Split Good P.supp (P.pile W) where
  good := h
  zero v k := by
    simp only [supp, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists] at k
    exact (ite_eq_right k.1).trans (Table.pile_eq_zero_of_forall_notMem _ _ _ k.2)
  unsplit p γ γ' k := by simp only [pile, (P.table.isMarking W.Split P.shape).unsplit p γ γ' k]

end Plan

variable {I : Index} {X : Primes} {W : Ground X.G} {A : Carrier I} {B : FinAb I} {ι : Type} [Fintype ι]

structure Marks.Realises (C : Marks W B) (M : Marking X ι A) (t : I.K) (π : A.To B) (top R : I.K) : Prop where
  lt : R < top
  faithful : ((W.gen I).box M.width t).Faithful π
  loc_eq (σ) (ξ : I.K) {Y} : Y ≤ (W.gen I).box M.width t →
    (C.turn σ).loc ξ.out (Y.state π) = (W.pretheory I).gain (M.turn σ) ξ Y + top * (W.generic I).rank.dim Y
  le_box {σ ξ u N} : ((C.turn σ).av ξ).IsLayer (top - u) N → u ≤ R → N ≤ ((W.gen I).box M.width t).state π

variable (W) in
structure Marking.Suits (M : Marking X ι A) (P : ∀ i, Plan ι X.G (A i) (A.J i)) (t D E : I.K) : Prop where
  split {p} : X.Split p → W.Split p
  frames : M.Frames fun i => (P i).table
  red : ∀ᶠ i in I.𝒰, (P i).red = A.modAt i
  short : I.Short fun i => (P i).base
  width : ∃ τ, I.IsTameRepresentative τ t ∧ ∀ᶠ i in I.𝒰, ∀ j, (P i).width j = (M.width.out i j + τ i) * I.U i
  margin : I.IsTameRepresentative (fun i => |(P i).margin| / I.U i) E
  fresh : ∀ᶠ i in I.𝒰, ∀ b, (P i).q ∉ (P i).table.set b
  depth : I.IsTameRepresentative (fun i => |(P i).Δ|) D
  cond (b γ) : ∀ p ∈ M.primes b, (∀ s, ((W.gen I).box 0 s).map ((M.mark b γ).pole p) ≤ (W.gen I).box 0 (s + E)) ∧
    ∃ n : I.Z, n ≠ 0 ∧ n.size ≤ E ∧ (∀ x : (W.gen I).E A, (∃ y, x = n • y) ↔ ∃ y, x = (M.mark b γ).modulus p • y) ∧
      ∀ᶠ i in I.𝒰, (P i).table.cond b γ (p.out i) = (M.mark b γ).cond p n i ∧
        ((P i).base ≠ 0 ∧ n.out i ∣ (P i).base ∨ (M.mark b γ).form p = .id A ∧ (P i).base = 1 ∧ Odd (n.out i))

namespace Marking.Suits
variable {M : Marking X ι A} {P P' : ∀ i, Plan ι X.G (A i) (A.J i)} {t D E : I.K} (h : M.Suits W P t D E)
include h

theorem congr (e : ∀ᶠ i in I.𝒰, P i = P' i) : M.Suits W P' t D E where
  split := h.split
  frames := (e.and h.frames).mono fun _ h => by simpa only [h.1] using h.2
  red := (e.and h.red).mono fun _ h => h.1 ▸ h.2
  short := h.short.mono (e.mono fun _ e => by rw [e])
  width := h.width.imp fun _ h => ⟨h.1, (e.and h.2).mono fun _ h => h.1 ▸ h.2⟩
  margin := h.margin.congr (e.mono fun _ e => by rw [e])
  fresh := (e.and h.fresh).mono fun _ h => h.1 ▸ h.2
  depth := h.depth.congr (e.mono fun _ e => by rw [e])
  cond b γ p m := let ⟨a, n, b, c, d, k⟩ := h.cond b γ p m; ⟨a, n, b, c, d, (e.and k).mono fun _ h => h.1 ▸ h.2⟩

theorem exists_width : ∃ s, I.IsTameRepresentative (fun i => (∑ j, |(P i).width j|) / I.U i) s ∧ (W.gen I).box M.width t ≤ (W.gen I).box 0 s := by
  obtain ⟨τ, ht, e⟩ := h.width
  obtain ⟨r, hr, le⟩ := M.width.tame
  have : I.Tame fun i => (∑ j, |(P i).width j|) / I.U i := (A.tame.mul (hr.add ht.tame.abs)).of_le <| e.mono fun i e => by
    have p := I.U_pos i
    rw [abs_of_nonneg (by positivity), Finset.sum_div, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
    rw [e, abs_mul, abs_of_pos p, mul_div_cancel_right₀ _ p.ne']
    exact (abs_add_le ..).trans (by grw [le])
  refine ⟨_, this.is, fun x m => Model.mem_box_iff.2 fun j => ?_⟩
  by_cases z : ∀ᶠ i in I.𝒰, j i = none
  · simp [Hom.proj_none z]
  refine Model.β_mono ?_ (Model.mem_box_iff.1 m j)
  rw [BoxModel.val_zero, zero_add]
  refine ((M.width.is_val j).add ht).le this.is ((e.and (Ultrafilter.eventually_not.2 z)).mono fun i ⟨e, z⟩ => ?_)
  obtain ⟨k, z⟩ := Option.ne_none_iff_exists'.1 z
  rw [z, le_div_iff₀ (I.U_pos i)]
  exact (e k).ge.trans ((P i).le_sum k)

@[reducible] def modulus : Modulus I where
  val i := (P i).modulus
  tame := by
    obtain ⟨s, hs, -⟩ := h.exists_width
    refine ((Index.Tame.add h.short (hs.add h.margin).tame).add (I.tame_const 1).div_U.tame).of_le (.of_forall fun i => ?_)
    have := I.U_pos i
    have e : Real.log (max (P i).base 1 : ℕ) = Real.log (P i).base := by cases (P i).base <;> simp
    rw [abs_of_nonneg (by positivity), Plan.modulus, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), e,
      ← add_div, ← add_div, ← add_div, Int.cast_natCast, add_assoc]
    gcongr (_ + ?_) / _
    exact (log_bits _).2.trans (by rw [max_eq_left (by positivity)])

theorem le_size {s} (hs : I.IsTameRepresentative (fun i => (∑ j, |(P i).width j|) / I.U i) s) : s + E ≤ h.modulus.int.size :=
  (hs.add h.margin).le h.modulus.is_size <| .of_forall fun i => by
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((le_max_left _ 0).trans <| (log_bits _).1.trans <|
      Real.log_le_log (by positivity) (mod_cast Nat.le_of_dvd (NeZero.pos _) ((P i).dvd le_rfl))) (I.U_pos i).le

theorem nonneg : 0 ≤ E := I.is_zero.le h.margin (.of_forall fun i => div_nonneg (abs_nonneg _) (I.U_pos i).le)

theorem faithful : ((W.gen I).box M.width t).Faithful (A.toQuot h.modulus) :=
  let ⟨_, hs, le⟩ := h.exists_width
  Model.Noise.faithful le (A.separates_toQuot _ (by linarith [h.le_size hs, h.nonneg]))

theorem shaped {Y} (le : Y ≤ (W.gen I).box M.width t) (b γ p) (m : p ∈ M.primes b) :
    (M.mark b γ).Shaped W p (A.toQuot h.modulus) Y fun i => (P i).shape ((P i).table.cond b γ (p.out i)) := by
  obtain ⟨s, hs, sub⟩ := h.exists_width
  obtain ⟨pole, n, ne, size, same, e⟩ := h.cond b γ p m
  have long := h.le_size hs
  by_cases d : ∀ᶠ i in I.𝒰, n.out i ∣ (P i).modulus
  · have sub' : Y ≤ (W.gen I).box 0 h.modulus.int.size := (le.trans sub).trans (Model.box_mono (by linarith [h.nonneg]))
    refine (Mark.shaped_subgroups same h.modulus.int_ne_zero (A.toQuot_eq_zero _)
      (Index.Z.dvd_iff_out.2 ((h.modulus.out_int.and d).mono fun _ h => h.1 ▸ h.2)) sub' fun x k =>
        sub_mem (sub' k) (Model.box_mono long (pole s (Model.Noise.app_mem_map _ (sub (le k)))))).congr ?_
    filter_upwards [e, d, h.red] with i e d r
    rw [e.1, Plan.shape, r]
    exact ite_eq_left d
  have k := (e.and (Ultrafilter.eventually_not.2 d)).mono fun i h => h.1.2.resolve_left fun k =>
    h.2 (k.2.trans (by rw [Plan.modulus, max_eq_left (Nat.pos_of_ne_zero k.1)]; simp))
  refine (Mark.shaped_multiples same (N := h.modulus) ne k.exists.choose_spec.1 hs (le.trans sub) (by linarith)
    (fun i => (P i).dvd (by simp)) (k.mono fun i k => ?_)).congr
    ((e.and (Ultrafilter.eventually_not.2 d)).mono fun i h => by rw [h.1.1]; exact ite_eq_right h.2)
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  simpa [Plan.modulus, k.2.1] using (Int.isCoprime_two_left.2 k.2.2).pow_left

def weights : Weights W I := ⟨fun i => only X.G (P i).q |(P i).Δ|, fun _ _ => by unfold only; positivity,
  fun _ => isMarking_only .., by simpa using h.depth.tame⟩

theorem total_weights : h.weights.total = D := h.weights.is_total.unique h.depth (.of_forall fun _ => mass_only ..)

@[reducible] def piles : ClassicalMarkFamily W (A.quot h.modulus) where
  rank i := Fintype.card (A.J i)
  pile i := (P i).pile W
  isMarking i := ((P i).markedAt W (Good := fun _ => True) (by simp)).isMarking
  tame_rank := A.tame
  tame := by
    refine (((h.frames.is_mass h.split (B := A.quot h.modulus) fun i => (P i).shape).add h.weights.is_total).congr
      (h.fresh.mono fun i f => ?_)).tame
    rw [← mass_add ((Table.isMarking _ W.Split _).map fun p => p.up + p.down).toSupp (h.weights.isMarking i).toSupp]
    congr! 2 with v
    by_cases e : v.1 = (P i).q
    · simp [Plan.pile, weights, only, e, Table.pile_eq_zero_of_forall_notMem _ _ _ (e ▸ f)]
    · simp [Plan.pile, weights, only, e]

theorem realises {R} (lt : M.up + R < D) : h.piles.marks.Realises M t (A.toQuot h.modulus) (M.down + D) R := by
  let C := (h.frames.piles h.split (B := A.quot h.modulus) (fun i => (P i).shape) A.tame).marks
  have n := ((W.gen I).box M.width t).isSelfPairedNoise_state (A.toQuot h.modulus)
  have cell : IsCells (A := A.quot h.modulus) fun i => (P i).box.cong := Packing.isCells (fun _ => Shape.isCell_cong _) A.tame
  have is : (((W.gen I).box M.width t).state (A.toQuot h.modulus)).RepresentsState fun i => W.cellFlag (P i).box.cong := by
    obtain ⟨τ, ht, e⟩ := h.width
    rw [(spans_boxCells (B := A.quot h.modulus) (fun _ => .refl _) (π := A.toQuot h.modulus) (.of_forall fun _ _ _ => rfl) ht
      (fun i j => side_dvd _ ((P i).width j)) (e.mono fun i e j => e j ▸ log_side ((P i).dvd
        (le_add_of_le_of_nonneg ((P i).le_sum j) (abs_nonneg _))))).unique (spans_cells cell)]
    exact is_cells cell
  have k : ∀ᶠ i in I.𝒰, Neutral (W.cellFlag (P i).box.cong) := .of_forall fun i =>
    neutral_flag_add (W.neutral_chart _ (cell.reading i).isChart) (W.neutral_whole _)
  have z (σ : X.G) : ∀ᶠ i in I.𝒰, ∀ v : ℕ × X.G, v.1 = (P i).q → (C.turn σ).flag i v = 0 := h.fresh.mono fun i f v e =>
    (congrArg (WeightedNestedPair.flag _) (Table.pile_eq_zero_of_forall_notMem _ _ _ (by simpa [e]))).trans (WeightedNestedPair.flag_zero _)
  have e (σ) : ∀ᶠ i in I.𝒰, ∀ v, (h.piles.marks.turn σ).flag i v = ((C.turn σ).add (h.weights.marks is n.le_one k)).flag i v :=
    (z σ).mono fun i z v => by
      rw [Marks.add_flag]
      by_cases e : v.1 = (P i).q
      · rw [z v e]
        simp [Plan.pile, weights, only, e, WeightedNestedPair.flag, dil_nonpos le_rfl]
      · simp [Plan.pile, weights, only, e, dil_nonpos le_rfl, C]
  refine ⟨by linarith [M.up_nonneg, M.down_nonneg], h.faithful, fun σ ξ Y le => ?_, fun {σ ξ u N} l le => ?_⟩
  · have y := (Y.state (A.toQuot h.modulus)).flag.is_out
    rw [(Marks.is_loc _ ξ.out y).unique (Marks.is_loc ((C.turn σ).add (h.weights.marks is n.le_one k)) ξ.out y)
      ((e σ).mono fun i e => by simp only [e]), Marks.loc_add _ _ ((z σ).mono fun i z v => (em _).imp (z v) fun e => by
        simp [weights, only, e, dil_nonpos le_rfl]), Marks.loc_marks_of_le _ _ _ _ (Y.isSelfPairedNoise_state _) (Model.Noise.state_mono le),
      h.frames.loc_eq _ _ _ (h.shaped le), h.total_weights, (h.faithful.mono le).dim_state]
    ring
  · refine Marks.le_of_isLayer _ _ is n.le_one k n (Marks.average_congr₂ (e σ) ▸ l) ?_
    rw [Marks.turn_weight, Weights.total_turn, Frames.total_eq]
    linarith

theorem flag_eq (i) : h.piles.marks.flag i = (P i).flag W := rfl

theorem is_excess {v u} (hv : I.IsTameRepresentative v u) (pos : 0 ≤ u) :
    I.IsTameRepresentative (fun i => (P i).excess W (v i) / I.U i) ((h.piles.marks.av 0).above u).dim := by
  simpa only [Plan.excess, h.flag_eq, Pi.zero_apply] using State.is_excess (h.piles.marks.av_is_translateAverage 0) hv pos

end Marking.Suits
end FiniteCoverTheory.DivisibilityMarkings
