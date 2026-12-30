import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.MarkOnQuotient
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Av Fibre Carrier

variable {I : Index}

namespace PrimeSet
variable {α : I → Type} [∀ i, Inhabited (α i)] {f : I.P → ∀ i, α i}

theorem exists_table {J} {s : I.Seq J → PrimeSet I} (h : Indexed f) (hs : Internal s) :
    ∃ r : ∀ i, J i → ℕ → α i, ∀ j : I.Seq J, ∀ p ∈ s j, ∀ᶠ i in I.𝒰, r i (j i) (p.out i) = f p i := by
  classical
  obtain ⟨g, e⟩ := hs.indexedSet.plot internal_id.isPlot
  let k (i) (x : J i × ℕ) := if x.2 ∈ g i x.1 then x.2 else sInf (g i x.1 : Set ℕ)
  have ex (x : I.Seq fun i => J i × ℕ) : ∃ p : I.P, ∀ᶠ i in I.𝒰, p.out i = k i (x i) := by
    let t := s fun i => (x i).1
    have m (i) : (if (x i).2 ∈ t.set i then (x i).2 else sInf (t.set i : Set ℕ)) ∈ t.set i := by
      split_ifs with h; exacts [h, Nat.sInf_mem (s := (t.set i : Set ℕ)) (t.nonempty i)]
    exact ⟨_, ((Index.P.out_of (.of_forall fun i => t.prime i _ (m i)) (t.tame _ m)).and (e fun i => (x i).1)).mono
      fun i h => h.1.trans (by rw [h.2])⟩
  choose P hP using ex
  obtain ⟨r, hr⟩ := h.plot ((indexed_id.map k).internalP hP).isPlot
  refine ⟨fun i j k => r i (j, k), fun j p m => ?_⟩
  have : P (fun i => (j i, p.out i)) = p := Index.P.eq_iff_out.2 <| by
    filter_upwards [hP fun i => (j i, p.out i), e j, m] with i a b c using a.trans (ite_eq_left (b ▸ c))
  exact (hr fun i => (j i, p.out i)).mono fun i h => h.symm.trans (by rw [this])

def table (s : PrimeSet I) (f : I.P → ∀ i, α i) (i : I) (k : ℕ) : α i :=
  if k ∈ s.set i then Classical.epsilon (fun r : ∀ i, ℕ → α i => ∀ p ∈ s, ∀ᶠ i in I.𝒰, r i (p.out i) = f p i) i k else default

theorem table_eq {s : PrimeSet I} (h : Indexed f) {p} (m : p ∈ s) : ∀ᶠ i in I.𝒰, s.table f i (p.out i) = f p i := by
  obtain ⟨r, e⟩ := exists_table (J := fun _ => Unit) h (internal_const s)
  filter_upwards [m, Classical.epsilon_spec (p := fun r : ∀ i, ℕ → α i => ∀ p ∈ s, ∀ᶠ i in I.𝒰, r i (p.out i) = f p i)
    ⟨fun i => r i (), e fun _ => ()⟩ p m] with i a b using (ite_eq_left a).trans b

theorem indexed_table {T : Type*} [Plots I T] {s : T → PrimeSet I} (h : Indexed f) (hs : Internal s) :
    Indexed fun x => (s x).table f := ⟨fun {J x} hx => by
  obtain ⟨r, e⟩ := exists_table h (hs.comp hx.internal)
  obtain ⟨g, hg⟩ := hs.indexedSet.plot hx
  refine ⟨fun i j k => if k ∈ g i j then r i j k else default, fun j => ?_⟩
  have : ∀ᶠ i in I.𝒰, ∀ k ∈ (s (x j)).set i, (s (x j)).table f i k = r i (j i) k :=
    (eventually_forall _).2 fun p m => ((table_eq h m).and (e j p m)).mono fun _ h => h.1.trans h.2.symm
  filter_upwards [this, hg j] with i a b
  funext k
  rw [← b]
  split_ifs with m
  exacts [a k m, ite_eq_right m]⟩

end PrimeSet

structure Table (ι G A : Type) [AddCommGroup A] where
  set : ι → Finset ℕ
  cond : ι → G → ℕ → Cond A
  up : ι → G → ℝ
  down : ι → G → ℝ

namespace Table
variable {ι G A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite B] [Group G] {r : ℕ} (T : Table ι G A)
  (Split : ℕ → Prop) (S : Cond A → Shape B r)

def entry (b : ι) (γ : G) (p : ℕ) : WeightedNestedPair B r :=
  ⟨S (T.cond b γ p), |T.up b γ| / (T.set b).card, |T.down b γ| / (T.set b).card, by positivity, by positivity⟩

open Classical in
def indexedNestedPair (v : ℕ × G) : WeightedNestedPair B r := if h : ∃ b, v.1 ∈ T.set b then T.entry S h.choose (if Split v.1 then v.2 else 1) v.1 else 0

theorem pile_eq_zero_of_forall_notMem {v : ℕ × G} (h : ∀ b, v.1 ∉ T.set b) : T.indexedNestedPair Split S v = 0 := dite_eq_right (not_exists.2 h)

theorem isMarking [Fintype ι] : IsMarking Split (T.indexedNestedPair Split S) :=
  ⟨⟨.biUnion .univ T.set, fun _ h => T.pile_eq_zero_of_forall_notMem _ _ (by simpa using h)⟩, fun _ _ _ h => by simp [indexedNestedPair, h]⟩

end Table

variable {X : Primes} {W : Ground X.G} {A : Carrier I} {B : FinAb I} {ι : Type} [Fintype ι] {r : I → ℕ}

namespace Marking
variable (M : Marking X ι A)

theorem out_disjoint : ∀ᶠ i in I.𝒰, ∀ b b', ∀ k ∈ (M.primes b).set i, k ∈ (M.primes b').set i → b = b' := by
  simp only [eventually_all]
  exact fun b b' => (PrimeSet.eventually_forall _).2 fun p m =>
    Ultrafilter.eventually_imp.2 fun h => .of_forall fun _ => M.disjoint m h

theorem out_good : ∀ᶠ i in I.𝒰, ∀ b, ∀ k ∈ (M.primes b).set i, X.Good k :=
  eventually_all.2 fun _ => (PrimeSet.eventually_forall _).2 fun _ => M.good

theorem out_nonneg : ∀ᶠ i in I.𝒰, ∀ b γ, 0 ≤ (M.mark b γ).up.out i ∧ 0 ≤ (M.mark b γ).down.out i :=
  eventually_all.2 fun _ => eventually_all.2 fun _ =>
    (Index.K.out_nonneg (Mark.up_nonneg _)).and (Index.K.out_nonneg (Mark.down_nonneg _))

theorem mass_eq : ∀ᶠ i in I.𝒰, ∀ f : ℕ × X.G → ℝ, (∀ v : ℕ × X.G, (∀ b, v.1 ∉ (M.primes b).set i) → f v = 0) →
    mass f = ∑ b, ∑ p ∈ (M.primes b).set i, (∑ γ, f (p, γ)) / Nat.card X.G := M.out_disjoint.mono fun i d f h => by
  rw [mass_eq_sum (A := .biUnion .univ fun b => (M.primes b).set i) fun v k => h v (by simpa using k), Finset.sum_biUnion]
  exact fun b _ b' _ ne => Finset.disjoint_left.2 fun k x y => ne (d b b' k x y)

def table (i : I) : Table ι X.G (A i) where
  set b := (M.primes b).set i
  cond b γ := (M.primes b).table (fun p => (M.mark b γ).cond p ((M.mark b γ).modulus p)) i
  up b γ := (M.mark b γ).up.out i
  down b γ := (M.mark b γ).down.out i

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Mark.indexed_cond (m : Mark A) : Indexed fun p => m.cond p (m.modulus p) :=
  (Indexed.pair (f := fun p => (m.pole p).out) (g := fun p => (m.form p).out) ⟨m.internal_pole.plot⟩ ⟨m.internal_form.plot⟩).map₂
    m.internal_modulus.indexedZ fun _ x n => Cond.mk x.1 x.2 n

theorem table_cond {b p} (h : p ∈ M.primes b) (γ) :
    ∀ᶠ i in I.𝒰, (M.table i).cond b γ (p.out i) = (M.mark b γ).cond p ((M.mark b γ).modulus p) i :=
  PrimeSet.table_eq (M.mark b γ).indexed_cond h

def Frames (T : ∀ i, Table ι X.G (A i)) : Prop :=
  ∀ᶠ i in I.𝒰, (T i).set = (M.table i).set ∧ (T i).up = (M.table i).up ∧ (T i).down = (M.table i).down

theorem frames_table : M.Frames M.table := .of_forall fun _ => ⟨rfl, rfl, rfl⟩

namespace Frames
variable {M} {T : ∀ i, Table ι X.G (A i)} (h : M.Frames T) (split : ∀ {p}, X.Split p → W.Split p)
  (S : ∀ i, Cond (A i) → Shape (B i) (r i))
include h

variable (W) in
theorem eventually_pile_eq_zero : ∀ᶠ i in I.𝒰, ∀ v : ℕ × X.G, (∀ b, v.1 ∉ (M.primes b).set i) → (T i).indexedNestedPair W.Split (S i) v = 0 :=
  Eventually.mono h fun _ e _ k => Table.pile_eq_zero_of_forall_notMem _ _ _ (e.1 ▸ k)

include split

theorem eventually_pile_eq_entry : ∀ᶠ i in I.𝒰, ∀ b, ∀ k ∈ (M.primes b).set i, ∀ γ, ∃ γ', M.mark b γ' = M.mark b γ ∧
    (T i).indexedNestedPair W.Split (S i) (k, γ) = (T i).entry (S i) b γ' k := by
  have : ∀ᶠ i in I.𝒰, ∀ b, ∀ k ∈ (M.primes b).set i, W.Split k ∨ ∀ γ, M.mark b γ = M.mark b 1 :=
    eventually_all.2 fun b => (PrimeSet.eventually_forall _).2 fun p m =>
      (M.split b).elim (fun h => (h p m).mono fun _ h => .inl (split h)) fun h => .of_forall fun _ => .inr h
  filter_upwards [h, this, M.out_disjoint] with i e s d b k m γ
  have ex : ∃ b, k ∈ (T i).set b := ⟨b, e.1 ▸ m⟩
  rw [Table.indexedNestedPair, dite_eq_left ex, ← d b ex.choose k m (congrFun e.1 _ ▸ ex.choose_spec :)]
  refine ⟨_, ?_, rfl⟩
  split_ifs with c
  exacts [rfl, ((s b k m).resolve_left c γ).symm]

theorem depths : ∀ᶠ i in I.𝒰, ∀ b, ∀ k ∈ (M.primes b).set i, ∀ γ,
    ((T i).indexedNestedPair W.Split (S i) (k, γ)).up = (M.mark b γ).up.out i / ((M.primes b).set i).card ∧
    ((T i).indexedNestedPair W.Split (S i) (k, γ)).down = (M.mark b γ).down.out i / ((M.primes b).set i).card := by
  filter_upwards [h, h.eventually_pile_eq_entry split S, M.out_nonneg] with i e k n b p m γ
  obtain ⟨γ', x, y⟩ := k b p m γ
  simp only [y, Table.entry, e, table, x, abs_of_nonneg (n b γ).1, abs_of_nonneg (n b γ).2, and_self]

theorem is_mass : I.IsTameRepresentative (fun i => mass fun v => ((T i).indexedNestedPair W.Split (S i) v).up + ((T i).indexedNestedPair W.Split (S i) v).down)
    (M.up + M.down) := by
  simp only [up, down, ← Finset.sum_add_distrib, ← add_div]
  refine (Index.is_sum _ fun b _ => (Index.is_sum _ fun γ _ => (M.mark b γ).up.is_out.add (M.mark b γ).down.is_out).div
    (I.is_natCast _) (by simp)).congr ?_
  filter_upwards [M.mass_eq, h.eventually_pile_eq_zero W S, h.depths split S] with i e z d
  rw [e _ fun v k => by simp [z v k]]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : (((M.primes b).set i).card : ℝ) ≠ 0 := mod_cast ((M.primes b).nonempty i).card_ne_zero
  simp +contextual only [d b, ← add_div, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card]
  field_simp

variable (tame : I.Tame fun i => r i)

abbrev piles : ClassicalMarkFamily W B := ⟨r, fun i => (T i).indexedNestedPair W.Split (S i), fun _ => Table.isMarking .., tame, (h.is_mass split S).tame⟩

theorem total_eq : (h.piles split S tame).marks.weight.total = M.up + M.down := (h.is_mass split S).eq

theorem loc_eq {π : A.To B} {Y}
    (k : ∀ b γ, ∀ p ∈ M.primes b, (M.mark b γ).Shaped W p π Y fun i => S i ((T i).cond b γ (p.out i))) (σ) (ξ : I.K) :
    ((h.piles split S tame).marks.turn σ).loc ξ.out (Y.state π) =
      (W.pretheory I).gain (M.turn σ) ξ Y + M.down * (W.generic I).rank.dim Y := by
  set P := h.piles split S tame
  have y := (Y.state π).flag.is_out
  have is (b) := (M.primes b).is_terms y ξ.is_out
    (c := fun i v => ((((M.mark b (v.2 * σ⁻¹)).up.out i : ℝ) • W.cellFlag (P.pile i (v.1, v.2 * σ⁻¹)).pole) + (((M.mark b (v.2 * σ⁻¹)).down.out i : ℝ) • W.cellFlag (P.pile i (v.1, v.2 * σ⁻¹)).cong)))
    fun p _ γ => P.is_smul_pole_add_smul_cong (fun i => (p.out i, γ * σ⁻¹)) (M.mark b (γ * σ⁻¹)).up.is_out (M.mark b (γ * σ⁻¹)).down.is_out
  refine (((P.marks.turn σ).is_loc ξ.out y).unique (Index.is_sum .univ fun b _ => is b) ?_).trans ?_
  · filter_upwards [M.mass_eq, h.eventually_pile_eq_zero W S, h.depths split S, M.out_nonneg] with i e z d n
    rw [← Finset.sum_div, loc, e _ fun v k => by simp [P, z (v.1, v.2 * σ⁻¹) k, J_zero]]
    refine congrArg (· / _) <| Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p m =>
      congrArg (· / _) <| Finset.sum_congr rfl fun γ _ => ?_
    have a := (n b (γ * σ⁻¹)).1
    have c := (n b (γ * σ⁻¹)).2
    simp (disch := positivity) only [Marks.turn_flag, ClassicalMarkFamily.marks_flag, WeightedNestedPair.flag, flag_smul_add, P, d b p m, GaussianFoundations.Flag.smul_smul,
      mul_comm_div]
  rw [← M.turn_down σ, Pretheory.gain, down, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have int (m : Mark A) (γ δ) : Internal fun p => W.reductionLocalTerm m p γ δ Y := (Ground.internal_reductionLocalTerm m γ).comp (f := (·, δ, Y)) (by fun_prop)
  rw [Family.mean_congr _ (g := fun p => (∑ γ, let m := M.mark b (γ * σ⁻¹)
    (m.up + m.down) * W.reductionLocalTerm m p γ (ξ + (m.up + m.down).log - (M.primes b).logCard) Y) / (Fintype.card X.G : I.K))]
  · dsimp only
    rw [Family.mean_div _ _, Family.mean_finset_sum _ _, div_mul_eq_mul_div, ← add_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr! 2 with γ
    rw [Family.mean_const_mul _ _]
    exact (sub_add_cancel _ _).symm
  intro p m
  rw [PrimeSet.mem_family] at m
  congr! 2 with γ
  obtain ⟨γ', e⟩ := Ultrafilter.eventually_exists_iff.1 (((h.eventually_pile_eq_entry split S).and m).mono fun i h => h.1 b _ h.2 (γ * σ⁻¹))
  obtain ⟨V, le, n, f, Q, C, sQ, sC, hV⟩ := e.exists.choose_spec.1 ▸ (k b γ' p m).congr (e.mono fun _ e => congrArg WeightedNestedPair.toShape e.2)
  obtain rfl : Q = P.pole fun i => (p.out i, γ * σ⁻¹) := sQ.unique (spans_cells _)
  obtain rfl : C = P.cong fun i => (p.out i, γ * σ⁻¹) := sC.unique (spans_cells _)
  dsimp only
  rw [add_sub_right_comm]
  exact Ground.localTerm_mark_eq_mul_fit n f le (State.neutral_of_read (P.isCells_pole _).reading (is_cells _))
    (State.neutral_of_read (P.isCells_cong _).reading (is_cells _)) (isSelfPairedNoise_cells _) (isSelfPairedNoise_cells _) (P.pole_le _)
    (fun x h => (hV x h).1) (fun x h => (hV x h).2) _ _

end Frames

def _root_.FiniteCoverTheory.DivisibilityMarkings.Table.product {G A : Type} [Fintype G] [AddCommGroup A] (T : Table ι G A) : ℤ :=
  ∏ b, ∏ γ, ∏ k ∈ T.set b, (T.cond b γ k).modulus

theorem product_ne_zero : ∀ᶠ i in I.𝒰, (M.table i).product ≠ 0 := by
  simp only [Table.product, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, eventually_all]
  exact fun b γ => (M.primes b).eventually_forall.2 fun p m =>
    ((M.table_cond m γ).and (Index.Z.ne_zero_iff.1 ((M.mark b γ).modulus_ne_zero p))).mono fun _ h => h.1 ▸ h.2

theorem dvd_product {b p} (m : p ∈ M.primes b) (γ) : ∀ᶠ i in I.𝒰, ((M.mark b γ).modulus p).out i ∣ (M.table i).product := by
  filter_upwards [M.table_cond m γ, m] with i e m
  exact (congrArg Cond.modulus e).symm.dvd.trans <| (Finset.dvd_prod_of_mem (fun k => ((M.table i).cond b γ k).modulus) m).trans <|
    .trans (Finset.dvd_prod_of_mem (fun γ => ∏ k ∈ (M.table i).set b, ((M.table i).cond b γ k).modulus) (Finset.mem_univ γ))
      (Finset.dvd_prod_of_mem (fun b => ∏ γ, ∏ k ∈ (M.table i).set b, ((M.table i).cond b γ k).modulus) (Finset.mem_univ b))

theorem short_product (few : ∀ b, (M.primes b).IsSparsePrimeSet) : I.Short fun i => (M.table i).product := by
  have prod {κ : Type} [Fintype κ] {f : κ → I → ℤ} (h : ∀ k, I.Short (f k)) : I.Short fun i => ∏ k, f k i := by
    rw [← Finset.prod_fn]
    exact Finset.prod_induction _ _ (fun _ _ => .mul) (I.short_const 1) fun k _ => h k
  refine prod fun b => prod fun γ => ?_
  have := (M.primes b).is_mean (f := fun p => ((M.mark b γ).modulus p).size)
    (r := fun i k => Real.log ((M.table i).cond b γ k).modulus / I.U i)
    fun p m => (Index.Z.is_size _).congr ((M.table_cond m γ).mono fun i e => by rw [e]; rfl)
  refine (this.tame.mul (few b)).mono (M.product_ne_zero.mono fun i ne => le_of_eq ?_)
  simp only [Table.product, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at ne
  rw [div_mul_cancel₀ _ (mod_cast ((M.primes b).nonempty i).card_ne_zero), Int.cast_prod,
    Real.log_prod fun k m => mod_cast ne b γ k m, Finset.sum_div]
  rfl

theorem exists_multiple (few : ∀ b, (M.primes b).IsSparsePrimeSet) : ∃ N ≠ 0, ∀ b γ, ∀ p ∈ M.primes b, (M.mark b γ).modulus p ∣ N :=
  have o := Index.Z.out_mk (M.short_product few)
  ⟨_, Index.Z.ne_zero_iff.2 ((o.and M.product_ne_zero).mono fun _ h => h.1.trans_ne h.2), fun _ γ _ m =>
    Index.Z.dvd_iff_out.2 ((o.and (M.dvd_product m γ)).mono fun _ h => h.1 ▸ h.2)⟩

variable (split : ∀ {p}, X.Split p → W.Split p)

abbrev subgroups (π : A.To B) : ClassicalMarkFamily W B :=
  M.frames_table.piles split (r := fun _ => 0) (fun i c => c.subgroups (π i) 0) (I.tame_const _)

theorem loc_subgroups {π : A.To B} {Y} {N : I.Z} (ne : N ≠ 0) (hπ : ∀ᶠ i in I.𝒰, ∀ a, π i a = 0 ↔ ∃ b, a = N.out i • b)
    (dvd : ∀ b γ, ∀ p ∈ M.primes b, (M.mark b γ).modulus p ∣ N) (le : Y ≤ (W.gen I).box 0 N.size)
    (le' : ∀ b γ, ∀ p ∈ M.primes b, ∀ x ∈ Y, x - (M.mark b γ).pole p x ∈ (W.gen I).box 0 N.size) (σ) (ξ : I.K) :
    ((M.subgroups split π).marks.turn σ).loc ξ.out (Y.state π) =
      (W.pretheory I).gain (M.turn σ) ξ Y + M.down * (W.generic I).rank.dim Y :=
  Frames.loc_eq _ _ _ _ (fun b γ p m => (Mark.shaped_subgroups (fun _ => .rfl) ne hπ (dvd b γ p m) le (le' b γ p m)).congr
    ((M.table_cond m γ).mono fun _ e => by rw [e])) σ ξ

end Marking
end FiniteCoverTheory.DivisibilityMarkings
