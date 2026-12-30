import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Part01
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.KernelImageDegrees
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Av Fibre Carrier

protected structure Primes.Laws (X : Primes) (W : Ground X.G) extends Laws W where
  good {p} : X.Good p → Good p ∧ p ≠ 2
  split {p} : X.Split p → W.Split p

section
variable {G : Type} [Group G] [Fintype G] {W : Ground G} (L : Laws W)

abbrev Laws.primes : Primes where
  G := G
  Good p := L.Good p ∧ p ≠ 2
  Split p := W.Split p ∧ p ≠ 2
  prime h := L.prime h.1
  eventually_good := (L.eventually_good.and (eventually_ne_atTop 2)).mono fun _ h k => ⟨h.1 k, h.2⟩
  good_of_split := .imp_left L.good_of_split
  share := L.share.imp fun c h => ⟨h.1, (h.2.and (eventually_gt_atTop (Real.log 2))).mono fun x h => h.1.trans <| by
    refine Nat.cast_le.2 (Finset.card_le_card fun p m => ?_)
    simp only [Finset.mem_filter] at m ⊢
    refine ⟨m.1, m.2, ?_⟩
    rintro rfl
    simp [window, ((Real.log_lt_iff_lt_exp two_pos).1 h.2).not_ge] at m⟩

def Laws.forPrimes : L.primes.Laws W := ⟨L, id, And.left⟩

end

variable {I : Index} {X : Primes} {W : Ground X.G} {A : Carrier I} {B : FinAb I} {ι : Type} [Fintype ι]

def Table.bound {i} (T : Table ι X.G (A i)) : ℕ := ∑ c : ι × X.G, (T.set c.1 ×ˢ .univ).sup fun x : ℕ × _ × Option _ =>
  (T.cond c.1 c.2 x.1).modulus.natAbs + (x.2.2.elim 0 (A.coord i ((T.cond c.1 c.2 x.1).pole (A.unit i x.2.1)))).natAbs

namespace Marking
variable (M : Marking X ι A)

theorem short_bound : I.Short fun i => (M.table i).bound := by
  simp only [Table.bound, Nat.cast_sum, ← Finset.sum_fn]
  refine Finset.sum_induction _ _ (fun _ _ => .add) (I.short_const 0) fun ⟨b, γ⟩ _ => ?_
  have key {κ : I → Type} (T : ∀ i, Finset (κ i)) (f : ∀ i, κ i → ℕ) (ne : ∀ i, (T i).Nonempty)
      (h : ∀ x : ∀ i, κ i, (∀ i, x i ∈ T i) → I.Short fun i => f i (x i)) : I.Short fun i => ((T i).sup (f i) : ℕ) := by
    choose x m e using fun i => (T i).exists_mem_eq_sup (ne i) (f i)
    simpa only [e] using h x m
  refine key _ _ (fun i => ((M.primes b).nonempty i).product Finset.univ_nonempty) fun x m => ?_
  replace m (i) := (Finset.mem_product.1 (m i)).1
  have o := Index.P.out_of (.of_forall fun i => (M.primes b).prime i _ (m i)) ((M.primes b).tame _ m)
  generalize Index.P.of _ _ _ = p at o
  refine (((M.mark b γ).modulus p).short.abs.add (short_int.1 <| (Hom.proj A fun i => (x i).2.2).short <|
    ((M.mark b γ).pole p).short (A.short_unit fun i => (x i).2.1)).abs).mono ?_
  filter_upwards [o, M.table_cond (b := b) (p := p) (o.mono fun i e => e ▸ m i) γ] with i o e
  simp [← o, e, Mark.cond, Hom.proj_out]

theorem le_bound {b p} (m : p ∈ M.primes b) (γ) : ∀ᶠ i in I.𝒰, ∀ k l, |((M.mark b γ).modulus p).out i| +
    |Option.elim l 0 (A.coord i (((M.mark b γ).pole p).out i (A.unit i k)))| ≤ |(Index.Z.mk fun i => (M.table i).bound).out i| := by
  filter_upwards [m, M.table_cond m γ, Index.Z.out_mk M.short_bound] with i m e o k l
  rw [o, Nat.abs_cast, Int.abs_eq_natAbs, Int.abs_eq_natAbs, ← Nat.cast_add, Nat.cast_le]
  exact (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ (b, γ))).trans' <|
    Finset.le_sup_of_le (b := (p.out i, k, l)) (Finset.mem_product.2 ⟨m, Finset.mem_univ _⟩) (by simp only [e]; rfl)

open Classical in
def plan (τ υ x : I → ℝ) (q : I → ℕ) (i : I) : Plan ι X.G (A i) (A.J i) where
  table := M.table i
  red := A.modAt i
  base := if ∀ b γ, (M.mark b γ).form = (fun _ => .id A) ∧ ∃ θ, (M.mark b γ).modulus = (·.pow θ) then 1
    else (M.table i).product.natAbs
  width j := (M.width.out i j + τ i) * I.U i
  margin := Real.log (M.table i).bound + |x i|
  q := q i
  Δ := M.up.out i + |υ i| + 1

theorem marking_compatible_pieces (L : X.Laws W) {τ υ x q t R} (ht : I.IsTameRepresentative τ t) (hR : I.IsTameRepresentative υ R) (hx : I.Tame fun i => |x i| / I.U i)
    (hq : ∀ i b, q i ∉ (M.primes b).set i) : M.Suits W (M.plan τ υ x q) t (M.up + |R| + 1)
      ((Index.Z.mk fun i => (M.table i).bound).size + I.st fun i => |x i| / I.U i) where
  split := L.split
  frames := M.frames_table
  red := .of_forall fun _ => rfl
  short := by
    simp only [plan]
    split_ifs with h
    · exact I.short_const _
    · simpa using (M.short_product (M.few.resolve_right fun k => h fun b γ => (k b γ).2)).abs
  width := ⟨τ, ht, .of_forall fun _ _ => rfl⟩
  margin := ((Index.Z.is_size _).add hx.is).congr <| (Index.Z.out_mk M.short_bound).mono fun i e => by
    rw [e, ← add_div, Int.cast_natCast]
    exact congrArg (· / _) (abs_of_nonneg (by positivity)).symm
  fresh := .of_forall hq
  depth := abs_of_nonneg (a := M.up + |R| + 1) (by have := M.up_nonneg; positivity) ▸ ((M.up.is_out.add hR.abs).add I.is_one).abs
  cond b γ p m := by
    have pos := I.is_zero.le hx.is (.of_forall fun i => div_nonneg (abs_nonneg _) (I.U_pos i).le)
    refine ⟨fun s => (map_box_le s ((M.le_bound m γ).mono fun i h k l => le_of_add_le_of_nonneg_right (h k l) (abs_nonneg _))).trans
      (Model.box_mono (by linarith)), _, (M.mark b γ).modulus_ne_zero p, le_add_of_le_of_nonneg (Index.Z.size_le_size <|
        (M.le_bound m γ).mono fun i h => le_of_add_le_of_nonneg_left (h none none) (abs_nonneg _)) pos, fun _ => .rfl,
      (M.table_cond m γ).and ?_⟩
    simp only [plan]
    split_ifs with h
    · obtain ⟨f, θ, e⟩ := h b γ
      filter_upwards [p.out_pow θ, M.good m] with i o g
      exact .inr ⟨congrFun f p, rfl, by rw [e, o]; exact .pow (mod_cast (X.prime g).odd_of_ne_two (L.good g).2)⟩
    · exact (M.product_ne_zero.and (M.dvd_product m γ)).mono fun _ h => .inl (by simpa using h)

theorem indexed_plan_of_indexed {T : Type*} [Plots I T] {M : T → Marking X ι A} {m w} {τ υ : T → I → ℝ} (F : (ι → Finset ℕ) → ℕ)
    (e : ∀ j, (M j).mark = m ∧ (M j).width = w) (h : ∀ b, Internal fun j => (M j).primes b) (hτ : Indexed τ) (hυ : Indexed υ) :
    Indexed fun j => (M j).plan (τ j) (υ j) 0 fun i => F fun b => ((M j).primes b).set i := by
  classical
  have pi {κ : Type} [Fintype κ] {α : I → Type} {f : κ → T → ∀ i, α i} (h : ∀ k, Indexed (f k)) : Indexed fun j i k => f k j i :=
    ⟨fun hp => by
      choose g e using fun k => (h k).plot hp
      exact ⟨fun i j k => g k i j, fun j => (eventually_all.2 (e · j)).mono fun _ => funext⟩⟩
  have table := (pi fun b => (h b).indexedSet).map₂ (pi fun b => pi fun γ => PrimeSet.indexed_table (m b γ).indexed_cond (h b))
    fun i s c => Table.mk s c (fun b γ => (m b γ).up.out i) fun b γ => (m b γ).down.out i
  refine (table.map₂ (hτ.pair hυ) fun i T x => Plan.mk T (A.modAt i)
    (if ∀ b γ, (m b γ).form = (fun _ => .id A) ∧ ∃ θ, (m b γ).modulus = (·.pow θ) then 1 else T.product.natAbs)
    (fun j => (w.out i j + x.1) * I.U i) (Real.log T.bound + |0|) (F T.set)
    (((∑ b, (∑ γ, (m b γ).up) / Fintype.card X.G : I.K)).out i + |x.2| + 1)).congr fun j => .of_forall fun i => ?_
  obtain ⟨a, b⟩ := e j
  clear e table
  subst a b
  rfl

structure IsMax (W : Ground X.G) (t ξ u h : I.K) : Prop where
  le {Y H} : Y ≤ (W.gen I).box M.width t → Y.FreeCarrierHeightLE ξ H → (W.pretheory I).gain M ξ Y - H + u * (W.generic I).rank.dim Y ≤ h
  attained : ∃ Y ≤ (W.gen I).box M.width t, Y.FreeCarrierHeightLE ξ ((W.pretheory I).gain M ξ Y + u * (W.generic I).rank.dim Y - h)

variable {M} in
theorem IsMax.unique {t ξ u a b} (h : M.IsMax W t ξ u a) (k : M.IsMax W t ξ u b) : a = b := by
  obtain ⟨Y, x, y⟩ := h.attained
  obtain ⟨Z, x', y'⟩ := k.attained
  linarith [k.le x y, h.le x' y']

end Marking

namespace Marks.Realises
variable {C : Marks W B} {M : Marking X ι A} {π : A.To B} {t top R u ξ : I.K} {σ : X.G} (h : C.Realises M t π top R) (le : u ≤ R)
include h le

theorem isPiece_iff {Y} (sub : Y ≤ (W.gen I).box M.width t) : (C.turn σ).IsPiece ξ.out (top - u) (Y.state π) ↔
    Y.FreeCarrierHeightLE ξ ((W.pretheory I).gain (M.turn σ) ξ Y + u * (W.generic I).rank.dim Y - (((C.turn σ).av ξ.out).above (top - u)).dim) := by
  have e : (W.pretheory I).gain (M.turn σ) ξ Y + u * (W.generic I).rank.dim Y =
      (C.turn σ).loc ξ.out (Y.state π) - (top - u) * (Y.state π).dim := by
    rw [h.loc_eq σ ξ sub, (h.faithful.mono sub).dim_state]
    ring
  rw [(h.faithful.embeds sub).ht_iff, e]
  exact ⟨(·.ht), (⟨by linarith [h.lt], Y.isSelfPairedNoise_state π, ·⟩)⟩

theorem exists_state {N} (k : (C.turn σ).IsPiece ξ.out (top - u) N) : ∃ Y ≤ (W.gen I).box M.width t, Y.state π = N :=
  Model.Noise.exists_state k.isSelfPairedNoise (h.le_box k.isLayer le)

theorem isMax (σ ξ) : (M.turn σ).IsMax W t ξ u (((C.turn σ).av ξ.out).above (top - u)).dim := by
  have pos : 0 < top - u := by linarith [h.lt]
  refine ⟨fun {Y H} sub k => ?_, ?_⟩
  · have := (C.turn σ).deg_le_above (k B π) (Y.isSelfPairedNoise_state π).le_one pos.le
    rw [h.loc_eq σ ξ sub, (h.faithful.mono sub).dim_state] at this
    linarith
  obtain ⟨N, k, -⟩ := (C.turn σ).exists_piece_is ξ.out (Weights.is_total _) le_rfl (Index.K.is_out _) pos
  obtain ⟨Y, sub, rfl⟩ := h.exists_state le k
  exact ⟨Y, sub, (h.isPiece_iff le sub).1 k⟩

end Marks.Realises

theorem Model.Noise.is_state_congr {φ : Fibre I} {J : I → Type} {β : ∀ i, J i → Type} [∀ i j, AddCommGroup (β i j)]
    [∀ i j, Finite (β i j)] (π : ∀ i j, A i →+ β i j) (y : ∀ i j, (φ.S i).Flag (β i j)) {Y : φ.free.Noise A} {j k : ∀ i, J i}
    (e : ∀ᶠ i in I.𝒰, j i = k i) {s} (t) (h : (Y.state (B := ⟨⟨fun i => β i (j i), s⟩⟩) fun i => π i (j i)).RepresentsState fun i => y i (j i)) :
    (Y.state (B := ⟨⟨fun i => β i (k i), t⟩⟩) fun i => π i (k i)).RepresentsState fun i => y i (k i) := by
  have (i) (a b : J i) : ∃ g : β i a →+ β i b, a = b → HEq g (AddMonoidHom.id (β i a)) := by
    obtain rfl | ne := eq_or_ne a b
    exacts [⟨_, fun _ => .rfl⟩, ⟨0, (absurd · ne)⟩]
  choose g hg using this
  have key (i a b) (e : a = b) : (∀ x, g i a b (π i a x) = π i b x) ∧
      dist ((φ.slices i).push 1 (g i a b) (y i a) 0) (y i b) = dist ((φ.slices i).push 1 id (y i a) 0) (y i a) := by
    subst e
    rw [eq_of_heq (hg i a a rfl)]
    exact ⟨fun _ => rfl, rfl⟩
  have push {C : FinAb I} := State.is_push (Z' := (⊥ : φ.State C)) h Flag.is_zero I.is_one zero_le_one
    ((isSelfPairedNoise_state _ _).le_one.trans State.one_smul.ge) bot_le
  have a := push (C := ⟨⟨fun i => β i (k i), t⟩⟩) fun i => g i (j i) (k i)
  have b := push (.id _)
  rw [sup_bot_eq, map_state (π' := fun i => π i (k i)) (e.mono fun i e => (key i _ _ e).1)] at a
  rw [sup_bot_eq, map_state (π' := fun i => π i (j i)) (.of_forall fun _ _ => rfl)] at b
  exact a.of_near (Index.Tiny.mono ((b.eq_iff h).1 rfl) (e.mono fun i e => (congrArg (|· ^ 2 / I.U i|) (key i _ _ e).2).le))

namespace Primes.Laws
variable (L : X.Laws W) (M : Marking X ι A)

theorem exists_fresh : ∃ C : ℝ, ∀ S : Finset ℕ, ∃ q, L.Good q ∧ q ∉ S ∧ Real.log q ≤ C + ∑ k ∈ S, Real.log k := by
  obtain ⟨n, h⟩ := eventually_atTop.1 L.eventually_good
  refine ⟨Real.log (2 * (n + 1)), fun S => ?_⟩
  have pos : 0 < ∏ k ∈ S, max k 1 := by positivity
  obtain ⟨q, p, lt, le⟩ := Nat.bertrand ((n + 1) * ∏ k ∈ S, max k 1) (by positivity)
  refine ⟨q, h q (by nlinarith) p, fun m => ?_, ?_⟩
  · nlinarith [Nat.le_of_dvd pos (Finset.dvd_prod_of_mem _ m), le_max_left q 1]
  refine (Real.log_le_log (mod_cast p.pos) (Nat.cast_le.2 le)).trans_eq ?_
  rw [← mul_assoc, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_prod, Real.log_prod fun _ _ => by positivity]
  congr! 2 with k
  · simp
  · cases k <;> simp

def fresh (p : ℕ) (s : ι → Finset ℕ) : ℕ := (L.exists_fresh.choose_spec (insert p (.biUnion .univ s))).choose

theorem fresh_spec (p) (s : ι → Finset ℕ) : L.Good (L.fresh p s) ∧ L.fresh p s ≠ p ∧ ∀ b, L.fresh p s ∉ s b :=
  have h := (L.exists_fresh.choose_spec (insert p (.biUnion .univ s))).choose_spec
  ⟨h.1, fun e => h.2.1 (Finset.mem_insert.2 (.inl e)), fun b m =>
    h.2.1 (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, m⟩))⟩

theorem markedAt {M : Marking X ι A} {P t D E} (h : M.Suits W P t D E) (k : ∀ i, L.Good (P i).q) :
    ∀ᶠ i in I.𝒰, MarkedAt W.Split L.Good (P i).supp (h.piles.pile i) := (M.out_good.and h.frames).mono fun i ⟨g, e⟩ =>
  (P i).markedAt W <| (Finset.forall_mem_insert ..).2 ⟨k i, fun q m =>
    let ⟨b, _, m⟩ := Finset.mem_biUnion.1 m; (L.good (g b q (congrFun e.1 b ▸ m :))).1⟩

structure Realisation (t R s : I.K) (p : I.P) where
  N : Modulus I
  piles : ClassicalMarkFamily W (A.quot N)
  supp : I → Finset ℕ
  top : I.K
  realises : piles.marks.Realises M t (A.toQuot N) top R
  markedAt : ∀ᶠ i in I.𝒰, MarkedAt W.Split L.Good (supp i) (piles.pile i)
  nonempty (i) : (supp i).Nonempty
  notMem : ∀ᶠ i in I.𝒰, p.out i ∉ supp i
  conductor : ∀ᶠ i in I.𝒰, 1 + Real.log (p.out i) + ∑ q ∈ supp i, Real.log q ≤
    2 * (Real.log (I.U i) + Real.log (p.out i) + ∑ b, ∑ q ∈ (M.primes b).set i, Real.log q)
  separates : A.Separates (A.toQuot N) s
  dvd (i) : 2 ^ bits (s.out i * I.U i) ∣ N.val i

theorem nonempty_realisation (t R s : I.K) {p : I.P} (h : ∀ b, p ∉ M.primes b) : Nonempty (L.Realisation M t R s p) := by
  have k := M.marking_compatible_pieces L (x := fun i => s.out i * I.U i) (q := fun i => L.fresh (p.out i) (M.table i).set) t.is_out R.is_out
    (by simpa [abs_of_pos (I.U_pos _), (I.U_pos _).ne'] using s.is_out.tame.abs) fun _ => (L.fresh_spec _ _).2.2
  have dvd (i) : 2 ^ bits (s.out i * I.U i) ∣ k.modulus.val i := Plan.dvd _ <| le_add_of_nonneg_of_le (by positivity) <|
    (le_add_of_nonneg_of_le (Real.log_natCast_nonneg _) (le_abs_self _)).trans (le_abs_self _)
  have free : ∀ᶠ i in I.𝒰, p.out i ∉ Finset.univ.biUnion (M.table i).set :=
    (eventually_all.2 fun b => Ultrafilter.eventually_not.2 (h b)).mono fun _ h => by simpa [Marking.table] using h
  refine ⟨k.modulus, k.piles, _, _, k.realises (by linarith [le_abs_self R]), L.markedAt k fun _ => (L.fresh_spec _ _).1,
    fun _ => Finset.insert_nonempty .., free.mono fun i h m => (Finset.mem_insert.1 m).elim (L.fresh_spec _ _).2.1.symm h, ?_,
    A.separates_toQuot _ (s.is_out.le k.modulus.is_size (.of_forall fun i => (le_div_iff₀ (I.U_pos i)).2 <| (le_max_left _ 0).trans <|
      (log_bits _).1.trans (Real.log_le_log (by positivity) (Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos _) (dvd i)))))), dvd⟩
  filter_upwards [free, M.out_disjoint, (Real.tendsto_log_atTop.comp I.tendsto).eventually_ge_atTop
    ((1 + L.exists_fresh.choose) / 2)] with i free d (large : _ ≤ Real.log _)
  obtain ⟨-, a, b⟩ := (L.exists_fresh.choose_spec (insert (p.out i) (.biUnion .univ (M.table i).set))).choose_spec
  replace b := b.trans_eq (congrArg _ (Finset.sum_insert free))
  have e : ∑ q ∈ .biUnion .univ (M.table i).set, Real.log (q : ℕ) = ∑ b, ∑ q ∈ (M.primes b).set i, Real.log q :=
    Finset.sum_biUnion fun b _ b' _ ne => Finset.disjoint_left.2 fun k x y => ne (d b b' k x y)
  refine (congrArg _ (Finset.sum_insert (mt Finset.mem_insert_of_mem a))).trans_le ?_
  linarith

variable {L M} in
theorem Realisation.at {t R s p} (r : L.Realisation M t R s p) : r.piles.marks.IsSupportedAtGoodPrimes L.toLaws r.supp :=
  r.markedAt.mono fun _ h => h.map (WeightedNestedPair.flag _)

abbrev plan (τ υ : I → ℝ) := M.plan τ υ 0 fun i => L.fresh 0 fun b => (M.primes b).set i

theorem suits {τ υ t u} (h : I.IsTameRepresentative τ t) (k : I.IsTameRepresentative υ u) : M.Suits W (L.plan M τ υ) t (M.up + |u| + 1)
    ((Index.Z.mk fun i => (M.table i).bound).size + I.st fun i => |0| / I.U i) :=
  M.marking_compatible_pieces L (x := 0) h k (I.tame_const |0|).div_U.tame fun _ => (L.fresh_spec _ _).2.2

@[irreducible] def h0 (t u : I.K) : I.K :=
  (((L.suits M t.is_out u.is_out).piles.marks.av 0).above (M.down + (M.up + |u| + 1) - u)).dim

theorem isMax_of_suits {M : Marking X ι A} {P t D E u} (h : M.Suits W P t D E) (k : ∀ i, L.Good (P i).q) (lt : M.up + u < D) (σ ξ) :
    (M.turn σ).IsMax W t ξ u ((h.piles.marks.av 0).above (M.down + D - u)).dim := by
  rw [← Marks.IsSupportedAtGoodPrimes.dim_above (C := h.piles.marks) ((L.markedAt h k).mono fun _ h => h.map (WeightedNestedPair.flag _)) σ ξ.out]
  exact (h.realises lt).isMax le_rfl σ ξ

theorem isMax_turn (t u σ ξ) : (M.turn σ).IsMax W t ξ u (L.h0 M t u) := by
  rw [h0]
  exact L.isMax_of_suits _ (fun _ => (L.fresh_spec _ _).1) (by linarith [le_abs_self u]) σ ξ

theorem isMax (t ξ u) : M.IsMax W t ξ u (L.h0 M t u) := by simpa using L.isMax_turn M t u 1 ξ

theorem is_h0 {M : Marking X ι A} {P t D E u v} (h : M.Suits W P t D E) (k : ∀ i, L.Good (P i).q) (lt : M.up + u < D)
    (hv : I.IsTameRepresentative v (M.down + D - u)) : I.IsTameRepresentative (fun i => (P i).excess W (v i) / I.U i) (L.h0 M t u) :=
  (L.isMax_of_suits h k lt 1 0).unique (L.isMax_turn ..) ▸ h.is_excess hv (by linarith [M.up_nonneg, M.down_nonneg])

theorem exists_piece (t ξ u : I.K) : ∃ Y ≤ (W.gen I).box M.width t,
    Y.FreeCarrierHeightLE ξ ((W.pretheory I).gain M ξ Y + u * (W.generic I).rank.dim Y - L.h0 M t u) ∧
    (Y.state (A.toQuot (L.suits M t.is_out u.is_out).modulus)).RepresentsState fun i =>
      (L.plan M t.out u.out i).piece W (I.U i) ((M.down + (M.up + |u| + 1) - u).out i) (ξ.out i) := by
  have s := L.suits M t.is_out u.is_out
  have h := s.realises (R := u) (by linarith [le_abs_self u])
  obtain ⟨N, k, is⟩ := (s.piles.marks.turn 1).exists_piece_is ξ.out s.piles.marks.weight.is_total (Weights.total_turn ..).le
    (Index.K.is_out _) (sub_pos.2 h.lt)
  obtain ⟨Y, sub, rfl⟩ := h.exists_state le_rfl k
  rw [h.isPiece_iff le_rfl sub, (h.isMax le_rfl 1 ξ).unique (L.isMax_turn ..), Marking.turn_one] at k
  exact ⟨Y, sub, k, is⟩

@[irreducible] def piece (t ξ u : I.K) : (W.gen I).Noise A := (L.exists_piece M t ξ u).choose

unseal piece in
theorem piece_le (t ξ u) : L.piece M t ξ u ≤ (W.gen I).box M.width t := (L.exists_piece M t ξ u).choose_spec.1

unseal piece in
theorem ht_piece (t ξ u) : (L.piece M t ξ u).FreeCarrierHeightLE ξ
    ((W.pretheory I).gain M ξ (L.piece M t ξ u) + u * (W.generic I).rank.dim (L.piece M t ξ u) - L.h0 M t u) :=
  (L.exists_piece M t ξ u).choose_spec.2.1

theorem isPiece {C : Marks W B} {M : Marking X ι A} {t π top R u} (h : C.Realises M t π top R) (le : u ≤ R) (σ ξ) :
    (C.turn σ).IsPiece ξ.out (top - u) ((L.piece (M.turn σ) t ξ u).state π) := by
  rw [h.isPiece_iff le (L.piece_le (M.turn σ) ..), (h.isMax le σ ξ).unique (L.isMax ..)]
  exact L.ht_piece (M.turn σ) t ξ u

theorem rk_translate {A' : Carrier I} (f : A.Hom A') (σ t ξ ξ') {u u'} (lt : u < u') :
    (W.generic I).rank.dim ((L.piece M t ξ u).pull f ⊥) ≤ (W.generic I).rank.dim ((L.piece (M.turn σ) t ξ' u').pull f ⊥) := by
  have s := L.suits M t.is_out u'.is_out
  have h := s.realises (R := u') (by linarith [le_abs_self u'])
  have e {Y} (le : Y ≤ (W.gen I).box M.width t) : (W.generic I).rank.dim (Y.pull f ⊥) =
      (Y.state (A.toQuot s.modulus) ⊓ (((W.gen I).box M.width t).pull f ⊥).state (A.toQuot s.modulus)).dim := by
    rw [← (h.faithful.mono (sup_le le Model.Noise.pull_le)).state_inf, (h.faithful.mono (inf_le_left.trans le)).dim_state]
    congr 1
    ext x
    simp +contextual [@le x]
  rw [e (L.piece_le ..), e (L.piece_le (M.turn σ) ..)]
  have k := L.isPiece h lt.le 1 ξ
  rw [Marking.turn_one] at k
  have l := (L.isPiece h le_rfl σ ξ').isLayer
  exact Marks.IsSupportedAtGoodPrimes.dim_inf_le (C := s.piles.marks) ((L.markedAt s fun _ => (L.fresh_spec _ _).1).mono fun _ h => h.map (WeightedNestedPair.flag _))
    (Marks.average_congr₂ (C := s.piles.marks.turn 1) (D := s.piles.marks) (by simp) ▸ k.isLayer) l (by linarith)
    (Model.Noise.neutral_pull (Model.Noise.neutral_box _ _) f (fun _ _ => by simpa using State.neutral_bot) _ _)
    (Model.Noise.isSelfPairedNoise_state _ _)

section
variable {J : I → Type} {M : I.Seq J → Marking X ι A} {t ξ u : I.Seq J → I.K} {m : ι → X.G → Mark A} {w : A.Widths}
  (e : ∀ j, (M j).mark = m ∧ (M j).width = w) (h : ∀ b, Internal fun j => (M j).primes b)
include e h

theorem internal_h0 (ht : Internal t) (hu : Internal u) : Internal fun j => L.h0 (M j) (t j) (u j) := by
  obtain ⟨τ, hτ⟩ := ht.isPlot
  obtain ⟨υ, hυ⟩ := hu.isPlot
  obtain ⟨v, hv⟩ := Internal.isPlot (f := fun j => (M j).down + ((M j).up + |u j| + 1) - u j) <| by
    simp only [Marking.up, Marking.down, e]
    fun_prop
  exact ((Marking.indexed_plan_of_indexed (L.fresh 0) e h (indexed_id.map τ) (indexed_id.map υ)).map₂ (indexed_id.map v)
    fun i P v => P.excess W v / I.U i).internal_of_is fun j =>
      L.is_h0 (L.suits _ (hτ j) (hυ j)) (fun _ => (L.fresh_spec _ _).1) (by linarith [le_abs_self (u j)]) (hv j)

unseal piece in
theorem internal_piece (ht : Exact t) (hξ : Exact ξ) (hu : Exact u) : Internal fun j => L.piece (M j) (t j) (ξ j) (u j) := by
  have hv : Exact fun j => (M j).down + ((M j).up + |u j| + 1) - u j := by
    simp only [Marking.up, Marking.down, e]
    fun_prop
  obtain ⟨g, hg⟩ := ((Marking.indexed_plan_of_indexed (L.fresh 0) e h ht.indexed hu.indexed).pair (hv.indexed.pair hξ.indexed)).plot
    internal_id.isPlot
  refine internal_of_is (β := fun i j => A.J i → ZMod (g i j).1.modulus) (fun i _ => A.modAt i _)
    (fun i j => (g i j).1.piece W (I.U i) (g i j).2.1 (g i j).2.2) (w := w) ht.internal (fun j => (e j).2 ▸ L.piece_le ..) fun j => ?_
  have s := (L.suits (M j) (t j).is_out (u j).is_out).congr ((hg j).mono fun _ => congrArg Prod.fst)
  exact ⟨(A.quot s.modulus).tame, (e j).2 ▸ s.faithful,
    Model.Noise.is_state_congr (φ := W.generic I) (β := fun i (x : Plan ι X.G (A i) (A.J i) × ℝ × ℝ) => A.J i → ZMod x.1.modulus)
      (fun i _ => A.modAt i _) (fun i x => x.1.piece W (I.U i) x.2.1 x.2.2) (hg j) _
      (L.exists_piece (M j) (t j) (ξ j) (u j)).choose_spec.2.2⟩

end

variable (I) in
abbrev reductions (lack : ∀ {ι : Type} [Fintype ι] {A : Carrier I},
    Marking X ι A → I.P → Option X.G → I.K → I.K → I.K → Point A → I.K) : Reductions I X :=
  (W.reductions I).extend L.piece L.h0 lack

theorem hasPieces (lack) : (L.reductions I lack).HasPieces ι where
  gain_split := W.gain_split
  le_h0 M _ _ _ _ _ := (L.isMax M ..).le
  piece_le := L.piece_le
  ht_piece := L.ht_piece
  internal_piece e h a b c := (L.internal_piece e h a b c).isPlot
  internal_h0 e h a b := (L.internal_h0 e h a b).isPlot
  h0_turn M σ t u := (L.isMax _ t 0 u).unique (L.isMax_turn M t u σ 0)
  rk_translate M := L.rk_translate M

def divisibilityMarkingTable (s : Finset ℕ) (k : ℕ) (w v : ℝ) : Plan Unit X.G ℤ Unit where
  table := ⟨fun _ => s, fun _ _ p => ⟨0, .id ℤ, p ^ k⟩, 0, 1⟩
  red N := .mk' (fun a _ => a) fun _ _ => by ext; simp
  base := 1
  width _ := w
  margin := k * Real.log (s.sup id : ℕ)
  q := L.fresh 0 fun _ : Unit => s
  Δ := |v| + 1

def H0 (s : Finset ℕ) (k : ℕ) (w v : ℝ) : ℝ := (L.divisibilityMarkingTable s k w v).excess W (1 + (|v| + 1) - v)

theorem exists_pow (p : I.P) {n : I → ℕ} {a} (h : I.IsTameRepresentative (fun i => n i / I.U i) a) :
    ∃ N : I.Z, N ≠ 0 ∧ N.size = a * p.log ∧ ∀ᶠ i in I.𝒰, N.out i = p.out i ^ n i := by
  have is : I.IsTameRepresentative (fun i => Real.log (p.out i ^ n i : ℤ) / I.U i) (a * p.log) := by simpa [div_mul_eq_mul_div] using h.mul p.is_log
  have o := Index.Z.out_mk is.tame
  exact ⟨_, Index.P.IsPow.ne_zero (p := p) (o.mono fun _ e => ⟨_, e⟩), (Index.Z.is_size _).unique is (o.mono fun _ e => by rw [e]), o⟩

theorem exists_smul {p : I.P} {θ} {a b : I → ℕ} {n n' : I.Z} (ha : I.IsTameRepresentative (fun i => a i / I.U i) θ) (hb : I.IsTameRepresentative (fun i => b i / I.U i) θ)
    (o : ∀ᶠ i in I.𝒰, n.out i = p.out i ^ a i) (o' : ∀ᶠ i in I.𝒰, n'.out i = p.out i ^ b i) (x : (W.gen I).E (int I)) :
    (∃ y, x = n • y) → ∃ y, x = n' • y := by
  rintro ⟨y, rfl⟩
  obtain ⟨d, ne, size, od⟩ := exists_pow p (n := fun i => b i - a i) <| Index.is_zero_iff.2 <| (hb.tiny_sub ha).mono <|
    .of_forall fun i => by obtain h | h := le_total (a i) (b i) <;> simp [h, sub_div]
  obtain ⟨c, hc⟩ : n' ∣ n * d := Index.Z.dvd_iff_out.2 <| by
    filter_upwards [o, o', od, n.out_mul d] with i o o' od e
    rw [e, o, o', od, ← pow_add]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨t, m⟩ := BoxModel.exists_mem_box y
  rw [Model.box_zero] at m
  obtain ⟨y, -, z, hz, rfl⟩ := Model.divide ne m
  rw [size, zero_mul] at hz
  exact ⟨c • y, by rw [Model.β_zero _ hz, add_zero, smul_smul, hc, mul_smul]⟩

variable (s : PrimeSet I) (good : ∀ p ∈ s, p.Has X.Good) {k : I → ℕ} {x v : I → ℝ} {θ w u : I.K}
  (hk : I.IsTameRepresentative (fun i => k i / I.U i) θ) (hw : I.IsTameRepresentative (fun i => x i / I.U i) w) (hv : I.IsTameRepresentative v u)
include hk hw hv

theorem suits_divisibilityMarkingTable : ∃ E, (Marking.dvd s good θ).Suits W (fun i => L.divisibilityMarkingTable (s.set i) (k i) (x i) (v i)) w (|u| + 1) E := by
  have top := (s.tame (fun i => (s.set i).sup id) fun i => by simpa using Finset.sup_mem_of_nonempty (f := id) (s.nonempty i)).is
  have θ0 : 0 ≤ θ := I.is_zero.le hk (.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (I.U_pos i).le)
  refine ⟨_, L.split, ?_, .of_forall fun _ => rfl, I.short_const 1, ⟨_, hw, .of_forall fun i _ => ?_⟩,
    (hk.mul top).congr (.of_forall fun i => ?_), .of_forall fun _ => (L.fresh_spec _ _).2.2,
    abs_of_nonneg (a := |u| + 1) (by positivity) ▸ (hv.abs.add I.is_one).abs, fun b γ p m => ⟨by simp [Marking.dvd], ?_⟩⟩
  · filter_upwards [Index.K.out_zero I, Index.K.out_one I] with i a b
    exact ⟨rfl, funext₂ fun _ _ => a.symm, funext₂ fun _ _ => b.symm⟩
  · exact show x i = (0 + _) * _ by rw [zero_add, div_mul_cancel₀ _ (I.U_pos i).ne']
  · rw [div_mul_eq_mul_div]
    exact congrArg (· / _) (abs_of_nonneg (by positivity)).symm
  obtain ⟨n, ne, size, o⟩ := exists_pow p hk
  have f := Index.K.is_floor_div θ0
  refine ⟨n, ne, size.trans_le (mul_le_mul_of_nonneg_left (p.is_log.le top (Eventually.mono m fun i m =>
    Real.log_le_log (mod_cast (s.prime i _ m).pos) (Nat.cast_le.2 (Finset.le_sup (f := id) m)))) θ0), fun x =>
    ⟨exists_smul hk f o (p.out_pow θ) x, exists_smul f hk (p.out_pow θ) o x⟩, ?_⟩
  filter_upwards [o, good p m] with i o g
  exact ⟨congrArg _ o.symm, .inr ⟨rfl, rfl, o ▸ .pow (mod_cast (X.prime g).odd_of_ne_two (L.good g).2)⟩⟩

theorem is_H0 : I.IsTameRepresentative (fun i => L.H0 (s.set i) (k i) (x i) (v i) / I.U i) (L.h0 (.dvd s good θ) w u) := by
  obtain ⟨E, h⟩ := L.suits_divisibilityMarkingTable s good hk hw hv
  unfold H0
  exact (L.is_h0 h (u := u) (v := fun i => 1 + (|v i| + 1) - v i) (fun _ => (L.fresh_spec _ _).1)
    (by rw [Marking.dvd_up]; linarith [le_abs_self u]) (by simpa using (I.is_one.add (hv.abs.add I.is_one)).sub hv) :)

end Primes.Laws
end FiniteCoverTheory.DivisibilityMarkings
