import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.FlagsOfReadings
import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.Entropy

noncomputable section
open FiniteCoverTheory.Shtuka₂
open scoped Pointwise

namespace FiniteCoverTheory.DivisibilityMarkings
variable {A J : Type} [AddCommGroup A]

def cellDiffs (q : Setoid A) : Set A := {d | ∃ x y, q x y ∧ d = x - y}

theorem zero_mem_cellDiffs (q : Setoid A) : 0 ∈ cellDiffs q := ⟨0, 0, q.refl 0, by simp⟩

theorem cellDiffs_leftRel (H : AddSubgroup A) : cellDiffs (QuotientAddGroup.leftRel H) = H := by
  ext d
  simp only [cellDiffs, QuotientAddGroup.leftRel_apply, neg_add_eq_sub]
  exact ⟨fun ⟨x, y, h, e⟩ => e ▸ H.sub_mem_comm_iff.1 h, fun h => ⟨d, 0, by simpa using h, by simp⟩⟩

section
variable {N : ℕ} (e : A ≃+ (J → ZMod N)) {d : J → ℕ}

def boxCells (d : J → ℕ) : Setoid A := Setoid.ker fun x j => (e x j).val / d j

variable [NeZero N] (h : ∀ j, d j ∣ N)
include h

theorem card_boxCells [Fintype J] (x : A) : Nat.card {y // boxCells e d x y} = ∏ j, d j := by
  have k : {y // boxCells e d x y} ≃ ∀ j, {z : ZMod N // z.val / d j = (e x j).val / d j} :=
    (e.toEquiv.subtypeEquiv fun _ => eq_comm.trans funext_iff).trans .subtypePiEquivPi
  rw [Nat.card_congr k, Nat.card_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  have pos := Nat.pos_of_dvd_of_pos (h j) (NeZero.pos N)
  have v (r : Fin (d j)) : ((r + d j * ((e x j).val / d j) : ℕ) : ZMod N).val = r + d j * ((e x j).val / d j) :=
    ZMod.val_cast_of_lt (by nlinarith [r.2, Nat.div_lt_div_of_lt_of_dvd (h j) (e x j).val_lt, Nat.mul_div_cancel' (h j)])
  refine Nat.card_eq_of_equiv_fin ⟨fun z => ⟨z.1.val % d j, Nat.mod_lt _ pos⟩,
    fun r => ⟨(r + d j * ((e x j).val / d j) : ℕ), ?_⟩, fun z => Subtype.ext ?_, fun r => Fin.ext ?_⟩
  · rw [v, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt r.2, zero_add]
  · simp only [← z.2, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · simp only [v, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]

theorem boxCells_isReading [Fintype J] : IsEquipartitionReading (boxCells e d) := fun x y =>
  (card_boxCells e h x).trans (card_boxCells e h y).symm

theorem mem_cellDiffs_boxCells {x : A} :
    x ∈ cellDiffs (boxCells e d) ↔ ∃ n : J → ℤ, (∀ j, |n j| < d j) ∧ e x = fun j => (n j : ZMod N) := by
  constructor
  · rintro ⟨x, y, k, rfl⟩
    refine ⟨fun j => (e x j).val - (e y j).val, fun j => ?_, by ext; simp⟩
    have pos := Nat.pos_of_dvd_of_pos (h j) (NeZero.pos N)
    have := Nat.mod_add_div (e x j).val (d j)
    rw [show (e x j).val / d j = _ from congrFun k j] at this
    have := Nat.mod_add_div (e y j).val (d j)
    have := Nat.mod_lt (e x j).val pos
    have := Nat.mod_lt (e y j).val pos
    simp only [abs_lt] at *
    omega
  · rintro ⟨n, lt, k⟩
    have z (j) {m : ℕ} (l : m < d j) : (m : ZMod N).val / d j = 0 :=
      Nat.div_eq_of_lt ((ZMod.val_natCast ..).trans_lt ((Nat.mod_le ..).trans_lt l))
    refine ⟨e.symm fun j => (n j).toNat, e.symm fun j => (-n j).toNat, funext fun j => ?_, e.injective (funext fun j => ?_)⟩
    · have := abs_lt.1 (lt j)
      simp only [AddEquiv.apply_symm_apply]
      rw [z j (by omega), z j (by omega)]
    · simp only [k, map_sub, AddEquiv.apply_symm_apply, Pi.sub_apply]
      simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod N) (Int.toNat_sub_toNat_neg (n j)).symm

theorem ncard_boxCells_image_le_five_pow [Fintype J] (y : A) :
    (Quotient.mk (boxCells e d) '' ({y} + cellDiffs (boxCells e d) + cellDiffs (boxCells e d))).ncard ≤ 5 ^ Fintype.card J := by
  let g (c : J → Fin 5) := Quotient.mk (boxCells e d) (e.symm fun j => ((e y j).val + d j * ((c j : ℕ) - 2) : ℤ))
  refine (Set.ncard_le_ncard (t := g '' .univ) ?_).trans ((Set.ncard_image_le (Set.toFinite _)).trans (by simp [Nat.card_fun]))
  rintro _ ⟨_, ⟨_, ⟨y, rfl, a, ha, rfl⟩, b, hb, rfl⟩, rfl⟩
  obtain ⟨m, hm, em⟩ := (mem_cellDiffs_boxCells e h).1 ha
  obtain ⟨n, hn, en⟩ := (mem_cellDiffs_boxCells e h).1 hb
  have key (j) : ∃ c : Fin 5, (((e y j).val + d j * ((c : ℕ) - 2) : ℤ) : ZMod N).val / d j = (e (y + a + b) j).val / d j := by
    have pos : (0 : ℤ) < d j := mod_cast Nat.pos_of_dvd_of_pos (h j) (NeZero.pos N)
    obtain ⟨G, hG⟩ := h j
    have v (w : ℤ) : (((w : ZMod N).val / d j : ℕ) : ℤ) = w / d j % G := by
      rw [Int.natCast_div, ZMod.val_intCast, hG, Nat.cast_mul, Int.emod_def, Int.emod_def, mul_assoc, sub_eq_add_neg, ← mul_neg,
        Int.add_mul_ediv_left _ _ pos.ne', Int.ediv_ediv_of_nonneg pos.le, sub_eq_add_neg]
    rw [show e (y + a + b) j = ((e y j).val + m j + n j : ℤ) by simp [em, en]]
    generalize ((e y j).val : ℤ) = w
    have m := abs_lt.1 (hm j)
    have n := abs_lt.1 (hn j)
    have lo := Int.ediv_le_ediv pos (show w + d j * -2 ≤ w + _ + _ from (by linarith : _ ≤ w + -(d j : ℤ) + -d j).trans
      (add_le_add (add_le_add le_rfl m.1.le) n.1.le))
    have hi := Int.ediv_le_ediv pos ((add_le_add (add_le_add (le_refl w) m.2.le) n.2.le).trans (show _ ≤ w + d j * 2 by linarith))
    simp only [← Nat.cast_inj (R := ℤ), v, Int.add_mul_ediv_left _ _ pos.ne'] at lo hi ⊢
    generalize (w + _ + _) / (d j : ℤ) = t at lo hi ⊢
    exact ⟨⟨(t - w / d j + 2).toNat, by omega⟩, congrArg (· % (G : ℤ)) (by simp only; omega)⟩
  choose c hc using key
  exact ⟨c, trivial, Quotient.sound (funext fun j => by simpa only [AddEquiv.apply_symm_apply] using hc j)⟩

end

def mults (α : A) (r : ℝ) : Set A := {x | ∃ n : ℤ, |n| ≤ r ∧ x = n • α}

variable {α : A} {r r' : ℝ}

theorem zero_mem_mults (h : 0 ≤ r) : 0 ∈ mults α r := ⟨0, by simpa, by simp⟩
theorem mults_mono (h : r ≤ r') : mults α r ⊆ mults α r' := fun _ ⟨n, a, b⟩ => ⟨n, a.trans h, b⟩

theorem image_mults {B : Type} [AddCommGroup B] (f : A →+ B) : f '' mults α r = mults (f α) r :=
  Set.ext fun _ => ⟨fun ⟨_, ⟨n, a, b⟩, e⟩ => ⟨n, a, by simp [← e, b]⟩, fun ⟨n, a, e⟩ => ⟨_, ⟨n, a, rfl⟩, by simp [e]⟩⟩

theorem sum_mults [Fintype J] (α : J → A) (r : J → ℝ) :
    ∑ j, mults (α j) (r j) = {x | ∃ n : J → ℤ, (∀ j, |n j| ≤ r j) ∧ x = ∑ j, n j • α j} := by
  refine Set.ext fun x => (Set.mem_fintype_sum ..).trans ⟨fun ⟨g, h, e⟩ => ?_, fun ⟨n, h, e⟩ => ⟨_, fun j => ⟨_, h j, rfl⟩, e.symm⟩⟩
  choose n a b using h
  exact ⟨n, a, by simp [← e, b]⟩

theorem ncard_mults (h : 0 ≤ r) : ((mults α r).ncard : ℝ) ≤ 2 * r + 1 := by
  have : (mults α r).ncard ≤ 2 * ⌊r⌋₊ + 1 := by
    refine (Set.ncard_le_ncard (t := (fun n : ℤ => n • α) '' ↑(Finset.Icc (-⌊r⌋₊ : ℤ) ⌊r⌋₊)) ?_).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans ?_)
    · rintro _ ⟨n, le, rfl⟩
      exact ⟨n, Finset.mem_Icc.2 (abs_le.1 (by rwa [Int.natCast_floor_eq_floor h, Int.le_floor])), rfl⟩
    · rw [Set.ncard_coe_finset, Int.card_Icc]
      omega
  exact (Nat.cast_le.2 this).trans (by push_cast; linarith [Nat.floor_le h])

theorem mults_subset {N : ℤ} (h : N ≠ 0) : mults α r ⊆ mults (N • α) (r / |N|) + mults α (|N| - 1) := by
  rintro _ ⟨n, le, rfl⟩
  refine ⟨_, ⟨n.tdiv N, ?_, rfl⟩, _, ⟨n.tmod N, ?_, rfl⟩, by simp only [smul_smul, ← add_smul, Int.tdiv_mul_add_tmod]⟩
  · rw [le_div_iff₀ (mod_cast abs_pos.2 h), ← Int.cast_mul]
    refine le_trans (Int.cast_le.2 ?_) le
    simp only [Int.abs_eq_natAbs, Int.natAbs_tdiv]
    exact_mod_cast Nat.div_mul_le_self ..
  · have : |n.tmod N| < |N| := by
      simp only [Int.abs_eq_natAbs, Int.natAbs_tmod]
      exact_mod_cast Nat.mod_lt _ (Int.natAbs_pos.2 h)
    exact_mod_cast Int.le_sub_one_of_lt this

def FewRoots (A : Type) [AddCommGroup A] (r : ℕ) : Prop := ∀ c : ℕ, 0 < c → {x : A | c • x = 0}.ncard ≤ c ^ r

theorem fewRoots_of_equiv [Fintype J] {N : ℕ} [NeZero N] (e : A ≃+ (J → ZMod N)) : FewRoots A (Fintype.card J) := fun c pos => by
  have k : {x : A | c • x = 0} ≃ (J → {z : ZMod N // c • z = 0}) :=
    (e.toEquiv.subtypeEquiv (q := fun y => ∀ j, c • y j = 0) fun x => by
      rw [Set.mem_ofPred, ← e.map_eq_zero_iff, map_nsmul, funext_iff]; rfl).trans (.subtypePiEquivPi (p := fun _ z => c • z = 0))
  rw [← Nat.card_coe_set_eq, Nat.card_congr k, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.pow_le_pow_left (IsAddCyclic.card_nsmul_eq_zero_le pos) _

def IsFree (L : ℕ) (T : Finset A) : Prop := (∑ a ∈ T, Set.range fun n : Fin L => n.1 • a).ncard = L ^ T.card

variable {L k : ℕ} {T : Finset A}

theorem isFree_empty : IsFree L (∅ : Finset A) := Set.ncard_singleton 0

private theorem sub_mem_sum {x y : A} (hx : x ∈ ∑ a ∈ T, Set.range fun n : Fin L => n.1 • a)
    (hy : y ∈ ∑ a ∈ T, Set.range fun n : Fin L => n.1 • a) : x - y ∈ ∑ a ∈ T, mults a L := by
  rw [Set.mem_finsetSum] at *
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  refine ⟨fun a => f a - g a, fun m => ?_, Finset.sum_sub_distrib ..⟩
  obtain ⟨u, eu⟩ := hf m
  obtain ⟨v, ev⟩ := hg m
  exact ⟨u - v, mod_cast (abs_le.2 (by omega) : |(u : ℤ) - v| ≤ L), by simp [← eu, ← ev, sub_smul]⟩

variable [Finite A]

theorem IsFree.pow_le (h : IsFree L T) : L ^ T.card ≤ Nat.card A := h ▸ Set.ncard_le_card _

theorem IsFree.cover (h : IsFree L T) (pos : 0 < L) :
    ∃ F : Set A, F.ncard * L ^ T.card ≤ Nat.card A ∧ ∀ x, x ∈ F + ∑ a ∈ T, mults a L := by
  have p : (0 : ℝ) < (L ^ T.card : ℕ) := by positivity
  obtain ⟨F, -, le, sub, -⟩ := Set.ruzsa_covering_add (A := .univ) (K := Nat.card A / (L ^ T.card : ℕ)) (Set.toFinite _)
    (Set.toFinite _) (Set.nonempty_of_ncard_ne_zero (h.trans_ne (by positivity))) (by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, h, div_mul_cancel₀ _ p.ne']
      exact_mod_cast Set.ncard_le_card _)
  refine ⟨F, mod_cast (le_div_iff₀ p).1 le, fun x => Set.add_subset_add_left ?_ (sub trivial)⟩
  exact Set.sub_subset_iff.2 fun _ a _ b => sub_mem_sum a b

theorem IsFree.extend [DecidableEq A] (h : IsFree L T) (two : 2 ≤ L) (few : FewRoots A k) (Ξ : Set A) :
    ∃ T' ⊇ T, IsFree L T' ∧ (∀ a ∈ T', a ∈ T ∨ a ∈ Ξ) ∧ Ξ.ncard ≤ L ^ (k + 1) * (3 * L) ^ T'.card := by
  obtain ⟨T', le, ⟨free, mem⟩, max⟩ := Finite.exists_le_maximal
    (p := fun T' : Finset A => IsFree L T' ∧ ∀ a ∈ T', a ∈ T ∨ a ∈ Ξ) ⟨h, fun _ => .inl⟩
  refine ⟨T', le, free, mem, ?_⟩
  have hD (T : Finset A) : (∑ a ∈ T, mults a L).ncard ≤ (3 * L) ^ T.card := by
    induction T using Finset.induction with
    | empty => exact (Set.ncard_singleton 0).le
    | insert a T m ih =>
      have : (mults a L).ncard ≤ 2 * L + 1 := mod_cast ncard_mults (α := a) L.cast_nonneg
      rw [Finset.sum_insert m, Finset.card_insert_of_notMem m, pow_succ']
      exact Set.natCard_add_le.trans (Nat.mul_le_mul (this.trans (by omega)) ih)
  set D := ∑ a ∈ T', mults a L
  have sub : Ξ ⊆ ⋃ c ∈ Finset.Ioo 0 L, (c • ·) ⁻¹' D := fun a ha => by
    by_contra no
    simp only [Set.mem_iUnion, Finset.mem_Ioo, Set.mem_preimage, not_exists] at no
    have out : a ∉ T' := fun m => no 1 (by omega) <| (Set.mem_finsetSum ..).2
      ⟨fun b => if b = a then a else 0, fun {b} _ => by
        beta_reduce
        split_ifs with e
        exacts [⟨1, by simp; omega, by simp [e]⟩, zero_mem_mults L.cast_nonneg], by simp [m]⟩
    refine out (max (y := insert a T') ⟨?_, by simpa [ha] using mem⟩ (Finset.subset_insert ..) (Finset.mem_insert_self ..))
    rw [IsFree, Finset.sum_insert out, Finset.card_insert_of_notMem out, pow_succ', ← free, ← Set.image_univ, ← Set.image2_add,
      Set.image2_image_left, ← Set.image_prod, Set.InjOn.ncard_image, Set.ncard_prod, Set.ncard_univ, Nat.card_fin]
    have key (u v : Fin L) {x y} (d : x - y ∈ D) (e : u.1 • a + x = v.1 • a + y) : v ≤ u := not_lt.1 fun lt =>
      no (v - u) (by omega) (by convert d using 1; rw [sub_nsmul _ (Fin.le_def.1 lt.le), ← sub_eq_add_neg]; grind)
    rintro ⟨u, x⟩ ⟨-, hx⟩ ⟨v, y⟩ ⟨-, hy⟩ e
    obtain rfl := (key u v (sub_mem_sum hx hy) e).antisymm (key v u (sub_mem_sum hy hx) e.symm)
    simpa using e
  refine (Set.ncard_le_ncard sub).trans ((Finset.set_ncard_biUnion_le ..).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (L ^ k * (3 * L) ^ T'.card) fun c m => ?_).trans ?_
  · rw [Finset.mem_Ioo] at m
    refine (Set.ncard_le_ncard (t := {x | c • x = 0} + Function.invFun (c • ·) '' D) fun x hx => ?_).trans
      (Set.natCard_add_le.trans (Nat.mul_le_mul ((few c m.1).trans (Nat.pow_le_pow_left m.2.le k))
        ((Set.ncard_image_le (Set.toFinite _)).trans (hD T'))))
    exact ⟨x - _, by rw [Set.mem_ofPred, smul_sub, sub_eq_zero]; exact (Function.invFun_eq (f := (c • ·)) ⟨x, rfl⟩).symm, _,
      ⟨_, hx, rfl⟩, sub_add_cancel ..⟩
  · rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_right _ (by simp)

end FiniteCoverTheory.DivisibilityMarkings
