import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Subgroups
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Cusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
open Function SurfaceGroup

namespace Hurwitz
variable {s g n N : ℕ}

namespace IsMarking
variable {V : Subgroup (SurfaceGroup 0 s)} {e : Cusp V ≃ Fin N} {E : V ≃* SurfaceGroup g N} (hE : IsMarking e E)
  (h : n ≤ N) {i : Fin s} {t : SurfaceGroup 0 s}
include hE

theorem fill_eq_one (hi : n ≤ e (cusp V i t)) : fill h (E (loop V (c i) t)) = 1 := by
  obtain ⟨γ, hγ⟩ := isConj_iff.1 (hE i t)
  simp [← hγ, hi.not_gt]

theorem fill_eq_conj (hi : e (cusp V i t) < n) : ∃ γ, fill h (E (loop V (c i) t)) = γ * c ⟨_, hi⟩ * γ⁻¹ := by
  obtain ⟨γ, hγ⟩ := isConj_iff.1 (hE i t)
  exact ⟨fill h γ, by simp [← hγ, hi]⟩

theorem mem_of_fill {S : Subgroup (SurfaceGroup 0 s)} {u : V} (hu : fill h (E u) = 1)
    (hS : ∀ i t, n ≤ e (cusp V i t) → (loop V (c i) t).1 ∈ S) : u.1 ∈ S := by
  suffices (fill h).ker ≤ S.comap (V.subtype.comp E.symm.toMonoidHom) by simpa using this hu
  refine (ker_fill h).trans_le ((Subgroup.closure_le _).2 fun y hy => ?_)
  obtain ⟨_, ⟨j, hj, rfl⟩, hy⟩ := Group.mem_conjugatesOfSet_iff.1 hy
  obtain ⟨i, t, rfl, rfl⟩ := hE.exists_loop hy
  simpa using hS i t hj

end IsMarking

abbrev punctured (U : Subgroup (SurfaceGroup 0 s)) : Subgroup (SurfaceGroup 0 (s + 1)) := U.comap fillLast

variable {U : Subgroup (SurfaceGroup 0 s)} {J : Fin s → SurfaceGroup 0 s → Prop}

theorem index_punctured : (punctured U).index = U.index := U.index_comap_of_surjective (fill_surjective _)

instance instFiniteIndexSurfaceGroupOfNatNatHAddPunctured [U.FiniteIndex] : (punctured U).FiniteIndex := ⟨index_punctured.trans_ne Subgroup.FiniteIndex.index_ne_zero⟩

theorem coe_loop_last (t : SurfaceGroup 0 (s + 1)) :
    (loop (punctured U) (c (.last s)) t).1 = t * c (.last s) * t⁻¹ := by
  rw [loop_of_mem (by simp)]

variable (U J g n N) in
structure SortedMarking where
  e : Cusp (punctured U) ≃ Fin N
  E : punctured U ≃* SurfaceGroup g N
  isMarking : IsMarking e E
  lt : n + 1 ≤ N
  last : E (loop _ (c (.last s)) 1) = c ⟨n, lt⟩
  le_last : ∀ t, n ≤ e (cusp _ (.last s) t)
  lt_last : ∀ t, n < e (cusp _ (.last s) t) ↔ t ∉ punctured U
  ne_castSucc : ∀ (i : Fin s) t, n ≠ e (cusp _ i.castSucc t)
  lt_castSucc : ∀ (i : Fin s) t, n < e (cusp _ i.castSucc t) ↔ J i (fillLast t)

theorem exists_sortedMarking [U.FiniteIndex] (hJ : ∀ i t, J i t → ∀ u ∈ U, ∀ k : ℤ, J i (u * t * c i ^ k)) :
    ∃ g n N, Nonempty (SortedMarking g n N U J) ∧ 2 * g + N + 2 * U.index = (s + 1) * U.index + 2 := by
  let κ₀ := cusp (punctured U) (.last s) 1
  have h₀ (t : SurfaceGroup 0 (s + 1)) : cusp _ (.last s) t = κ₀ ↔ t ∈ punctured U :=
    cusp_eq_iff.trans ⟨by rintro ⟨-, u, k, rfl⟩; simpa using Subgroup.mem_comap.1 u.2, fun h => ⟨rfl, ⟨t, h⟩, 0, by simp⟩⟩
  have ne (i : Fin s) (t t') : cusp (punctured U) (.last s) t ≠ cusp _ i.castSucc t' :=
    fun h => i.castSucc_ne_last (cusp_eq_iff.1 h).1.symm
  obtain ⟨N, e, he⟩ := exists_numbering (x := κ₀)
    (K := fun κ => κ ≠ κ₀ ∧ ∀ (i : Fin s) t, κ = cusp _ i.castSucc t → J i (fillLast t)) (by simp)
  obtain ⟨g, E, hE, hlast, hg⟩ := exists_isMarking (fun _ _ =>
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (.of _)).1 η_injective) e (.last s)
  have lt_last (t : SurfaceGroup 0 (s + 1)) : e κ₀ < e (cusp _ (.last s) t) ↔ t ∉ punctured U := by simp [he, h₀, ne]
  refine ⟨g, e κ₀, N, ⟨e, E, hE, (e κ₀).2, hlast, fun t => ?_, lt_last,
    fun i t h => ne i 1 t (e.injective (Fin.ext h)), fun i t => (he _).trans ⟨fun h => h.2 i t rfl, fun h => ?_⟩⟩,
    by rwa [index_punctured] at hg⟩
  · by_cases h : t ∈ punctured U
    exacts [by rw [(h₀ t).2 h], ((lt_last t).2 h).le]
  · refine ⟨(ne i 1 t).symm, fun i' t' e => ?_⟩
    obtain ⟨hi, u, k, rfl⟩ := cusp_eq_iff.1 e.symm
    obtain rfl := Fin.castSucc_injective _ hi
    simpa using hJ _ _ h _ u.2 k

namespace SortedMarking
variable (M : SortedMarking g n N U J)

def graph : Subgroup (SurfaceGroup 0 (s + 1) × SurfaceGroup g (n + 1)) :=
  ((punctured U).subtype.prod ((fill M.lt).comp M.E.toMonoidHom)).range

theorem mem_graph {x y} : (x, y) ∈ M.graph ↔ ∃ u : punctured U, u = x ∧ fill M.lt (M.E u) = y :=
  exists_congr fun _ => Prod.ext_iff

theorem dom_graph : dom M.graph = punctured U := by ext; simp [mem_dom, mem_graph]

theorem exists_map_loop_eq_castLE (j : Fin n) : ∃ (i : Fin s) (t : _), ¬ J i (fillLast t) ∧
    M.E (loop _ (c i.castSucc) t) = c (j.castSucc.castLE M.lt) := by
  obtain ⟨i, t, hi, h⟩ := M.isMarking.exists_loop (.refl (c (j.castSucc.castLE M.lt)))
  have : M.e (cusp _ i t) < n := hi ▸ j.2
  cases i using Fin.lastCases with
  | last => exact (this.not_ge (M.le_last t)).elim
  | cast i => exact ⟨i, t, mt (M.lt_castSucc i t).2 this.not_gt, h⟩

theorem isPointedCover [U.FiniteIndex] : IsPointedCover M.graph where
  finiteIndex := by rw [dom_graph]; infer_instance
  eq_one y h := by
    obtain ⟨u, hu, rfl⟩ := M.mem_graph.1 h
    simp [OneMemClass.coe_eq_one.1 hu]
  surjective y := by
    obtain ⟨u, hu⟩ := (fill_surjective M.lt).comp M.E.surjective y
    exact ⟨u, M.mem_graph.2 ⟨u, rfl, hu⟩⟩
  last := M.mem_graph.2 ⟨loop _ (c (.last s)) 1, by simp [coe_loop_last], by rw [M.last]; simp [Fin.last]⟩
  off t ht := M.mem_graph.2 ⟨_, coe_loop_last t, M.isMarking.fill_eq_one _ ((M.lt_last t).2 (M.dom_graph ▸ ht))⟩
  old x y h hx := by
    obtain ⟨u, rfl, rfl⟩ := M.mem_graph.1 h
    obtain hu | ⟨i, t, hu⟩ := hx
    · exact .inl (by simp [OneMemClass.coe_eq_one.1 hu])
    obtain ⟨k, rfl⟩ := mem_loops_iff.1 hu
    obtain hi | hi := (M.ne_castSucc i t).lt_or_gt
    · exact .inl (by simp [M.isMarking.fill_eq_one M.lt hi])
    · obtain ⟨γ, hγ⟩ := M.isMarking.fill_eq_conj M.lt (hi.trans n.lt_succ_self)
      exact .inr ⟨⟨_, hi⟩, γ, k, by simp [hγ]⟩
  cusp j := by
    obtain ⟨i, t, -, h⟩ := M.exists_map_loop_eq_castLE j
    exact ⟨loop (punctured U) (c i.castSucc) t, .inr ⟨i, t, _, rfl⟩,
      M.mem_graph.2 ⟨_, rfl, by rw [h, fill_c]; exact dite_eq_left j.castSucc.2⟩⟩
  ker x h := by
    obtain ⟨u, rfl, hu⟩ := M.mem_graph.1 h
    refine M.isMarking.mem_of_fill _ hu fun i t hi => Subgroup.subset_closure ?_
    cases i using Fin.lastCases with
    | last => exact .inr ⟨t, by rw [dom_graph]; exact (M.lt_last t).1 hi, coe_loop_last t⟩
    | cast i => exact .inl ⟨.inr ⟨i, t, _, rfl⟩, M.mem_graph.2 ⟨_, rfl, M.isMarking.fill_eq_one _ hi⟩⟩

theorem mem_base {x y} : (x, y) ∈ base M.graph ↔
    ∃ u : punctured U, fillLast u.1 = x ∧ fill (Nat.le_of_succ_le M.lt) (M.E u) = y := by
  rw [base, graph, MonoidHom.map_range]
  exact exists_congr fun _ => by simp

theorem dom_base : dom (base M.graph) = U := by
  ext x
  obtain ⟨x, rfl⟩ := fill_surjective (s.le_add_right 1) x
  simp only [mem_dom, mem_base]
  exact ⟨fun ⟨_, u, h, _⟩ => h ▸ u.2, fun h => ⟨_, ⟨x, h⟩, rfl, rfl⟩⟩

theorem fill_congr (h : n ≤ N) {u v : punctured U} (e : fillLast u.1 = fillLast v.1) :
    fill h (M.E u) = fill h (M.E v) := by
  have : fillLast.ker ≤ ((fill h).comp M.E.toMonoidHom).ker.map (punctured U).subtype := by
    refine (ker_fill _).trans_le ((Subgroup.closure_le _).2 fun y hy => ?_)
    obtain ⟨_, ⟨j, hj, rfl⟩, hy⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain rfl : j = .last s := Fin.last_le_iff.1 hj
    obtain ⟨t, rfl⟩ := isConj_iff.1 hy
    exact ⟨_, M.isMarking.fill_eq_one h (M.le_last t), coe_loop_last t⟩
  have : fill h (M.E (u / v)) = 1 :=
    (Subgroup.mem_map_iff_mem (punctured U).subtype_injective (x := u / v)).1 (this (by simp [e]))
  simpa [div_eq_one] using this

theorem image_loops (i : Fin s) (t : SurfaceGroup 0 (s + 1)) : image (base M.graph) (loops i (fillLast t)) =
    Set.range fun k : ℤ => fill (Nat.le_of_succ_le M.lt) (M.E (loop _ (c i.castSucc) t)) ^ k := by
  have : loops i (fillLast t) = fillLast '' loops i.castSucc t := by simp [loops, ← Set.range_comp']
  ext y
  simp only [this, image, mem_base, ← map_zpow]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, u, e, rfl⟩
    obtain ⟨k, hk⟩ := (mem_loops_iff (U := punctured U) (u := ⟨v, show fillLast v ∈ U from e ▸ u.2⟩)).1 hv
    exact ⟨k, M.fill_congr _ (by rw [hk]; exact e.symm)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨_, (mem_loops_iff (U := punctured U)).2 ⟨k, rfl⟩, rfl⟩, _, rfl, rfl⟩

theorem ker_base (x : SurfaceGroup 0 s) :
    (x, 1) ∈ base M.graph ↔ x ∈ Subgroup.closure {x | x ∈ U ∧ ∃ i t, J i t ∧ x ∈ loops i t} := by
  let K := (base M.graph).comap (MonoidHom.inl (SurfaceGroup 0 s) (SurfaceGroup g n))
  refine ⟨fun h => ?_, fun h => show x ∈ K from K.closure_le.2 ?_ h⟩
  · obtain ⟨u, rfl, hu⟩ := M.mem_base.1 h
    refine Subgroup.mem_comap.1 (M.isMarking.mem_of_fill _ hu fun i t hi => Subgroup.mem_comap.2 ?_)
    cases i using Fin.lastCases with
    | last => simp [coe_loop_last]
    | cast i =>
      refine Subgroup.subset_closure ⟨(loop (punctured U) _ t).2, i, _, (M.lt_castSucc i t).1 (hi.lt_of_ne (M.ne_castSucc i t)), ?_⟩
      simp [-zpow_natCast, loop, loops]
  · rintro x ⟨hx, i, t, hJ, ht⟩
    obtain ⟨t, rfl⟩ := fill_surjective (s.le_add_right 1) t
    obtain ⟨y, hy⟩ := mem_dom.1 (M.dom_base.ge hx)
    obtain ⟨k, rfl⟩ := (M.image_loops i t).subset ⟨x, ht, hy⟩
    simpa [K, M.isMarking.fill_eq_one _ ((M.lt_castSucc i t).2 hJ).le] using hy

end SortedMarking
end Hurwitz

open Hurwitz in
theorem exists_pointedCover {s : ℕ} (U : Subgroup (SurfaceGroup 0 s)) [U.FiniteIndex]
    (J : Fin s → SurfaceGroup 0 s → Prop) (hJ : ∀ i t, J i t → ∀ u ∈ U, ∀ k : ℤ, J i (u * t * c i ^ k)) :
    ∃ (g n : ℕ) (R : Subgroup (SurfaceGroup 0 (s + 1) × SurfaceGroup g (n + 1))), IsPointedCover R ∧
      dom (base R) = U ∧
      (∀ x, (x, 1) ∈ base R ↔ x ∈ Subgroup.closure {x | x ∈ U ∧ ∃ i t, J i t ∧ x ∈ loops i t}) ∧
      (∀ i t, ¬ J i t → ∃ j γ, image (base R) (loops i t) = loops j γ) ∧
      ∀ j, ∃ i t γ, ¬ J i t ∧ image (base R) (loops i t) = loops j γ := by
  obtain ⟨g, n, N, ⟨M⟩, -⟩ := exists_sortedMarking hJ
  refine ⟨g, n, M.graph, M.isPointedCover, M.dom_base, M.ker_base, fun i t h => ?_, fun j => ?_⟩
  · obtain ⟨t, rfl⟩ := fill_surjective (s.le_add_right 1) t
    have hi := (M.ne_castSucc i t).lt_or_gt.resolve_left (mt (M.lt_castSucc i t).1 h)
    obtain ⟨γ, hγ⟩ := M.isMarking.fill_eq_conj (Nat.le_of_succ_le M.lt) hi
    exact ⟨⟨_, hi⟩, γ, (M.image_loops i t).trans (by simp [hγ, loops])⟩
  · obtain ⟨i, t, hi, h⟩ := M.exists_map_loop_eq_castLE j
    exact ⟨i, _, 1, hi, (M.image_loops i t).trans (by simp [h, loops])⟩

open Hurwitz in
theorem exists_hyperelliptic (g : ℕ) : ∃ (s : ℕ) (R : Subgroup (SurfaceGroup 0 (s + 1) × SurfaceGroup g (0 + 1))),
    3 ≤ s ∧ IsPointedCover R ∧ (dom (base R)).index = 2 ∧ Monotone fun i : Fin s => c i ∈ dom (base R) := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (g + 1) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : SurfaceGroup 0 (r + 1) →* ℤˣ, ∀ i, χ (c i) = if i.1 < r then -1 else 1 := by
    refine ⟨lift ![] ![] (fun i => if i.1 < r then -1 else 1) ?_, fun _ => lift_c ..⟩
    rw [surfaceWord_succ]; simp [AnabelianReciprocityLaw.surfaceWord, Even.neg_one_pow (α := ℤˣ) (show Even r by simp [hr])]
  have surj : Surjective χ := fun u => (Int.units_eq_one_or u).elim (fun h => ⟨1, by simp [h]⟩)
    fun h => ⟨c 0, by rw [hχ, h]; exact ite_eq_left (show 0 < r by omega)⟩
  have index : χ.ker.index = 2 := by simp [Subgroup.index_ker, χ.range_eq_top_of_surjective surj]
  obtain ⟨g', n, N, ⟨M⟩, hg⟩ := exists_sortedMarking (U := χ.ker) (J := fun _ _ => True) (by simp)
  obtain rfl : n = 0 := by_contra fun h => by simpa using M.exists_map_loop_eq_castLE ⟨0, by omega⟩
  have cycles (i : Fin (r + 1 + 1)) : Nat.card (Cycles (punctured χ.ker) (c i)) = if i.1 < r then 1 else 2 := by
    have h := card_cycles (χ.comp fillLast) (punctured χ.ker) (χ.comap_ker _) (c i)
    rw [index_punctured, index, MonoidHom.comp_apply] at h
    have e : χ (fillLast (c i)) = if i.1 < r then -1 else 1 := by
      rw [fill_c, apply_dite χ]; simp only [hχ, map_one]; split_ifs <;> first | rfl | omega
    rw [e, apply_ite orderOf, orderOf_one, orderOf_eq_prime (p := 2) (x := (-1 : ℤˣ)) (by simp) (by decide)] at h
    split_ifs at h ⊢ <;> omega
  obtain rfl : g' = g := by
    have := Nat.card_congr M.e
    simp [Nat.card_sigma, cycles, Fin.sum_univ_castSucc] at this
    rw [index] at hg
    omega
  refine ⟨_, M.graph, by omega, M.isPointedCover, by rwa [M.dom_base], fun i j h => ?_⟩
  simp only [M.dom_base, MonoidHom.mem_ker, hχ]
  simpa using fun hi : r ≤ i.1 => hi.trans h

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
