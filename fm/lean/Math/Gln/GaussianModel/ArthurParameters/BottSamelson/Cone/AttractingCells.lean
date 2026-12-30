import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.EquivariantKTheory
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.Defs
import Gln.GaussianModel.ArthurParameters.BottSamelson.FixedPoints

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word.Tower
open RamanujanBound Variety
variable {k P : Type} [Field k] [AddCommGroup P] {T : Tower k P} {d : ℕ} {ξ : P →+ ℤ} (iso : T.Isolates d ξ)

include iso in
theorem Isolates.smul (c : ℤˣ) : T.Isolates d (c • ξ) := fun e j l => (smul_ne_zero_iff_ne c).2 (iso e j l)

def subexpression (i : Fin d → Bool) (j : ℕ) : Bool := if h : j < d then i ⟨j, h⟩ else false

theorem existsUnique_subexpression (e : ℕ → Bool) : ∃! i : Fin d → Bool, ∀ j < d, subexpression i j = e j :=
  ⟨(e ·), fun _ l => dite_eq_left l, fun _ h => funext fun j => (dite_eq_left j.2).symm.trans (h j j.2)⟩

namespace Model
variable (M : T.Model d) [UniqueSums P] (e : ℕ → Bool)

theorem exists_coord {j} (l : j < d) : ∃ (g : _) (a : M.X.A), a.1 ∈ forms k T.γ g ∧ T.weight e d g = T.weight e d (chartDeg e T.γ j) ∧
    (∀ J, a ∈ (M.face e J).ideal ↔ j ∉ J) ∧ ∀ J : Finset ℕ, j ∈ J → (∀ i ∈ J, i < d) → ∀ g, ∀ f ∈ M.X.deg g, f ∈ (M.face e (J.erase j)).ideal →
      ∃ u ∉ (M.face e ∅).ideal, ∃ b, u * f - b * a ∈ (M.face e J).ideal := by
  obtain ⟨g, a, s, p, q, ne, eq⟩ := M.exists_ratio e 0 l (entry_mem T.γ j (if e j then 0 else 1))
  rw [show chart e (MvPolynomial.X (R := k)) j (if e j then 0 else 1) 0 = .X j by cases f : e j <;> simp [chart, f]] at eq
  have val (J) : value (chart e (general k J)) a.1 = general k J j * value (chart e (general k J)) s.1 := by simp [← M.aeval_onChart, eq]
  have unit {g s} (h : s ∈ M.X.deg g) : s ∉ (M.face e ∅).ideal ↔ value (chart e (0 : ℕ → k)) s.1 ≠ 0 := by rw [face_empty, Coords.mem_pt _ h]; rfl
  have p' : a ∈ M.X.deg _ := forms_comp (plain P d) p
  have q' : s ∈ M.X.deg _ := forms_comp (plain P d) q
  refine ⟨_, a, p, by rw [map_add, T.weight_eq_zero e (M.le s.2) q ne, add_zero]; rfl, fun J => ?_, fun J m sub g' (f : M.A) h z => ?_⟩
  · rw [M.mem_face e _ p', val, mul_eq_zero_iff_right (mt (M.mem_face e J q').2 (mt (M.face_anti e J.empty_subset ·) ((unit q').2 ne)))]
    simp [general]
  obtain ⟨Q, div⟩ : MvPolynomial.X j ∣ value (chart e (general k J)) f.1 - value (chart e (general k (J.erase j))) f.1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk k, map_value, map_value, map_chart, map_chart]
    congr 3; funext i; by_cases e : i = j <;> simp [general, e, m]
  rw [(M.mem_face e _ h).1 z, sub_zero] at div
  obtain ⟨l', b, t, hb, ht, ne', eq'⟩ := M.exists_ratio_poly e 0 Q (g' - plain P d (chartDeg e T.γ j))
  have idem (i) : (general k J i).aeval (general k J) = general k J i := by by_cases m : i ∈ J <;> simp [general, m]
  replace div := congr(MvPolynomial.aeval (general k J) $div)
  replace eq' := congr(MvPolynomial.aeval (general k J) $eq')
  rw [map_mul, M.aeval_onChart, M.aeval_onChart, MvPolynomial.comp_aeval_apply, show (fun i => MvPolynomial.aeval (R := k) (general k J) (if i < d then .X i else 0)) = general k J from
    funext fun i => by by_cases l : i < d; exacts [by simp [l], by simp [l, general, mt (sub i) l]]] at eq'
  simp only [map_value, map_chart, RingHom.coe_coe, idem, map_mul, MvPolynomial.aeval_X] at div
  refine ⟨s * t, (M.face e ∅).isPrime.mul_notMem ((unit q').2 ne) ((unit ht).2 ne'), b, (M.mem_face e J (sub_mem (M.X.mul_mem (M.X.mul_mem q' ht rfl) h rfl)
    (M.X.mul_mem hb p' ?_))).2 ?_⟩
  · have (a b c d : Fin d → ℤ) : a - b + c + (b + d) = d + c + a := by abel
    exact this ..
  change value _ (s.1 * t.1 * f.1 - b.1 * a.1) = 0
  simp only [map_sub, map_mul, val, div, eq']; ring

include iso

theorem exists_face (c : ℤˣ) (y : M.X.Point) : ∃ i : Fin d → Bool, letI e := subexpression i
    M.face e {j ∈ .range d | 0 < c • ξ (T.weight e d (chartDeg e T.γ j))} ≤ y ∧ ∀ g, ∀ f ∈ (M.action ξ).part g, f ∈ y.ideal → f ∈ (M.face e ∅).ideal := by
  obtain ⟨m, v⟩ := @exists_gal _ _ _ _ _ _ M y.ideal y.isPrime y.relevant
  obtain ⟨e', x, χ, same, pos⟩ := (iso.smul c).exists_chart m
  obtain ⟨i, eq, -⟩ := existsUnique_subexpression (d := d) e'
  refine ⟨i, ?_⟩
  generalize subexpression i = e at eq
  let x' (j) := if j < d then x j else 0
  replace pos (j) (l : j < d) (ne : x' j ≠ 0) : 0 < (c • ξ) (T.weight e d (chartDeg e T.γ j)) := by
    rw [T.weight_congr eq, chartDeg, eq j l]; exact pos j l (by simpa [x', l] using ne)
  replace v {g} {f : M.A} (h : f ∈ M.X.deg g) : f ∈ y.ideal ↔ value (chart e x') f.1 = 0 := by
    refine (v f).trans ?_
    rw [← M.le f.2 _ _ _ same, show value (scale _ χ _) f.1 = _ from h _ χ _, (χ.val_isUnit _).mul_right_eq_zero]
    exact (M.le f.2 _ _ _ (.of_eq fun j l => by simp [chart, eq j l, x', l])).congr_left
  refine ⟨(M.face_le e (c := x') _ fun j no => ?_).trans (le_of_forms fun g f h m => (v h).2 ((Coords.mem_pt _ h).1 m)), fun g (f : M.A) h m => ?_⟩
  · by_cases l : j < d
    exacts [by_contra fun ne => no (by simpa [l] using pos j l ne), ite_eq_right l]
  have h' := (M.action ξ).part_le _ h
  rw [face_empty, Coords.mem_pt _ h']
  by_contra ne
  obtain ⟨g, rfl, a, p, q⟩ := M.exists_fine _ h (RingHom.ker (M.coords (chart e (0 : ℕ → k))).eval).toAddSubmonoid ne
  obtain ⟨g', r, b, p', q'⟩ := M.exists_fine _ h (AlgHom.equalizer (M.coords (chart e 0)).eval (M.coords (chart e x')).eval).toAddSubmonoid fun z => ne <| by
    refine (map_eq_zero (Algebra.ofId k _)).1 (((map_value ..).trans ?_).trans (z.trans ((v h').1 m)))
    simp only [map_chart, Pi.zero_apply, map_zero]; rfl
  have := (subWeight_plain ξ g').symm.trans ((congrArg (subWeight T d e ξ) r).trans (subWeight_plain ξ g))
  exact q' ((T.value_limit e (M.le b.2) p' _ pos).2.trans (ite_eq_left (by simp [this, T.weight_eq_zero e (M.le a.2) p q])))

theorem face_range : M.face e (.range d) = M.X.generic :=
  have ⟨_, le, _⟩ := M.exists_face iso 1 M.X.generic
  (Point.eq_of_dim_le (generic_le _) (((Point.dim_anti le).trans (M.dim_face (by simp +contextual)).le).trans
    ((Finset.card_filter_le ..).trans (M.dim_face (by simp)).ge))).symm

theorem dim_eq : M.X.dim = d :=
  have : M.X.generic.dim = d := by rw [← M.face_range iso default, M.dim_face (by simp), Finset.card_range]
  le_antisymm (dim_le_iff.2 fun x => (Point.dim_anti (generic_le x)).trans this.le) (this.ge.trans (Point.dim_le _))

theorem exists_cube : ∃ Q : Cube (Fin d) (M.action ξ).stack, (∀ J, (M.action ξ).point (Q.face J) = M.face e (Jᶜ.map Fin.valEmbedding)) ∧
    ∀ j, subWeight T d e ξ (Q.coord j).deg = ξ (T.weight e d (chartDeg e T.γ j)) := by
  choose g a h wt mem step using fun j : Fin d => M.exists_coord e j.2
  have eq (J) : (M.stackFace e ξ J).ideal = (M.face e J).ideal := congrArg Point.ideal M.point_stackFace
  refine ⟨.ofSteps (fun J => M.stackFace e ξ (Jᶜ.map Fin.valEmbedding)) (fun j => ⟨_, a j, M.mem_part ξ (h j)⟩) (fun y l => ?_) (fun J J' l => ?_) ?_
    (fun j J => ?_) fun J j no g f m z => ?_, fun _ => M.point_stackFace, fun j => (subWeight_plain ξ _).trans (congrArg ξ (wt j))⟩
  · have : IsMax (M.face e ∅) := M.face_empty e ▸ Coords.isMax_pt _
    simp only [Point.le_def, Finset.compl_univ, Finset.map_empty, eq] at l ⊢
    exact this (b := (M.action ξ).point y) l
  · exact Map.pt_mono _ (M.face_anti e (by simpa using l))
  · rw [eq, show (∅ᶜ : Finset (Fin d)).map Fin.valEmbedding = .range d by simp [Nat.Iio_eq_range], M.face_range iso]
    exact bot_unique (generic_le (X := M.X) ⟨⊥, fun h => M.X.generic.relevant (h.trans bot_le)⟩)
  · rw [eq]; exact (mem j _).trans (by simp [Fin.val_inj])
  simp only [eq, Finset.compl_univ, Finset.map_empty, Finset.compl_insert, Finset.map_erase] at z ⊢
  exact step j _ (by simpa [Fin.val_inj]) (by simp) _ f ((M.action ξ).part_le _ m) z

def cube : Cube (Fin d) (M.action ξ).stack := (M.exists_cube iso e).choose

theorem point_pt : (M.action ξ).point (M.cube iso e).pt = M.face e ∅ := ((M.exists_cube iso e).choose_spec.1 _).trans (by simp)

theorem point_cell (c) : (M.action ξ).point ((M.cube iso e).cell (subWeight T d e ξ) c) = M.face e {j ∈ .range d | 0 < c • ξ (T.weight e d (chartDeg e T.γ j))} := by
  refine ((M.exists_cube iso e).choose_spec.1 _).trans (congrArg _ ?_)
  rw [Finset.compl_filter, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.filter_map]
  refine congrArg _ (Finset.filter_congr fun j _ => .trans congr(¬c • $((M.exists_cube iso e).choose_spec.2 j) < 0).to_iff (not_lt.trans (Ne.le_iff_lt ?_)))
  rw [ne_comm, smul_ne_zero_iff_ne, T.weight_chartDeg j.2]
  split_ifs <;> simpa using iso e j j.2

abbrev Characters := FractionRing (AddMonoidAlgebra ℂ ℤ)

def character : AddChar ℤ Characters := (algebraMap (AddMonoidAlgebra ℂ ℤ) _).toMonoidHom.compAddChar (genericChar ℂ ℤ)

omit iso in
theorem independent : LinearIndependent ℂ character :=
  (AddMonoidAlgebra.basis ℤ ℂ).linearIndependent.map' (IsScalarTower.toAlgHom ℂ _ Characters).toLinearMap (LinearMap.ker_eq_bot.2 (IsFractionRing.injective _ _))

abbrev fixedPoints : (M.action ξ).Fixed (Fin d → Bool) := M.fixed (ξ := .id ℤ) iso existsUnique_subexpression

theorem pt_fixedPoints (i) : (M.fixedPoints iso).pt i = (M.cube iso (subexpression i)).pt :=
  (M.pt_fixed ..).trans (Point.ext congr(($(M.point_stackFace.trans (M.point_pt iso _).symm)).ideal))

def paving : AttractingCellPaving (Fin d) (Fin d → Bool) (Lex (Fin d → ℤ)) Characters (M.scaling ξ) where
  cube i := M.cube iso (subexpression i)
  closed i := (congrArg IsMax ((M.point_pt iso _).trans (M.face_empty _))).mpr (Coords.isMax_pt _)
  wt i := subWeight T d (subexpression i) ξ
  wt_mk := (M.fixedPoints iso).wt_mk
  wt_ne i j := ((M.exists_cube iso _).choose_spec.2 j).trans_ne (by rw [T.weight_chartDeg j.2]; split_ifs <;> simpa using iso _ j j.2)
  nonneg {i c} := fun {s} no => by
    generalize subexpression i = e at no
    obtain ⟨g, f : M.A, h⟩ := s
    obtain ⟨g, rfl, a, p, q⟩ := M.exists_fine _ h (RingHom.ker ((value (chart e (general k _))).comp M.A.val)).toAddSubmonoid
      fun z => no ((M.point_cell iso e c).ge ((M.mem_face e _ ((M.action ξ).part_le _ h)).2 z))
    exact (not_lt.1 (mt (T.value_limit e (M.le a.2) p (c • ξ) (by simp +contextual [general])).1 q)).trans (congrArg (c • ·) (subWeight_plain ξ g)).ge
  cover c y := (M.exists_face iso c ((M.action ξ).point y)).imp fun i h => ⟨(M.point_cell iso _ c).trans_le h.1,
    le_of_forms fun g f m z => (M.point_pt iso _).ge (h.2 g f m z)⟩
  rank i := toLex fun j => ξ (T.weight (subexpression i) d (chartDeg (subexpression i) T.γ j))
  lt {c i i'} le ne := by
    have ex : ∃ j < d, subexpression i j ≠ subexpression i' j := (Function.ne_iff.1 ne).elim fun j h => ⟨j, j.2, by simpa [subexpression]⟩
    generalize subexpression i = e, subexpression i' = e' at *
    obtain ⟨j, ⟨l, ne⟩, first⟩ := Nat.findX ex
    have pre (i) (p : i < j) : e i = e' i := not_not.1 fun ne => first i p ⟨p.trans l, ne⟩
    have := (Finset.mem_filter.1 (M.mem_of_face_le (((M.point_cell iso e c).ge.trans le).trans (M.point_pt iso e').le) l pre ne)).2
    refine ⟨⟨j, l⟩, fun i (p : i < j) => congrArg (c • ξ ·) ?_, show c • ξ _ < c • ξ _ from ?_⟩
    · simp only [T.weight_chartDeg i.2, pre i p, T.weight_congr fun x q => pre x (q.trans p)]
    simp only [T.weight_chartDeg l, T.weight_congr pre, Bool.eq_not_of_ne ne] at this ⊢
    cases h : e' j <;> simpa [h] using this
  χ := character
  independent := independent
  term := (M.fixedPoints iso).term independent.injective
  rule i := ⟨(M.fixedPoints iso).isAdditive_term _ i, fun o d => (M.fixedPoints iso).term_eq_zero _ ⟨o, Set.subset_univ _⟩
    (Set.disjoint_left.1 d (M.pt_fixedPoints iso i))⟩
  term_twist i g _ o := ((M.fixedPoints iso).term_twist independent.injective o i g :)
  term_pt i := by
    rw [← M.pt_fixedPoints iso i]
    exact ((M.fixedPoints iso).term_pt independent.injective i i).trans_ne (by simp)

end Model
end ArthurParameters.Word.Tower
