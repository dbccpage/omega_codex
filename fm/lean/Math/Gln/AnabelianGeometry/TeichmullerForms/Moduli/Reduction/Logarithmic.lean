import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Model
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Integral

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Rigidity WithZero Nodal Finset Series
open Point hiding IsExpansion

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

theorem valuation_logDeriv_le {F : Type} [Field F] [Algebra k F] [IsFunctionField k F] {x : F}
    (hx : Transcendental k x) (v : Place k F) (f : F) :
    v.valuation (derivative k x f / f) ≤ exp (canonicalDivisor k x v + if v.ord f = 0 then 0 else 1) := by
  rcases eq_or_ne (derivative k x f) 0 with h | h
  · simp [h]
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have hf := (derivative_ne_zero_iff hx).1 h
  have := v.ord_derivative_add_ord_derivative hx (v.transcendental_of_ord_ne_zero (f := t) (by omega)) hf
  rw [map_div₀, v.valuation_eq_exp h, v.valuation_eq_exp (f := f) fun e => h (by simp [e]), ← exp_sub, exp_le_exp,
    canonicalDivisor_apply x ht]
  split_ifs with e
  · have := v.ord_nonneg_iff.2 (v.derivative_mem ht (v.ord_nonneg_iff.1 e.ge))
    omega
  · have := v.ord_derivative ht e
    omega

variable {E : Type} [CommRing E] [Algebra k E] [IsFunctionRing k E]

theorem exists_simple_poles {x η : E} (hx : IsNonconstant k x) (h₀ : ∀ c : Component k E, c.restrict η ≠ 0)
    (h₁ : ∀ P : Point k E, η ∈ P.stalk (P.ordDiff x + 1)) {ι : Type} [Fintype ι] (p : ι ↪ Point k E) (m : ι → ℕ)
    (hm : ∀ i, η ∈ (p i).stalk ((p i).ordDiff x - m i)) :
    ∃ S : Finset (Point k E), (∀ P, P ∈ S ↔ η ∉ P.stalk (P.ordDiff x)) ∧ ∑ i, (m i : ℤ) + 2 * eulerChar k E ≤ #S := by
  classical
  let D (c : Component k E) := principalDivisor k (c.restrict η) + canonicalDivisor k (c.restrict x)
  obtain ⟨o, ho⟩ : ∃ o : Point k E → ℤ, ∀ P, o P = D P.component P.place := ⟨_, fun _ => rfl⟩
  have mem (P : Point k E) (l) : η ∈ P.stalk l ↔ P.ordDiff x ≤ o P + l := by
    rw [mem_iff_le (Point.valuation_eq_exp (h₀ _)), ho]
    simp only [D, ordDiff, Finsupp.add_apply, principalDivisor_apply]
    omega
  obtain ⟨U, hU⟩ := exists_finset_of_eventually ((eventually_of_components (p := fun P => D P.component P.place = 0)
    fun c => (D c).hasFiniteSupport).and (univ.map p).eventually_cofinite_notMem)
  have total : ∑ P ∈ U, o P = -2 * eulerChar k E := by
    rw [← sum_part, eulerChar, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    have : (D c).degree = ∑ v ∈ c.part U, D c v := sum_subset
      (fun v hv => Component.mem_part.2 (by_contra fun h => Finsupp.mem_support_iff.1 hv (hU _ h).1)) (by simp)
    simp only [ho, ← this]
    rw [map_add, degree_principalDivisor, degree_canonicalDivisor (hx c)]
    ring
  simp only [mem, ← ho] at h₁ hm hU ⊢
  refine ⟨{P ∈ U | o P < 0}, fun P => ?_, ?_⟩
  · by_cases h : P ∈ U <;> simp [h, hU]
  have : ∑ i, (m i : ℤ) ≤ ∑ P ∈ U, (o P + if o P < 0 then 1 else 0) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (fun P h => by_contra fun n => (hU P n).2 h)
      fun P _ _ => by have := h₁ P; omega)
    rw [sum_map]
    exact sum_le_sum fun i _ => by have := hm i; omega
  rw [sum_add_distrib, sum_boole] at this
  omega

variable {T : Trait k} {G F : Type} {n : ℕ} [Group G] [Fintype G] [Field F] [Algebra T.K F] [IsFunctionField T.K F]
  [MulSemiringAction G F] [SMulCommClass G T.K F] [MulSemiringAction G E] [SMulCommClass G k E]

theorem specializes_deriv {f : Series G n T.K} {f₀ : Series G n k} {i} (h : T.Specializes (sheet i f) (sheet i f₀)) :
    T.Specializes (sheet i (deriv f)) (sheet i (deriv f₀)) := by
  simp only [Trait.specializes_iff, ← Series.coeff_apply, coeff_deriv] at h ⊢
  intro l
  obtain ⟨c, h⟩ := h (l - 1)
  exact ⟨(1 - l) * c, by simp [h]⟩

theorem sheet_expand_eq_zero (j : Coordinate k G n E) {i} {f : E} :
    sheet i (j.expand f) = 0 ↔ (j.pole i).component.restrict f = 0 := by
  rw [← (j.pole i).place.valuation.zero_iff, ← valuation_apply, ← (isExpansion_coordinate j i).valuation_eq]
  simp

theorem x_mem_stalk_iff (j : Coordinate k G n E) {P : Point k E} : j.x ∈ P.stalk 0 ↔ P ∉ univ.map j.pole := by
  simp only [Finset.mem_map, mem_univ, true_and]
  exact ⟨fun h ⟨i, e⟩ => by simp [← e, mem_iff_le (j.valuation_pole i)] at h, not_imp_comm.1 (j.exists_pole P)⟩

theorem NormalCover.x_mem_ring_iff {F : Type} [Field F] [Algebra k F] [IsFunctionField k F] [MulSemiringAction G F]
    [SMulCommClass G k F] (N : NormalCover k G n F) {v : Place k F} : N.x ∈ v.ring ↔ ¬∃ i, N.pole i = v :=
  ⟨fun h ⟨i, e⟩ => by rw [← e, ← Place.valuation_le_one_iff, N.valuation_pole] at h; revert h; decide,
    not_imp_comm.1 (N.exists_pole v)⟩

variable (E) in
structure Fibres (N : NormalCover T.K G n F) where
  W : Cover G n T.O
  map_eq : W.map (algebraMap T.O T.K) = N.cover
  j : Coordinate k G n E
  range_eq : j.expand.range = (W.map (T.special : T.O →+* k)).fractions
  generic : W.ring →+* F
  special : W.ring →+* E
  expand_generic : ∀ w, N.expand (generic w) = Series.map (algebraMap T.O T.K) w
  expand_special : ∀ w, j.expand (special w) = Series.map (T.special : T.O →+* k) w

namespace Fibres
variable {N : NormalCover T.K G n F}

theorem expand_injective (N : NormalCover T.K G n F) : Function.Injective N.expand :=
  .of_comp (f := sheet (1, ⟨0, N.pos⟩)) ((sheet _).comp (N.expand : F →+* Series G n T.K)).injective

theorem nonempty {W : Cover G n T.O} (h : W.map (algebraMap T.O T.K) = N.cover) :
    Nonempty (Fibres (W.map (T.special : T.O →+* k)).fractions N) := by
  have lift {K R : Type} [Field K] [CommRing R] [Algebra K R] (t : T.O →+* K) (e : R →ₐ[K] Series G n K)
      (inj : Function.Injective e) (he : e.range = (W.map t).fractions) :
      ∃ r : W.ring →+* R, ∀ w, e (r w) = Series.map t w := by
    choose r hr using fun w : W.ring => e.mem_range.1 (he.ge (show Series.map t w.1 ∈ _ from
      ⟨1, Polynomial.monic_one, by simpa using W.map_mem t w.2⟩))
    refine ⟨.mk' ⟨⟨r, ?_⟩, fun _ _ => ?_⟩ fun _ _ => ?_, hr⟩ <;> exact inj (by simp [hr])
  obtain ⟨j, hj⟩ := (W.map (T.special : T.O →+* k)).exists_coordinate (Subalgebra.val _) Subtype.val_injective
    (E := (W.map (T.special : T.O →+* k)).fractions) (fun _ _ => rfl) (Subalgebra.range_val _)
  have e := (congrArg AlgHom.range hj).trans (Subalgebra.range_val _)
  obtain ⟨r, hr⟩ := lift (algebraMap T.O T.K) N.expand (expand_injective N) (h ▸ N.range_eq)
  obtain ⟨s, hs⟩ := lift _ j.expand j.injective e
  exact ⟨W, h, j, e, r, s, hr, hs⟩

variable (Y : Fibres E N)

@[simp] theorem generic_algebraMap (c : T.O) : Y.generic (algebraMap _ _ c) = algebraMap T.K F (algebraMap _ _ c) :=
  expand_injective N (by simp [expand_generic])

@[simp] theorem special_algebraMap (c : T.O) : Y.special (algebraMap _ _ c) = algebraMap k E (T.special c) :=
  Y.j.injective (by simp [expand_special])

theorem generic_injective : Function.Injective Y.generic := fun a b h => Subtype.ext <| Series.ext fun i l =>
  IsFractionRing.injective T.O T.K (by simpa only [expand_generic, coeff_map] using congr(Series.coeff i l (N.expand $h)))

theorem specializes (w i) : T.Specializes (sheet i (N.expand (Y.generic w))) (sheet i (Y.j.expand (Y.special w))) := by
  rw [expand_generic, expand_special]
  exact ⟨sheet i w, rfl, rfl⟩

theorem valuation_le (w i) : (Y.j.pole i).valuation (Y.special w) ≤ (N.pole i).valuation (Y.generic w) := by
  rw [← (N.isExpansion i).valuation_eq, ← (isExpansion_coordinate Y.j i).valuation_eq]
  exact (Y.specializes w i).valuation_le

theorem generic_mem (w) {v : Place T.K F} (hv : N.x ∈ v.ring) : Y.generic w ∈ v.ring :=
  (N.mem_ring _).1 (by rw [expand_generic, ← Y.map_eq]; exact Y.W.map_mem _ w.2) v hv

theorem special_mem (w) {P : Point k E} (hP : Y.j.x ∈ P.stalk 0) : Y.special w ∈ P.stalk 0 :=
  Y.j.mem_stalk_of_mem_ring (Y.expand_special w ▸ Y.W.map_mem _ w.2) hP

theorem exists_generic_eq {f : F} (h₁ : ∀ v : Place T.K F, N.x ∈ v.ring → f ∈ v.ring) (h₂ : ∀ i, N.gauss i f ≤ 1) :
    ∃ w, Y.generic w = f := by
  obtain ⟨w, hw, e⟩ := exists_map_eq_of_gauss_le Y.W (f := N.expand f) (Y.map_eq ▸ (N.mem_ring f).2 h₁) h₂
  exact ⟨⟨w, hw⟩, expand_injective N ((Y.expand_generic _).trans e)⟩

def LiesOver (v : Place T.K F) (P : Point k E) : Prop :=
  N.x ∈ v.ring ∧ ∀ w, v.valuation (Y.generic w) < 1 → P.eval (Y.special w) = 0

theorem eval_eq_of_liesOver {v : Place T.K F} {P Q : Point k E} (hP : Y.LiesOver v P) (hQ : Y.LiesOver v Q) (w) :
    P.eval (Y.special w) = Q.eval (Y.special w) := by
  obtain ⟨a, ha, -⟩ := v.existsUnique_value (Y.generic_mem w hP.1)
  rcases le_or_gt (T.abs a) 1 with h | h
  · obtain ⟨c, rfl⟩ := T.abs_le_one_iff.1 h
    have : v.valuation (Y.generic (w - algebraMap _ _ c)) < 1 := by simpa using ha
    simpa using (hP.2 _ this).trans (hQ.2 _ this).symm
  have ne := T.abs.pos_iff.1 (one_pos.trans h)
  have lt := (T.abs.one_lt_val_iff ne).1 h
  obtain ⟨c, hc⟩ := T.abs_le_one_iff.1 lt.le
  have := hP.2 (algebraMap _ _ c * w - 1) <| by
    convert Right.mul_lt_one_of_le_of_lt (v.valuation_le_one_iff.2 (v.algebraMap_mem a⁻¹)) ha using 1
    rw [← map_mul]
    simp [hc, mul_sub, ne]
  simp [T.abs_lt_one_iff.1 (hc ▸ lt)] at this

theorem exists_liesOver {f : F} {η : E}
    (hη : ∀ i, T.Reduces (sheet i (N.expand (derivative T.K N.x f / f))) (sheet i (Y.j.expand η)))
    (h₁ : ∀ P : Point k E, η ∈ P.stalk (P.ordDiff Y.j.x + 1)) {P : Point k E} (hP : Y.j.x ∈ P.stalk 0)
    (pole : η ∉ P.stalk (P.ordDiff Y.j.x))
    (alone : ∀ Q : Point k E, Y.j.x ∈ Q.stalk 0 → Q ≠ P → ∃ w, P.eval (Y.special w) ≠ Q.eval (Y.special w)) :
    ∃ v : Place T.K F, v.ord f ≠ 0 ∧ Y.LiesOver v P := by
  classical
  have nx := Y.j.isNonconstant
  by_contra H
  have (v : Place T.K F) : ∃ w, P.eval (Y.special w) ≠ 0 ∧ (v.ord f ≠ 0 → N.x ∈ v.ring → v.valuation (Y.generic w) < 1) := by
    contrapose! H
    have h := H 1 (by simp)
    exact ⟨v, h.1, h.2.1, fun w lt => by_contra fun ne => (H w ne).2.2.not_gt lt⟩
  choose a a₁ a₂ using this
  have (Q : Point k E) : ∃ w, P.eval (Y.special w) ≠ 0 ∧ (Y.j.x ∈ Q.stalk 0 ∧ Q ≠ P → Q.eval (Y.special w) = 0) := by
    by_cases h : Y.j.x ∈ Q.stalk 0 ∧ Q ≠ P
    · obtain ⟨w, hw⟩ := alone Q h.1 h.2
      exact ⟨w - algebraMap T.O _ (algebraMap k _ (Q.eval (Y.special w))), by simpa [sub_eq_zero] using hw⟩
    · exact ⟨1, by simp, fun a => (h a).elim⟩
  choose b b₁ b₂ using this
  obtain ⟨S, hS⟩ := exists_finset_of_eventually (eventually_residue k Y.j.x η)
  obtain ⟨w, ne, wa, wb⟩ : ∃ w, P.eval (Y.special w) ≠ 0 ∧ (∀ v : Place T.K F, v.ord f ≠ 0 → a v ∣ w) ∧ ∀ Q ∈ S, b Q ∣ w := by
    refine ⟨(∏ v ∈ (principalDivisor T.K f).support, a v) * ∏ Q ∈ S, b Q, ?_,
      fun v hv => (dvd_prod_of_mem a (by simpa)).mul_right _, fun Q hQ => (dvd_prod_of_mem b hQ).mul_left _⟩
    rw [map_mul, eval_mul (Y.special_mem _ hP) (Y.special_mem _ hP), map_prod Y.special, map_prod Y.special,
      eval_prod fun _ => Y.special_mem _ hP, eval_prod fun _ => Y.special_mem _ hP]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun v _ => a₁ v) (prod_ne_zero_iff.2 fun Q _ => b₁ Q)
  have dual : N.expand (derivative T.K N.x f / f * Y.generic w) ∈ N.cover.dualizing := N.mem_dualizing.2 fun v hv => by
    have h := valuation_logDeriv_le N.transcendental v f
    have reg (w) := Place.mem_stalk_zero.2 (Y.generic_mem w hv)
    split_ifs at h with e
    · exact v.stalk_mono (by omega) (Place.mul_mem_stalk h (reg w))
    · obtain ⟨u, rfl⟩ := wa v e
      rw [Y.generic.map_mul]
      exact v.stalk_mono (by omega) (Place.mul_mem_stalk h
        (Place.mul_mem_stalk (m := -1) (Place.mem_stalk_iff_lt.2 (by simpa using a₂ v e hv)) (reg u)))
  have := residue_eq_zero_of_reduces (f₀ := Y.j.expand (η * Y.special w)) dual fun i => by
    simpa only [map_mul] using (hη i).mul (Y.specializes w i).reduces
  rw [Y.j.residue_expand _ {P} (by simpa), sum_singleton, Point.residue_mul nx (h₁ P) (Y.special_mem w hP)] at this
  · exact mul_ne_zero (Point.residue_ne_zero nx (valuation_eq_of_notMem (h₁ P) pole)) ne this
  intro Q other hQ
  rw [Point.residue_mul nx (h₁ Q) (Y.special_mem w hQ)]
  by_cases h : Q ∈ S
  · obtain ⟨u, rfl⟩ := wb Q h
    rw [map_mul, eval_mul (Y.special_mem _ hQ) (Y.special_mem _ hQ), b₂ Q ⟨hQ, by simpa using other⟩, zero_mul, mul_zero]
  · rw [hS Q h, zero_mul]

def IsCritical (f : F) (i : G × Fin n) (m : ℕ) : Prop := ∃ (c : T.K) (f₀ : E),
  T.Specializes (sheet i (N.expand (c • f))) (sheet i (Y.j.expand f₀)) ∧ (Y.j.pole i).valuation f₀ = exp 0 ∧
    (Y.j.pole i).component.restrict (derivation k Y.j.x f₀) ≠ 0 ∧ derivation k Y.j.x f₀ ∈ (Y.j.pole i).stalk (-2 - m)

theorem exists_glued {f : F} {m : G × Fin n → ℕ} (hf : ∀ i, Y.IsCritical f i (m i))
    (hm : 2 * genus T.K F + #(principalDivisor T.K f).support ≤ ∑ i, m i + 2) :
    ∃ S : Finset (Point k E), 2 * (genus T.K F - 1 + eulerChar k E) ≤ #S ∧ ∀ P ∈ S, Y.j.x ∈ P.stalk 0 ∧
      ∃ Q : Point k E, Y.j.x ∈ Q.stalk 0 ∧ Q ≠ P ∧ ∀ w, P.eval (Y.special w) = Q.eval (Y.special w) := by
  classical
  have nx := Y.j.isNonconstant
  obtain ⟨_, h, hη⟩ := exists_reduces Y.W (f := N.expand (derivative T.K N.x f / f))
    (by rw [Y.map_eq, ← N.range_eq]; exact ⟨_, rfl⟩)
    fun i => (map_div₀ (N.gauss i) ..).trans_le (div_le_one_of_le₀ (N.gauss_derivative_le i f) zero_le)
  obtain ⟨η, rfl⟩ := Y.j.expand.mem_range.1 (Y.range_eq.ge h)
  choose c f₀ spec unit ne zero using hf
  have eq (i) : (Y.j.pole i).component.restrict (η * f₀ i) = (Y.j.pole i).component.restrict (derivation k Y.j.x (f₀ i)) := by
    rw [← sub_eq_zero, ← map_sub, ← sheet_expand_eq_zero, map_sub, map_sub, sub_eq_zero, map_mul, map_mul, Y.j.expand_derivation]
    refine ((hη i).mul (spec i).reduces).unique ?_
    rw [← map_mul, ← map_mul, mul_smul_comm, div_mul_cancel_of_imp fun e => by simp [e], ← Derivation.map_smul,
      N.expand_derivative]
    exact (specializes_deriv (spec i)).reduces
  have log (d : Component k E) : d.restrict η ≠ 0 ∧ ∃ h, d.restrict η = derivative k (d.restrict Y.j.x) h / h := by
    obtain ⟨v, hv⟩ := nx.exists_pole d
    obtain ⟨i, hi⟩ := Y.j.exists_pole _ hv
    obtain rfl : (Y.j.pole i).component = d := congrArg _ hi
    have := mul_ne_zero_iff.1 (((map_mul ..).symm.trans (eq i)).trans_ne (ne i))
    exact ⟨this.1, _, eq_div_of_mul_eq this.2 (by simpa using eq i)⟩
  have h₁ (P : Point k E) : η ∈ P.stalk (P.ordDiff Y.j.x + 1) := by
    obtain ⟨h, e⟩ := (log P.component).2
    rw [mem_stalk, valuation_apply, e, ordDiff]
    exact (valuation_logDeriv_le (nx _) _ h).trans (exp_le_exp.2 (by omega))
  have h₂ (i) : η ∈ (Y.j.pole i).stalk ((Y.j.pole i).ordDiff Y.j.x - m i) := by
    rw [Y.j.ordDiff_pole, ← sub_zero (_ - _), ← mul_mem_iff (unit i), mem_stalk, valuation_apply, eq]
    exact zero i
  obtain ⟨S, hS, card⟩ := exists_simple_poles nx (fun d => (log d).1) h₁ Y.j.pole m h₂
  have fin (P) (hP : P ∈ S) : Y.j.x ∈ P.stalk 0 := by_contra fun h => by
    obtain ⟨i, rfl⟩ := Y.j.exists_pole P h
    exact (hS _).1 hP (mem_of_le (h₂ i))
  let glued (P : Point k E) := ∃ Q : Point k E, Y.j.x ∈ Q.stalk 0 ∧ Q ≠ P ∧ ∀ w, P.eval (Y.special w) = Q.eval (Y.special w)
  refine ⟨S.filter glued, ?_, fun P hP => (mem_filter.1 hP).imp_left (fin P)⟩
  have : #{P ∈ S | ¬glued P} ≤ #(principalDivisor T.K f).support := by
    refine card_le_card_of_forall_subsingleton (fun P v => Y.LiesOver v P) (fun P hP => ?_) fun v _ P hP Q hQ => ?_
    · obtain ⟨a, b⟩ := mem_filter.1 hP
      simpa using Y.exists_liesOver hη h₁ (fin P a) ((hS P).1 a) fun Q c d => not_forall.1 fun e => b ⟨Q, c, d, e⟩
    · exact by_contra fun h => (mem_filter.1 hQ.1).2 ⟨P, fin P (mem_filter.1 hP.1).1, h, Y.eval_eq_of_liesOver hQ.2 hP.2⟩
  have := S.card_filter_add_card_filter_not glued
  zify at hm
  omega

theorem nonempty_model {f : F} {m : G × Fin n → ℕ} (hf : ∀ i, Y.IsCritical f i (m i))
    (hm : 2 * genus T.K F + #(principalDivisor T.K f).support ≤ ∑ i, m i + 2)
    (large : ∀ c : Component k E, 2 * genus T.K F + 2 ≤ #(c.part (univ.map Y.j.pole))) : Nonempty (Model T F E) := by
  obtain ⟨centre, e⟩ := Y.j.pole.injective.surjective_comp_right N.pole
  replace e (i) : centre (Y.j.pole i) = N.pole i := congrFun e i
  refine ⟨{
    poles := univ.map Y.j.pole
    centre, large
    injOn := forall_mem_map.2 fun _ _ => forall_mem_map.2 fun _ _ => by simp [e]
    Reduces f f₀ := ∃ w, Y.generic w = f ∧ Y.special w = f₀
    zero := ⟨0, by simp⟩
    add := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, by simp [h, h']⟩
    smul := fun t _ _ ⟨w, h⟩ => ⟨algebraMap T.O _ (algebraMap k _ t) * w, by
      simp [h, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k T.O T.K]⟩
    regular := fun ⟨w, _, h⟩ P hP => h ▸ Y.special_mem w ((x_mem_stalk_iff _).2 hP)
    exists_reduces f h₀ h := ?_
    exists_expansions := forall_mem_map.2 fun i _ => ⟨_, _, e i ▸ N.isExpansion i, isExpansion_coordinate Y.j i, by
      rintro _ _ ⟨w, rfl, rfl⟩; exact Y.specializes w i⟩
    connected := ?_
    exists_glued := ?_ }⟩
  · obtain ⟨c, w, hw, a, b⟩ := exists_primitive Y.W (f := N.expand f) (Y.map_eq ▸ (N.mem_ring f).2 fun v hv => by_contra fun n => by
      obtain ⟨_, a, rfl⟩ := h v n
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 a
      exact N.x_mem_ring_iff.1 hv ⟨i, (e i).symm⟩) ((map_ne_zero_iff _ (expand_injective N)).2 h₀)
    exact ⟨c, _, fun z => b (by rw [← Y.expand_special ⟨w, hw⟩, z, map_zero]), ⟨w, hw⟩,
      expand_injective N (by rw [expand_generic, a, map_smul]), rfl⟩
  · rintro _ _ ⟨w, -, rfl⟩ h
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 ((connected_special Y.W (Y.map_eq ▸ N.connected)).le
      (show Y.j.expand (Y.special w) ∈ _ from
        ⟨Y.expand_special w ▸ Y.W.map_mem _ w.2, fun i => (Y.j.mem_stalk_pole i _ 0).1 (h _)⟩))
    exact ⟨a, Y.j.injective (by rw [← ha, AlgHom.commutes])⟩
  · refine (Y.exists_glued hf hm).imp fun S => And.imp_right fun h P hP => ?_
    obtain ⟨a, Q, b, ne, H⟩ := h P hP
    exact ⟨(x_mem_stalk_iff _).1 a, Q, (x_mem_stalk_iff _).1 b, ne, fun _ _ ⟨w, _, e⟩ => e ▸ H w⟩

end Fibres
end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
