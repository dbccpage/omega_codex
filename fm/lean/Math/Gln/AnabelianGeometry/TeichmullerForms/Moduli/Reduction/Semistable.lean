import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Logarithmic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Discs

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Rigidity WithZero Nodal Finset Series

section line
variable {K F : Type} [Field K] [Field F] [Algebra K F] [IsFunctionField K F] {y : F} {Θ B : Finset K} {r : K → K}
  {v : Place K F} {z θ : K}

def HasValue (v : Place K F) (y : F) (z : K) : Prop := v.valuation (y - algebraMap K F z) < 1

theorem HasValue.mem (h : HasValue v y z) : y ∈ v.ring := by
  simpa using add_mem (v.valuation_le_one_iff.1 h.le) (v.algebraMap_mem z)

theorem HasValue.valuation_sub (h : HasValue v y z) (ne : z ≠ θ) : v.valuation (y - algebraMap K F θ) = 1 := by
  have := v.isTrivialOn.eq_one _ (sub_ne_zero.2 ne)
  exact (v.valuation.map_eq_of_sub_lt (by rw [this]; simpa using! h)).trans this

theorem HasValue.unique (h : HasValue v y z) (h' : HasValue v y θ) : z = θ :=
  by_contra fun ne => h'.ne (h.valuation_sub ne)

theorem valuation_sub_of_pole (h : y ∉ v.ring) (θ : K) : v.valuation (y - algebraMap K F θ) = v.valuation y :=
  v.valuation.map_sub_eq_of_lt_left ((v.valuation_le_one_iff.2 (v.algebraMap_mem θ)).trans_lt
    (not_le.1 (mt v.valuation_le_one_iff.1 h)))

omit [IsFunctionField K F] in
theorem sub_algebraMap_ne_zero (hy : Transcendental K y) (θ : K) : y - algebraMap K F θ ≠ 0 :=
  fun h => hy (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap θ)

theorem hasValue_iff_ord (hy : Transcendental K y) : HasValue v y θ ↔ 0 < v.ord (y - algebraMap K F θ) := by
  rw [HasValue, v.valuation_eq_exp (sub_algebraMap_ne_zero hy θ), ← exp_zero, exp_lt_exp, neg_neg_iff_pos]

def simpleFraction (y : F) (r : K → K) (θ : K) : F := algebraMap K F (r θ) / (y - algebraMap K F θ)

theorem simpleFraction_mem (h : ¬HasValue v y θ) : simpleFraction y r θ ∈ v.ring := by
  rw [← v.valuation_le_one_iff, simpleFraction, map_div₀]
  exact div_le_one_of_le₀ ((v.valuation_le_one_iff.2 (v.algebraMap_mem _)).trans (not_lt.1 h)) zero_le

theorem HasValue.sum_sub_mem (h : HasValue v y z) (hz : z ∈ Θ) :
    ∑ θ ∈ Θ, simpleFraction y r θ - simpleFraction y r z ∈ v.ring := by
  classical
  rw [← sum_erase_eq_sub hz]
  exact sum_mem fun θ hθ => simpleFraction_mem fun h' => ne_of_mem_erase hθ (h'.unique h)

theorem valuation_sum_sub (hy : Transcendental K y) (hz : z ∉ Θ) :
    v.valuation (∑ θ ∈ Θ, simpleFraction y r θ - algebraMap K F (∑ θ ∈ Θ, r θ / (z - θ))) =
      v.valuation (y - algebraMap K F z) * v.valuation (∑ θ ∈ Θ, simpleFraction y (fun θ => r θ / (z - θ)) θ) := by
  rw [Valuation.map_sub_swap, ← map_mul, map_sum, ← sum_sub_distrib, mul_sum]
  refine congrArg _ (sum_congr rfl fun θ hθ => ?_)
  have := sub_algebraMap_ne_zero hy θ
  have := sub_ne_zero.2 ((algebraMap K F).injective.ne (ne_of_mem_of_not_mem hθ hz).symm)
  simp only [simpleFraction, map_div₀, map_sub]
  field

theorem HasValue.sum (hy : Transcendental K y) (h : HasValue v y z) (hz : z ∉ Θ) (r : K → K) :
    HasValue v (∑ θ ∈ Θ, simpleFraction y r θ) (∑ θ ∈ Θ, r θ / (z - θ)) :=
  (valuation_sum_sub hy hz).trans_lt <| mul_lt_one_of_lt_of_le h <| v.valuation_le_one_iff.2 <|
    sum_mem fun _ hθ => simpleFraction_mem fun h' => hz (h'.unique h ▸ hθ)

def fibreDivisor (y : F) (θ : K) : Divisor K F := principalDivisor K (y - algebraMap K F θ) + (principalDivisor K y)⁻

variable [IsAlgClosed K] [CharZero K] (hy : Transcendental K y)
include hy

theorem HasValue.ord_eq (h : HasValue v y z) : v.ord (y - algebraMap K F z) = canonicalDivisor K y v + 1 := by
  rw [canonicalDivisor_apply_of_ord_ne_zero z ((hasValue_iff_ord hy).1 h).ne', sub_add_cancel]

open Classical in
theorem fibreDivisor_apply : fibreDivisor y θ v = if HasValue v y θ then canonicalDivisor K y v + 1 else 0 := by
  rw [fibreDivisor, Finsupp.add_apply, negPart_principalDivisor_apply, principalDivisor_apply]
  split_ifs with h
  · have := v.ord_nonneg_iff.2 h.mem
    have := h.ord_eq hy
    omega
  rw [hasValue_iff_ord hy] at h
  by_cases hv : y ∈ v.ring
  · have := v.ord_nonneg_iff.2 hv
    have := v.ord_nonneg_iff.2 (sub_mem hv (v.algebraMap_mem θ))
    omega
  · have : v.ord (y - algebraMap K F θ) = v.ord y := by simp only [Place.ord, valuation_sub_of_pole hv]
    omega

variable (hB : ∀ (v : Place K F) z, HasValue v y z → z ∉ B → canonicalDivisor K y v = 0)
include hB

theorem exists_fibre (hθ : θ ∉ B) :
    ∃ s : Finset (Place K F), (∀ v, v ∈ s ↔ HasValue v y θ) ∧ #s = (principalDivisor K y)⁻.degree := by
  have mem (v) : v ∈ (fibreDivisor y θ).support ↔ HasValue v y θ := by
    simp +contextual [fibreDivisor_apply hy, hB v θ, hθ]
  refine ⟨_, mem, .trans (b := (fibreDivisor y θ).degree) ?_ (by simp [fibreDivisor])⟩
  rw [cast_card]
  exact sum_congr rfl fun v hv => by simp [fibreDivisor_apply hy, (mem v).1 hv, hB v θ ((mem v).1 hv) hθ]

theorem card_support_le : (2 * genus K F - 2 + #(principalDivisor K (∏ a ∈ B, (y - algebraMap K F a))).support : ℤ) ≤
    (#B - 1) * (principalDivisor K y)⁻.degree := by
  classical
  have := Divisor.degree_nonneg (D := ∑ a ∈ B, fibreDivisor y a - canonicalDivisor K y - (principalDivisor K y)⁻ -
    ∑ v ∈ (principalDivisor K (∏ a ∈ B, (y - algebraMap K F a))).support, .single v 1) fun v => by
      simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, fibreDivisor_apply hy, negPart_principalDivisor_apply,
        Finsupp.single_apply, sum_ite_eq', Finsupp.mem_support_iff, principalDivisor_apply, Finsupp.zero_apply]
      by_cases hv : y ∈ v.ring
      · obtain ⟨z, (h : HasValue v y z), -⟩ := v.existsUnique_value hv
        have := v.ord_nonneg_iff.2 hv
        simp only [fun a => show HasValue v y a ↔ z = a from ⟨h.unique, (· ▸ h)⟩, sum_ite_eq]
        by_cases hz : z ∈ B
        · rw [ite_eq_left hz]; omega
        have : v.ord (∏ a ∈ B, (y - algebraMap K F a)) = 0 := by
          rw [Place.ord, map_prod, prod_eq_one fun a ha => h.valuation_sub (ne_of_mem_of_not_mem ha hz).symm]; rfl
        rw [ite_eq_right hz, hB v z h hz]; omega
      · have := mt v.ord_nonneg_iff.1 hv
        rw [sum_eq_zero fun a _ => ite_eq_right (mt HasValue.mem hv), canonicalDivisor_apply_of_ord_ne_zero (0 : K)] <;>
          rw [map_zero, sub_zero] <;> omega
  simp [fibreDivisor, degree_canonicalDivisor hy] at this
  linarith

end line

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {T : Trait k} {F : Type} [Field F] [Algebra T.K F]
  [IsFunctionField T.K F] {y : F} {B : Finset T.K} {m : ℕ} (D : Discs T B m) (hy : Transcendental T.K y)

def Discs.function (y : F) : F := ∑ θ ∈ D.centres, simpleFraction y D.radius θ

include hy

section branching
variable (hB : ∀ (v : Place T.K F) z, HasValue v y z → z ∉ B → canonicalDivisor T.K y v = 0) {v : Place T.K F}
include hB

theorem Discs.valuation_function {θ : T.K} (hθ : θ ∈ D.centres) (h : HasValue v y θ) :
    v.valuation (D.function y) = exp 1 := by
  have : v.valuation (simpleFraction y D.radius θ) = exp 1 := by
    rw [simpleFraction, map_div₀, v.isTrivialOn.eq_one _ (D.radius_ne θ hθ),
      v.valuation_eq_exp (sub_algebraMap_ne_zero hy θ), h.ord_eq hy, hB v θ h (D.notMem hθ)]
    simp
  exact (v.valuation.map_eq_of_sub_lt ((v.valuation_le_one_iff.2 (h.sum_sub_mem hθ)).trans_lt (by rw [this]; decide))).trans this

theorem Discs.not_hasValue (hv : D.function y ∈ v.ring) {θ : T.K} (hθ : θ ∈ D.centres) : ¬HasValue v y θ := fun h =>
  (v.valuation_le_one_iff.2 hv).not_gt (by rw [D.valuation_function hy hB hθ h]; decide)

theorem Discs.canonicalDivisor_function (hv : D.function y ∈ v.ring) (big : 1 < T.abs (v.eval (D.function y))) :
    canonicalDivisor T.K (D.function y) v = 0 := by
  by_cases hr : y ∈ v.ring
  · obtain ⟨z, (h : HasValue v y z), -⟩ := v.existsUnique_value hr
    have hz : z ∉ D.centres := fun a => D.not_hasValue hy hB hv a h
    rw [(v.eval_eq_iff hv).2 (h.sum hy hz _)] at big
    obtain ⟨a, b⟩ := D.regular_of_one_lt big
    have unit := (h.sum hy hz fun θ => D.radius θ / (z - θ)).valuation_sub b
    rw [map_zero, sub_zero] at unit
    have : v.ord (D.function y - algebraMap T.K F (∑ θ ∈ D.centres, D.radius θ / (z - θ))) = 1 := by
      rw [Place.ord, Discs.function, valuation_sum_sub hy hz, unit, mul_one, ← Place.ord, h.ord_eq hy, hB v z h a, zero_add]
    rw [canonicalDivisor_apply_of_ord_ne_zero _ (this.trans_ne one_ne_zero), this, sub_self]
  suffices v.eval (D.function y) = 0 by simp [this] at big
  rw [v.eval_eq_iff hv, map_zero, sub_zero]
  refine v.valuation.map_sum_lt one_ne_zero fun θ hθ => ?_
  rw [simpleFraction, map_div₀, v.isTrivialOn.eq_one _ (D.radius_ne θ hθ), valuation_sub_of_pole hr, one_div]
  exact inv_lt_one_of_one_lt₀ (not_le.1 (mt v.valuation_le_one_iff.1 hr))

end branching

section fibres
variable {G E : Type} {n : ℕ} [Group G] [Fintype G] [MulSemiringAction G F] [SMulCommClass G T.K F] [CommRing E]
  [Algebra k E] [IsFunctionRing k E] [MulSemiringAction G E] [SMulCommClass G k E] {N : NormalCover T.K G n F} (Y : Fibres E N)

omit hy in
theorem Fibres.valuation_eq {w i} (h : N.x - Y.generic w ∈ (N.pole i).ring) :
    (N.pole i).valuation (Y.generic w) = exp 1 ∧ (Y.j.pole i).valuation (Y.special w) = exp 1 := by
  rw [← Place.valuation_le_one_iff, Valuation.map_sub_swap] at h
  have a : Y.generic ⟨_, Y.W.coord_mem⟩ = N.x := Fibres.expand_injective N (by simp [Y.expand_generic, N.expand_x])
  have b : Y.special ⟨_, Y.W.coord_mem⟩ = Y.j.x := Y.j.injective (by simp [Y.expand_special, Y.j.expand_x])
  have := Y.valuation_le (w - ⟨_, Y.W.coord_mem⟩) i
  rw [Y.special.map_sub, Y.generic.map_sub, a, b] at this
  exact ⟨(Valuation.map_eq_of_sub_lt _ (h.trans_lt (by rw [N.valuation_pole]; decide))).trans (N.valuation_pole i),
    Point.valuation_eq_of_sub_mem (l := 0) (Y.j.valuation_pole i) (this.trans h)⟩

omit hy in
theorem transcendental_restrict {P : Point k E} {f : E} {l : ℤ} (h : P.valuation f = exp l) (hl : l ≠ 0) :
    Transcendental k (P.component.restrict f) :=
  P.place.transcendental_of_ord_ne_zero (by rw [Place.ord, ← Point.valuation_apply, h]; simpa)

omit hy in
open Polynomial in
theorem Discs.isCritical {θ : T.K} (hθ : θ ∈ D.centres) {w i} (hw : Y.generic w = simpleFraction y D.radius θ)
    (h : N.x - Y.generic w ∈ (N.pole i).ring) : Y.IsCritical (∏ a ∈ B, (y - algebraMap T.K F a)) i (D.critical θ).card := by
  obtain ⟨v₁, v₂⟩ := Y.valuation_eq h
  obtain ⟨q, c, hq, one, ne, p, hp⟩ := D.exists_polynomial hθ
  obtain ⟨s, hs⟩ := exists_inverse k (Y.special w)
  obtain ⟨vs, inv⟩ := hs _ _ v₂
  have spec : T.Specializes (sheet i (N.expand (Y.generic w)⁻¹)) (sheet i (Y.j.expand s)) := by
    convert (Y.specializes w i).inv (((N.isExpansion i).valuation_eq _).trans
      (v₁.trans (((isExpansion_coordinate Y.j i).valuation_eq _).trans v₂).symm)).le
    · exact map_inv₀ ((sheet i).comp (N.expand : F →+* Series G n T.K)) _
    · refine eq_inv_of_mul_eq_one_left (sub_eq_zero.1 ?_).symm
      simpa using (sheet_expand_eq_zero Y.j).2 (Point.restrict_eq_zero (inv 1))
  have reg : s ∈ (Y.j.pole i).stalk 0 := Point.mem_of_le vs.le
  have ds := Point.valuation_derivation Y.j.isNonconstant vs (by decide)
  rw [Y.j.ordDiff_pole] at ds
  refine ⟨c, aeval s (q.map (T.special : T.O →+* k)), ?_, Point.valuation_eq (Point.aeval_mem reg _) ?_, ?_, ?_⟩
  · have : c • ∏ a ∈ B, (y - algebraMap T.K F a) = aeval (Y.generic w)⁻¹ (q.map (algebraMap T.O T.K)) := by
      simp [hq, aeval_comp, hw, simpleFraction, Algebra.smul_def, mul_div_cancel₀, D.radius_ne θ hθ]
    rw [this]
    refine q.induction_on' (fun _ _ a b => by simpa only [Polynomial.map_add, map_add] using a.add b) fun l a => ?_
    simpa only [map_monomial, aeval_monomial, map_mul, map_pow, AlgHom.commutes, sheet_algebraMap, RingHom.coe_coe]
      using (Trait.specializes_C a).mul (spec.pow l)
  · rw [Point.eval_aeval reg, Point.coeff_eq_zero vs.le, one]
    exact one_ne_zero
  · rw [Derivation.map_aeval, smul_eq_mul, map_mul, ← aeval_algHom_apply]
    exact mul_ne_zero (fun e => transcendental_restrict vs (by decide) ⟨_, ne, e⟩)
      fun e => exp_ne_zero (by rw [← ds, Point.valuation_apply, e, map_zero])
  · rw [Derivation.map_aeval, smul_eq_mul, hp, map_mul, aeval_X_pow]
    exact Point.mul_mem (Point.mul_mem (Point.pow_mem vs.le _) (Point.aeval_mem reg p) le_rfl) ds.le

theorem Discs.le_card_part {θ : G × Fin n → T.K} (mem : ∀ i, θ i ∈ D.centres) (val : ∀ i, HasValue (N.pole i) y (θ i))
    {w : T.K → Y.W.ring} (hw : ∀ θ ∈ D.centres, Y.generic (w θ) = simpleFraction y D.radius θ)
    (h : ∀ i, N.x - Y.generic (w (θ i)) ∈ (N.pole i).ring) (c : Component k E) : m ≤ #(c.part (univ.map Y.j.pole)) := by
  obtain ⟨v, hv⟩ := Y.j.isNonconstant.exists_pole c
  obtain ⟨i, hi⟩ := Y.j.exists_pole _ hv
  have tr : Transcendental k (c.restrict (Y.special (w (θ i)))) :=
    transcendental_restrict (P := ⟨c, v⟩) (hi ▸ (Y.valuation_eq (h i)).2) one_ne_zero
  obtain ⟨s, sub, card, hs⟩ := D.many _ (mem i)
  refine card.ge.trans (card_le_card_of_forall_subsingleton (fun z v => ∃ l, Y.j.pole l = ⟨c, v⟩ ∧ θ l = z) (fun z hz => ?_) ?_)
  swap
  · rintro v - _ ⟨-, l, a, rfl⟩ _ ⟨-, l', b, rfl⟩
    rw [Y.j.pole.injective (a.trans b.symm)]
  obtain ⟨α, hα⟩ := exists_eq_div (hs z hz).2.le
  obtain ⟨β, hβ⟩ := exists_eq_div (hs z hz).1
  have ne := D.radius_ne _ (mem i)
  have unit : T.special α ≠ 0 := by rw [Ne, ← T.abs_lt_one_iff, hα, map_div₀, (hs z hz).2]; simp [ne]
  have rel : (algebraMap _ _ α - algebraMap _ _ β * w z) * w (θ i) = w z := Y.generic_injective <| by
    have := sub_algebraMap_ne_zero hy z
    have := sub_algebraMap_ne_zero hy (θ i)
    have := (map_ne_zero (algebraMap T.K F)).2 ne
    simp only [map_mul, map_sub, Y.generic_algebraMap, hα, hβ, hw _ (mem i), hw _ (sub hz), simpleFraction, map_div₀]
    field
  obtain ⟨u, hu⟩ := Place.exists_notMem (k := k) (x := c.restrict (Y.special (w z))) <|
    transcendental_iff_notMem_range.2 fun ⟨t, ht⟩ => by
      have : algebraMap k _ (T.special α - T.special β * t) * c.restrict (Y.special (w (θ i))) = algebraMap k _ t := by
        simpa [ht] using congr(c.restrict (Y.special $rel))
      by_cases e : T.special α - T.special β * t = 0
      · rw [e, map_zero, zero_mul, eq_comm, map_eq_zero] at this
        exact unit (by simpa [this] using e)
      · exact transcendental_iff_notMem_range.1 tr
          ⟨t / (T.special α - T.special β * t), by rw [map_div₀, ← this, mul_div_cancel_left₀ _ ((map_ne_zero _).2 e)]⟩
  replace hu := mt (Point.mem_stalk_zero (P := ⟨c, u⟩)).1 hu
  obtain ⟨l, hl⟩ := Y.j.exists_pole _ (mt (Y.special_mem _) hu)
  refine ⟨u, Component.mem_part.2 (hl ▸ mem_map_of_mem _ (mem_univ l)), l, hl, (val l).unique (by_contra fun e => hu ?_)⟩
  exact hl ▸ (Y.valuation_le _ l).trans ((Place.valuation_le_one_iff _).2 (hw _ (sub hz) ▸ simpleFraction_mem e))

end fibres

omit hy in
variable (T F) in
theorem exists_semistable :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra k E) (_ : IsFunctionRing k E), Nonempty (Model T F E) := by
  classical
  obtain ⟨y, hy, _⟩ := IsFunctionField.exists_transcendental (k := T.K) (F := F)
  obtain ⟨B, two, hB⟩ : ∃ B : Finset T.K, 2 ≤ #B ∧
      ∀ (v : Place T.K F) z, HasValue v y z → z ∉ B → canonicalDivisor T.K y v = 0 := by
    obtain ⟨B, sub, card⟩ := Infinite.exists_superset_card_eq ((canonicalDivisor T.K y).support.image (·.eval y)) _
      (Nat.le_add_right _ 2)
    exact ⟨B, by omega, fun v z h hz => by_contra fun e => hz (sub (mem_image.2 ⟨v, by simpa, (v.eval_eq_iff h.mem).2 h⟩))⟩
  obtain ⟨D⟩ := nonempty_discs T (B := B) (card_pos.1 (by omega)) (2 * genus T.K F + 2)
  choose! s hs card using fun θ hθ => exists_fibre hy hB (D.notMem (θ := θ) hθ)
  let S := D.centres.sigma s
  obtain ⟨G, _, ⟨_⟩⟩ : ∃ (G : Type) (_ : Group G), Nonempty (Unique G) := ⟨Unit, inferInstance, ⟨inferInstance⟩⟩
  have e : G × Fin #S ≃ S := Fintype.equivOfCardEq (by simp)
  have mem (i) := (mem_sigma.1 (e i).2).1
  have val (i) := (hs _ (mem i) _).1 (mem_sigma.1 (e i).2).2
  have pos : 0 < (principalDivisor T.K y)⁻.degree := by
    rw [degree_negPart_principalDivisor hy]; exact_mod_cast Module.finrank_pos
  have total : (#B - 1) * (principalDivisor T.K y)⁻.degree ≤ ∑ i, ((D.critical (e i).1.1).card : ℤ) := by
    rw [e.sum_comp fun p => ((D.critical p.1.1).card : ℤ), sum_coe_sort S fun p => ((D.critical p.1).card : ℤ), sum_sigma]
    simp +contextual only [sum_const, nsmul_eq_mul', card, ← sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by have := D.le_sum_card_critical; omega) pos.le
  obtain ⟨i, -⟩ := nonempty_of_sum_ne_zero ((mul_pos (by omega) pos).trans_le total).ne'
  let _ : MulSemiringAction G F := .compHom F (1 : G →* RingAut F)
  have : SMulCommClass G T.K F := ⟨fun _ _ _ => rfl⟩
  obtain ⟨N, hx, hp⟩ := NormalCover.exists_pole_eq (G := G) (x := D.function y) i.2.pos (fun _ => rfl)
    ⟨fun i => (e i).1.2, fun i l (h : (e i).1.2 = (e l).1.2) =>
      e.injective (Subtype.ext (Sigma.ext ((val i).unique (h ▸ val l)) h.heq))⟩
    (fun γ _ => by rw [Subsingleton.elim γ 1, one_smul, one_mul])
    (fun i => D.valuation_function hy hB (mem i) (val i)) fun v hv => by
      contrapose! hv
      exact sum_mem fun θ hθ => simpleFraction_mem fun h =>
        hv (e.symm ⟨⟨θ, v⟩, mem_sigma.2 ⟨hθ, (hs θ hθ v).2 h⟩⟩) (congrArg (·.1.2) (e.apply_symm_apply _))
  replace val (i) : HasValue (N.pole i) y (e i).1.1 := hp ▸ val i
  obtain ⟨W, hW⟩ := N.exists_model fun v => hx ▸ D.canonicalDivisor_function hy hB
  obtain ⟨Y⟩ := Fibres.nonempty hW
  choose! w hw using fun θ hθ => Y.exists_generic_eq (f := simpleFraction y D.radius θ)
    (fun v hv => simpleFraction_mem (D.not_hasValue hy hB (hx ▸ hv) hθ))
    fun i => D.valuation_le_one (N.gauss_algebraMap i) (show N.gauss i (D.function y) ≤ 1 from hx ▸ (N.gauss_x i).le) hθ
  have h (i) : N.x - Y.generic (w (e i).1.1) ∈ (N.pole i).ring := by
    rw [hx, hw _ (mem i)]; exact (val i).sum_sub_mem (mem i)
  refine ⟨_, _, _, _, Y.nonempty_model (fun i => D.isCritical Y (mem i) (hw _ (mem i)) (h i)) ?_
    (D.le_card_part hy Y mem val hw h)⟩
  have := card_support_le hy hB
  zify
  omega

end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
