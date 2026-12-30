import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.SidonPencil.IndependentConditionsOnQuadrics

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open IntermediateField WithZero Forms.Rigidity
open MochizukiProPIsomorphism (IsParameter IsCanonicalPencil)

variable {k F : Type} [Field k] [Field F] [Algebra k F]

namespace Pencil

theorem exists_general_vector [Infinite k] {V : Type} [AddCommGroup V] [Module k V] {s : Set (QuadraticForm k V)}
    (hs : s.Finite) : ∃ a, ∀ Q ∈ s, Q a = 0 → Q = 0 := by
  have line (Q : QuadraticForm k V) (a b : V) :
      ∀ᶠ c : k in .cofinite, Q (a + c • b) = 0 → Q a = 0 ∧ Q b = 0 := by
    let f : Polynomial k := .C (Q a) + .C (Q b) * .X ^ 2 + .C (QuadraticMap.polar Q a b) * .X
    by_cases hf : f = 0
    · exact .of_forall fun _ _ => ⟨by simpa [f] using congr(($hf).coeff 0), by simpa [f] using congr(($hf).coeff 2)⟩
    filter_upwards [Polynomial.eventually_cofinite_not_isRoot hf] with c hc e
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.polar_smul_right] at e
    refine (hc ?_).elim
    simp only [f, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, smul_eq_mul] at e ⊢
    linear_combination e
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert Q s _ hs ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ : ∃ b, Q b = 0 → Q = 0 := forall_imp_iff_exists_imp.1 fun h => QuadraticMap.ext h
    obtain ⟨c, hQ, hc⟩ := ((line Q a b).and (hs.eventually_all.2 fun R _ => line R a b)).exists
    exact ⟨a + c • b, Set.forall_mem_insert.2 ⟨fun e => hb (hQ e).2, fun R hR e => ha R hR (hc R hR e).1⟩⟩

theorem exists_algEquiv {Ω M : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field M] (t : Ω) [IsParameter k t]
    (e e' : Ω →+* M) (hc : ∀ c, e' (algebraMap k Ω c) = e (algebraMap k Ω c)) (ht : e' t = e t) :
    ∃ φ : Ω ≃ₐ[k] Ω, ∀ x, e (φ x) = e' x := by
  let := e.toAlgebra
  have : Normal k⟮t⟯ Ω := { toIsAlgebraic := IsParameter.isAlgebraic, splits' _ := IsAlgClosed.splits _ }
  have le : k⟮t⟯ ≤ (e'.eqLocusField e).toIntermediateField hc := adjoin_simple_le_iff.2 ht
  let f : Ω →ₐ[k⟮t⟯] M := ⟨e', fun x => le x.2⟩
  exact ⟨(f.restrictNormal' Ω).restrictScalars k, f.restrictNormal_commutes Ω⟩

variable [IsAlgClosed k] [CharZero k] [IsFunctionField k F] {x b : F}

theorem exists_conjugates {ι : Type} [Nonempty ι] {v : ι → Place k F} {t q : F} (ht : ∀ i, (v i).ord t = 1)
    (sidon : IsSidonFamily fun i => (v i).residue t (q / t ^ 2)) (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower k F Ω] [IsAlgClosure F Ω] : ∃ φ : ι → Ω ≃ₐ[k] Ω,
      (∀ i, φ i (algebraMap F Ω t) = algebraMap F Ω t) ∧ IsSidonFamily fun i => φ i (algebraMap F Ω q) := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  have := IsParameter.of_transcendental ((v o).transcendental_of_ord_ne_zero (ne_zero_of_eq_one (ht o)))
  choose e ec et order using fun i => (v i).exists_expansion (ht i)
  obtain ⟨M, _, _, ⟨m⟩⟩ : ∃ (M : Type) (_ : Field M), IsAlgClosed M ∧ Nonempty (LaurentSeries k →+* M) :=
    ⟨AlgebraicClosure (LaurentSeries k), inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have extend (i : ι) : ∃ E : Ω →+* M, ∀ f, E (algebraMap F Ω f) = m (e i f) :=
    let := (m.comp (e i)).toAlgebra
    ⟨_, (IsAlgClosed.lift : Ω →ₐ[F] M).commutes'⟩
  choose E hE using extend
  choose φ hφ using fun i => exists_algEquiv (k := k) (algebraMap F Ω t) (E o) (E i)
    (fun c => by simp only [IsScalarTower.algebraMap_apply k F Ω, hE, ec]) (by simp only [hE, et])
  refine ⟨φ, fun i => (E o).injective (by simp only [hφ, hE, et]), fun i j l n h => sidon i j l n ?_⟩
  have : e i q + e n q = e j q + e l q := m.injective (by simpa only [map_add, hφ, hE] using congrArg (E o) h)
  simp only [fun i => (v i).residue_eq_coeff (e i) (ec i) (order i), map_div₀, map_pow, et, ← HahnSeries.coeff_add,
    ← add_mul, ← add_div, this]

theorem exists_simple_zeros (hg : 2 ≤ genus k F) : ∃ x b : F, Transcendental k x ∧ b ≠ 0 ∧
    ∀ v : Place k F, canonicalDivisor k x v + v.ord b = 0 ∨ canonicalDivisor k x v + v.ord b = 1 := by
  classical
  obtain ⟨t, r, h⟩ := MochizukiProPIsomorphism.exists_isCanonicalPencil hg
  have := IsParameter.of_transcendental h.1
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((canonicalDivisor k t).support.image (·.eval t))
  have ne := IsParameter.sub_algebraMap_ne_zero t c
  refine ⟨t, _, h.1, mul_ne_zero ne (inv_ne_zero h.2), fun v => ?_⟩
  rw [v.ord_mul ne (inv_ne_zero h.2), v.ord_inv, h.apply_eq]
  obtain pole | finite := lt_or_ge (v.ord t) 0
  · have : v.ord (t - algebraMap k F c) = v.ord t := congrArg (-log ·) <| v.valuation.map_sub_eq_of_lt_left <|
      (v.valuation_le_one_iff.2 (v.algebraMap_mem c)).trans_lt (v.one_lt_valuation_iff.2 pole)
    omega
  have mem := v.ord_nonneg_iff.1 finite
  obtain unit | zero := (v.ord_nonneg_iff.2 (sub_mem mem (v.algebraMap_mem c))).eq_or_lt
  · omega
  have value : v.eval t = c := by rwa [v.eval_eq_iff mem, v.valuation_eq_exp ne, ← exp_zero, exp_lt_exp, neg_lt_zero]
  have := Finsupp.notMem_support_iff.1 fun hv => hc (Finset.mem_image.2 ⟨v, hv, value⟩)
  rw [canonicalDivisor_apply_of_ord_ne_zero c zero.ne'] at this
  omega

variable (x b) in
def residueForm (v : Place k F) : QuadraticForm k (sections (canonicalDivisor k x)) :=
  (v.residue x ∘ₗ .mulRight k b⁻¹).compQuadraticMap (QuadraticMap.sq.comp (Submodule.subtype _))

theorem residueForm_apply_eq_residue_mul_div (v : Place k F) (a : sections (canonicalDivisor k x)) :
    residueForm x b v a = v.residue x (a * a / b) := congrArg (v.residue x) (div_eq_mul_inv _ _).symm

theorem polar_residueForm (v : Place k F) (a a' : sections (canonicalDivisor k x)) :
    QuadraticMap.polar (residueForm x b v) a a' = 2 * v.residue x (a * a' / b) := by
  simp only [QuadraticMap.polar, residueForm_apply_eq_residue_mul_div, two_mul, ← map_sub, ← map_add, Submodule.coe_add]
  exact congrArg _ (by ring)

section
variable {v : Place k F} {f : F} (hb : v.valuation b = exp (canonicalDivisor k x v - 1))
include hb

theorem residue_div_eq_zero (hf : v.valuation f ≤ exp (2 * canonicalDivisor k x v - 1)) :
    v.residue x (f / b) = 0 := v.residue_eq_zero <| by
  rw [map_div₀, hb, div_le_iff₀ exp_pos, ← exp_add]
  exact hf.trans (exp_le_exp.2 (by omega))

theorem residue_div_ne_zero (hx : Transcendental k x) (hf : v.valuation f = exp (2 * canonicalDivisor k x v)) :
    v.residue x (f / b) ≠ 0 := v.residue_ne_zero hx <| by
  rw [map_div₀, hb, hf, ← exp_sub]
  exact congrArg _ (by omega)

theorem residueForm_ne_zero (hg : 1 ≤ genus k F) (hx : Transcendental k x) : residueForm x b v ≠ 0 := fun h => by
  obtain ⟨a, ha, e⟩ := exists_mem_sections_canonicalDivisor hg hx v
  exact residue_div_ne_zero (f := a * a) hb hx (by rw [map_mul, e, two_mul, exp_add])
    ((residueForm_apply_eq_residue_mul_div v ⟨a, ha⟩).symm.trans (DFunLike.congr_fun h _))

end

theorem isSidonFamily_residueForm (hg : 5 ≤ genus k F) (hF : ¬ Density.IsHyperelliptic k F) (hx : Transcendental k x)
    {ι : Type} {v : ι → Place k F} (hv : v.Injective)
    (hb : ∀ i, (v i).valuation b = exp (canonicalDivisor k x (v i) - 1)) : IsSidonFamily fun i => residueForm x b (v i) := by
  intro i j l n h
  by_contra! ne
  obtain ⟨m, hm, hn⟩ : ∃ m ≠ i, n = i ∨ n = m := by
    by_cases e : n = i
    exacts [⟨j, ne.1.symm, .inl e⟩, ⟨n, e, .inr rfl⟩]
  obtain ⟨a, a', unit, zero⟩ := exists_quadric hF hx hg (hv.ne ne.1.symm) (hv.ne ne.2.symm) (hv.ne hm)
  have e := congrArg (fun Q : QuadraticForm k _ => QuadraticMap.polar Q a a') h
  simp only [FunLike.coe_add, QuadraticMap.polar_add, polar_residueForm,
    residue_div_eq_zero (hb j) (zero _ (by simp)), residue_div_eq_zero (hb l) (zero _ (by simp))] at e
  refine residue_div_ne_zero (hb i) hx unit ?_
  obtain rfl | rfl := hn
  · linear_combination e / 4
  · linear_combination e / 2 - residue_div_eq_zero (hb n) (zero _ (by simp))

end Pencil

open Pencil in
theorem hasSidonPencil [IsAlgClosed k] [CharZero k] [IsFunctionField k F] (hg : 7 ≤ genus k F)
    (hF : ¬ Density.IsHyperelliptic k F) : HasSidonPencil k F := by
  obtain ⟨x, b, hx, b0, simple⟩ := exists_simple_zeros (k := k) (F := F) (by omega)
  let ι := Fin (2 * genus k F - 2)
  have o : ι := ⟨0, by omega⟩
  obtain ⟨v, hv, zero, all⟩ : ∃ v : ι → Place k F, v.Injective ∧ (∀ i, canonicalDivisor k x (v i) + (v i).ord b = 1) ∧
      ∀ w, canonicalDivisor k x w + w.ord b = 0 ∨ ∃ i, v i = w := by
    let D := canonicalDivisor k x + principalDivisor k b
    have one (w) (hw : w ∈ D.support) : D w = 1 := (simple w).resolve_left (Finsupp.mem_support_iff.1 hw)
    have card : D.degree = D.support.card := (Finset.sum_congr rfl one).trans (by simp)
    rw [map_add, degree_principalDivisor, degree_canonicalDivisor hx] at card
    let e : ι ≃ D.support := (Finset.equivFinOfCardEq (by omega)).symm
    exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => one _ (e i).2,
      fun w => or_iff_not_imp_left.2 fun hw => ⟨e.symm ⟨w, Finsupp.mem_support_iff.2 hw⟩, by simp⟩⟩
  have hb (i : ι) : (v i).valuation b = exp (canonicalDivisor k x (v i) - 1) :=
    ((v i).valuation_eq_exp b0).trans (congrArg _ (by have := zero i; omega))
  obtain ⟨a, ha, ne, sidon⟩ : ∃ a ∈ sections (canonicalDivisor k x), (∀ i, (v i).residue x (a * a / b) ≠ 0) ∧
      IsSidonFamily fun i => (v i).residue x (a * a / b) := by
    let Q (i : ι) := residueForm x b (v i)
    obtain ⟨a, ha⟩ := exists_general_vector <| (Set.finite_range Q).union <|
      Set.finite_range fun i : (ι × ι) × ι × ι => Q i.1.1 + Q i.1.2 - (Q i.2.1 + Q i.2.2)
    refine ⟨a, a.2, ?_⟩
    simp only [← residueForm_apply_eq_residue_mul_div]
    exact ⟨fun i => mt (ha _ (.inl ⟨i, rfl⟩)) (residueForm_ne_zero (hb i) (by omega) hx), fun i j l n h =>
      isSidonFamily_residueForm (by omega) hF hx hv hb i j l n <| sub_eq_zero.1 <|
        ha _ (.inr ⟨((i, n), j, l), rfl⟩) (by simpa [sub_eq_zero] using h)⟩
  have a0 : a ≠ 0 := fun e => ne o (by simp [e])
  replace ha := (mem_sections.1 ha).resolve_left a0
  have unit (i : ι) : (v i).ord a + canonicalDivisor k x (v i) = 0 := by_contra fun h =>
    ne i <| residue_div_eq_zero (hb i) <| by
      have := ha (v i)
      rw [map_mul, (v i).valuation_eq_exp a0, ← exp_add, exp_le_exp]
      omega
  have ord (w : Place k F) {f : F} (hf : f ≠ 0) : w.ord (f / a) = w.ord f - w.ord a := by
    rw [div_eq_mul_inv, w.ord_mul hf (inv_ne_zero a0), w.ord_inv, sub_eq_add_neg]
  have one (i : ι) : (v i).ord (b / a) = 1 := by linear_combination ord (v i) b0 + zero i - unit i
  have ht := (v o).transcendental_of_ord_ne_zero (ne_zero_of_eq_one (one o))
  have d0 := (derivative_ne_zero_iff hx).2 ht
  have : Nonempty ι := ⟨o⟩
  refine ⟨b / a, _, ⟨ht, div_ne_zero d0 a0, Finsupp.ext fun w => ?_⟩, exists_conjugates one ?_⟩
  · simp only [canonicalDivisor_eq hx ht, Finsupp.add_apply, negPart_principalDivisor_apply, principalDivisor_apply,
      ord w b0, ord w d0]
    obtain h | ⟨i, rfl⟩ := all w
    · have := ha w
      omega
    · have := zero i
      have := unit i
      omega
  · convert sidon using 2 with i
    rw [(v i).residue_eq hx]
    exact congrArg _ (by field_simp)

end MainClauses.AnabelianReciprocity.ProP.Two
