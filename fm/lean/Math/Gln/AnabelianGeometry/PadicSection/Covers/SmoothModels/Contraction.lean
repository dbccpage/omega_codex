import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Defs
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.ContractionAlgebra

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open Polynomial
open scoped IntermediateField

namespace Contraction
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {x : F} {v w W : ValuationSubring F}

section Poles
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra A F] [Algebra ℤ_[p] F]
  [IsScalarTower ℤ_[p] A F] {y : A}

variable (p F) in
structure IsChart (y : A) : Prop where
  ne_zero : algebraMap A F y ≠ 0
  finite : Module.Finite ℤ_[p] (A ⧸ Ideal.span {y})
  contains : ∀ W : ValuationSubring F, Contains ℤ_[p] W → algebraMap A F y ∈ W → Contains A W
  bounded : ∀ a : A, ∃ m : ℕ, ∀ W : ValuationSubring F, Contains ℤ_[p] W →
    1 ≤ W.valuation (algebraMap A F y) →
    W.valuation (algebraMap A F a) ≤ W.valuation (algebraMap A F y) ^ m

theorem IsChart.exists_principal_part (h : IsChart p F y) (e : A) :
    ∃ P : ℤ_[p][X], P.Monic ∧ P.natDegree ≠ 0 ∧ ∃ b : A, ∀ W : ValuationSubring F, Contains ℤ_[p] W →
      1 ≤ W.valuation (algebraMap A F y) →
      aeval (algebraMap A F e / algebraMap A F y) P - algebraMap A F b ∈ W := by
  let N : Submodule ℤ_[p] F :=
    { carrier := {f | ∃ b : A, ∀ W : ValuationSubring F, Contains ℤ_[p] W →
        1 ≤ W.valuation (algebraMap A F y) → f - algebraMap A F b ∈ W}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨b, hb⟩ ⟨c, hc⟩ => ⟨b + c, fun W hW hy => by
        rw [map_add, add_sub_add_comm]
        exact add_mem (hb W hW hy) (hc W hW hy)⟩
      smul_mem' := fun c _ ⟨b, hb⟩ => ⟨c • b, fun W hW hy => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← mul_sub]
        exact mul_mem (hW c) (hb W hW hy)⟩ }
  have := h.finite
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := A ⧸ Ideal.span {y})
  obtain ⟨s, rfl⟩ := (Ideal.Quotient.mkₐ_surjective ℤ_[p] _).comp_left s
  choose m hm using fun i => h.bounded (s i)
  let M := Submodule.span ℤ_[p]
    (Set.range fun i : Σ i, Fin (m i) => algebraMap A F (s i.1) / algebraMap A F y ^ i.2.1)
  have hgen (i n) : algebraMap A F (s i) / algebraMap A F y ^ n ∈ N ⊔ M := by
    rcases lt_or_ge n (m i) with hn | hn
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, n, hn⟩, rfl⟩)
    refine Submodule.mem_sup_left ⟨0, fun W hW hy => ?_⟩
    rw [map_zero, sub_zero, ← W.valuation_le_one_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ ((hm i W hW hy).trans (pow_le_pow_right₀ hy hn)) zero_le
  have key (n : ℕ) (a : A) : algebraMap A F a / algebraMap A F y ^ n ∈ N ⊔ M := by
    induction n generalizing a with
    | zero => exact Submodule.mem_sup_left ⟨a, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (hs.ge (Submodule.mem_top (x := Ideal.Quotient.mk _ a)))
      simp only [Function.comp, ← map_smul, ← map_sum] at hc
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hc.symm)
      rw [← eq_sub_iff_add_eq.1 hb, map_add, add_div, map_sum, Finset.sum_div]
      refine add_mem ?_ (sum_mem fun i _ => ?_)
      · rw [map_mul, pow_succ, mul_div_mul_right _ _ h.ne_zero]
        exact ih b
      · rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_div_assoc,
          ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (hgen _ _)
  exact exists_monic_aeval_mem (N := N) (M := M) (Submodule.fg_span (Set.finite_range _))
    fun n => by simpa only [div_pow, map_pow] using key n (e ^ n)

theorem IsChart.exists_function (h : IsChart p F y) (a : A) :
    ∃ t : F, ∀ W : ValuationSubring F, Contains ℤ_[p] W → W.valuation p < 1 →
      (t ∈ W ↔ W.valuation (algebraMap A F y) < 1 → W.valuation (algebraMap A F a) < 1) := by
  have := h.finite
  obtain ⟨e, m, hm, he, r, hr⟩ := exists_idempotent p (Ideal.Quotient.mk (Ideal.span {y}) a)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨c, hc⟩ : y ∣ e * (1 - e) := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 he
  obtain ⟨s, hs⟩ : y ∣ e - a ^ m - p * r := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (by simp [hr])
  obtain ⟨P, hP, h0, b, hb⟩ := h.exists_principal_part e
  refine ⟨aeval (algebraMap A F e / algebraMap A F y) P - algebraMap A F b, fun W hW hpW => ?_⟩
  rcases le_or_gt 1 (W.valuation (algebraMap A F y)) with hy | hy
  · exact iff_of_true (hb W hW hy) fun h => absurd hy h.not_ge
  have hA := h.contains W hW ((W.valuation_le_one_iff _).1 hy.le)
  have hea : W.valuation (algebraMap A F e - algebraMap A F a ^ m) < 1 := by
    rw [← map_pow, ← map_sub, sub_eq_iff_eq_add.1 hs, map_add, map_mul, map_mul, map_natCast]
    exact W.valuation.map_add_lt (valuation_mul_lt_one hy (hA s)) (valuation_mul_lt_one hpW (hA r))
  rw [sub_eq_add_neg, add_mem_cancel_right (neg_mem (hA b)), hW.aeval_mem_iff hP h0, imp_iff_right hy,
    ← pow_lt_one_iff hm, ← map_pow, ← valuation_lt_one_congr hea, ← W.valuation_le_one_iff, map_div₀,
    div_le_one₀ ((Valuation.pos_iff _).2 h.ne_zero)]
  refine ⟨fun h => h.trans_lt hy, fun h => ?_⟩
  have := congrArg (fun a => W.valuation (algebraMap A F a)) hc
  simp only [map_mul, map_sub, map_one, W.valuation.map_one_sub_of_lt h, mul_one] at this
  exact this.trans_le (mul_le_of_le_one_right' (hA.le_one c))

end Poles

theorem dvd_iff_map_eq_zero (P : ℤ_[p][X]) : (p : ℤ_[p][X]) ∣ P ↔ P.map PadicInt.toZMod = 0 := by
  rw [← C_eq_natCast, C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  refine forall_congr' fun i => ?_
  rw [coeff_map, coeff_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem not_isUnit_natCast : ¬ IsUnit (p : ℤ_[p][X]) := by
  simp [isUnit_iff_dvd_one, dvd_iff_map_eq_zero]

theorem exists_monic {P : ℤ_[p][X]} (h : ¬ (p : ℤ_[p][X]) ∣ P) :
    ∃ (Q : ℤ[X]) (r s : ℤ_[p][X]), Q.Monic ∧ Q.map (algebraMap ℤ ℤ_[p]) = p * r + P * s := by
  rw [dvd_iff_map_eq_zero] at h
  obtain ⟨Q, e, -, hQ⟩ := lifts_and_degree_eq_and_monic (f := PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p]))
    (map_surjective _ (ZMod.ringHom_surjective _) _) (monic_mul_leadingCoeff_inv h)
  obtain ⟨c, hc⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (P.map PadicInt.toZMod).leadingCoeff⁻¹
  obtain ⟨r, hr⟩ := (dvd_iff_map_eq_zero (Q.map (algebraMap ℤ ℤ_[p]) - P * C c)).2
    (by rw [Polynomial.map_sub, Polynomial.map_map, e, Polynomial.map_mul, map_C, hc, sub_self])
  exact ⟨Q, r, C c, hQ, sub_eq_iff_eq_add.1 hr⟩

variable [Algebra ℚ_[p] F]

theorem isGauss_iff : IsGauss p x v ↔
    (∀ a : ℚ_[p], algebraMap ℚ_[p] F a ∈ v ↔ ‖a‖ ≤ 1) ∧ x ∈ v ∧ ∃ W ≤ v, x ∉ W :=
  ⟨fun h => ⟨h.1, forall_monic_iff.1 h.2⟩, fun h => ⟨h.1, forall_monic_iff.2 h.2⟩⟩

theorem isGauss_aeval_iff {q : ℤ[X]} (hq : q.Monic) (h0 : q.natDegree ≠ 0) :
    IsGauss p (aeval x q) v ↔ IsGauss p x v := by
  simp only [isGauss_iff, (contains_int _).aeval_mem_iff hq h0]

theorem valuation_self (h : IsGauss p x v) : v.valuation x = 1 := by
  simpa using h.transcendental X monic_X

theorem ne_zero_of_isGauss (h : IsGauss p x v) : x ≠ 0 := fun e => by simpa [e] using valuation_self h

theorem valuation_prime_lt (h : IsGauss p x v) (hW : W ≤ v) : W.valuation p < 1 := by
  refine valuation_lt_one_of_le hW (v.mem_nonunits_iff_or.2 (.inr fun hv => ?_))
  have := (h.padic (p : ℚ_[p])⁻¹).1 (by simpa using hv)
  exact hp.out.one_lt.not_ge (by simpa using this)

variable [Algebra ℤ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F]

theorem contains_padicInt (h : IsGauss p x v) (hW : W ≤ v) : Contains ℤ_[p] W := fun c => by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (c.appr_spec 1)
  rw [sub_eq_iff_eq_add.1 hd, pow_one, map_add, map_mul, map_natCast, map_natCast,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] F]
  exact add_mem ((W.valuation_le_one_iff _).1 (valuation_lt_one_of_le hW
    (valuation_mul_lt_one (valuation_prime_lt h le_rfl) ((h.padic _).2 d.2))).le) (natCast_mem _ _)

theorem aeval_mem (h : IsGauss p x v) (P : ℤ_[p][X]) : aeval x P ∈ v :=
  (contains_padicInt h le_rfl).aeval_mem (isGauss_iff.1 h).2.1 P

theorem valuation_aeval_lt_iff (h : IsGauss p x v) (P : ℤ_[p][X]) :
    v.valuation (aeval x P) < 1 ↔ (p : ℤ_[p][X]) ∣ P := by
  have key (r : ℤ_[p][X]) : v.valuation (aeval x (p * r : ℤ_[p][X])) < 1 := by
    rw [map_mul, map_natCast]
    exact valuation_mul_lt_one (valuation_prime_lt h le_rfl) (aeval_mem h r)
  refine ⟨fun hP => by_contra fun hd => ?_, fun ⟨r, e⟩ => e ▸ key r⟩
  obtain ⟨Q, r, s, hQ, e⟩ := exists_monic hd
  refine (h.transcendental Q hQ).not_lt ?_
  rw [← aeval_map_algebraMap ℤ_[p], e, map_add, map_mul _ P]
  exact v.valuation.map_add_lt (key r) (valuation_mul_lt_one hP (aeval_mem h s))

theorem isGauss_inv (h : IsGauss p x v) : IsGauss p x⁻¹ v := by
  refine ⟨h.padic, fun P hP => ?_⟩
  let _ := invertibleOfNonzero (inv_ne_zero (ne_zero_of_isGauss h))
  rw [aeval_def, ← eval₂_reverse_mul_pow, invOf_eq_inv, inv_inv, map_mul, map_pow, map_inv₀,
    valuation_self h, inv_one, one_pow, mul_one, ← aeval_def, ← aeval_map_algebraMap ℤ_[p]]
  refine ((v.valuation_le_one_iff _).2 (aeval_mem h _)).eq_of_not_lt fun hlt => ?_
  rw [valuation_aeval_lt_iff h, dvd_iff_map_eq_zero] at hlt
  simpa [hP.leadingCoeff] using congrArg (coeff · 0) hlt

variable [CharZero F] [Algebra ℤ_[p][X] F] (hx : ∀ P : ℤ_[p][X], algebraMap _ F P = aeval x P)
include hx

theorem finite_integralClosure [FiniteDimensional ℚ_[p]⟮x⟯ F] (h : IsGauss p x v) :
    Module.Finite ℤ_[p][X] (integralClosure ℤ_[p][X] F) ∧ Algebra.IsAlgebraic ℤ_[p][X] F := by
  have hinj : Function.Injective (algebraMap ℤ_[p][X] F) := by
    refine (injective_iff_map_eq_zero _).2 fun P hP => by_contra fun h0 => ?_
    obtain ⟨n, Q, hQ, rfl⟩ := WfDvdMonoid.max_power_factor' h0 not_isUnit_natCast
    have : aeval x Q = 0 := by simpa [hx, hp.out.ne_zero] using hP
    exact hQ ((valuation_aeval_lt_iff h Q).1 (by simp [this]))
  let _ : Algebra ℤ_[p][X] ℚ_[p]⟮x⟯ := ((algebraMap ℤ_[p][X] F).codRestrict ℚ_[p]⟮x⟯ fun P => by
    rw [hx, ← aeval_map_algebraMap ℚ_[p]]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)).toAlgebra
  have : IsScalarTower ℤ_[p][X] ℚ_[p]⟮x⟯ F := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul ℤ_[p][X] ℚ_[p]⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ e => hinj (congrArg Subtype.val e)
  have hle : ℚ_[p]⟮x⟯.toSubfield ≤ Subfield.closure (algebraMap ℤ_[p][X] F).range := by
    refine IntermediateField.adjoin_le_subfield _ _ ?_
      (Set.singleton_subset_iff.2 (Subfield.subset_closure ⟨X, by simp [hx]⟩))
    rintro _ ⟨c, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective ℤ_[p] c
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact Subfield.div_mem _ (Subfield.subset_closure ⟨C a, by simp [hx]⟩)
      (Subfield.subset_closure ⟨C b, by simp [hx]⟩)
  have : IsFractionRing ℤ_[p][X] ℚ_[p]⟮x⟯ := .of_field _ _ fun z => by
    have := Subfield.mem_closure_iff.1 (hle z.2)
    rw [Subring.closure_eq] at this
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ := this
    exact ⟨a, b, Subtype.ext e.symm⟩
  exact ⟨IsIntegralClosure.finite _ ℚ_[p]⟮x⟯ F _,
    ⟨fun a => (IsFractionRing.isAlgebraic_iff _ ℚ_[p]⟮x⟯ F).2 (.of_finite _ a)⟩⟩

theorem le_of_centre_le [Algebra.IsAlgebraic ℤ_[p][X] F] (hv : IsGauss p x v) (hw : IsGauss p x w)
    (h : ∀ a : integralClosure ℤ_[p][X] F, w.valuation a < 1 → v.valuation a < 1) : v ≤ w := by
  intro f hf
  obtain ⟨P, h0, hP⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℤ_[p][X]) f
  obtain ⟨n, Q, hQ, rfl⟩ := WfDvdMonoid.max_power_factor' h0 (mt isUnit_C.1 not_isUnit_natCast)
  obtain ⟨i, hi⟩ := not_forall.1 (mt (C_dvd_iff_dvd_coeff _ _).2 hQ)
  obtain ⟨s, hs, hsf, h1⟩ := exists_denominator (P := Q) (i := i) hf
    (by simpa [hp.out.ne_zero] using hP) (by rwa [hx, valuation_aeval_lt_iff hv])
  have := isIntegral_iff_forall_mem.1 hsf w fun P => hx P ▸ aeval_mem hw P
  rw [← w.valuation_le_one_iff] at this ⊢
  rw [map_mul] at this
  exact (le_mul_of_one_le_left' (not_lt.1 (mt (h ⟨s, hs⟩) h1.not_gt))).trans this

variable [Module.Finite ℤ_[p][X] (integralClosure ℤ_[p][X] F)]

theorem exists_separating [Algebra.IsAlgebraic ℤ_[p][X] F] (hv : IsGauss p x v) :
    ∃ (q : ℤ[X]) (a : integralClosure ℤ_[p][X] F), q.Monic ∧ q.natDegree ≠ 0 ∧
      v.valuation (aeval x q - a) < 1 ∧ ∀ w, IsGauss p x w → w ≠ v → w.valuation a < 1 := by
  have centre {w : ValuationSubring F} (hw : IsGauss p x w) :
      ∃ Q : Ideal (integralClosure ℤ_[p][X] F), Q.IsPrime ∧ (∀ a, a ∈ Q ↔ w.valuation a < 1) ∧
        ∀ P, algebraMap ℤ_[p][X] _ P ∈ Q ↔ (p : ℤ_[p][X]) ∣ P := by
    obtain ⟨Q, hQ, h⟩ := (Contains.integralClosure fun P => hx P ▸ aeval_mem hw P).exists_centre
    exact ⟨Q, hQ, h, fun P => by
      rw [h, ← IsScalarTower.algebraMap_apply, hx, valuation_aeval_lt_iff hw]⟩
  obtain ⟨Q, _, hQ, hQp⟩ := centre hv
  obtain ⟨a, ha, hsep⟩ := Ideal.exists_not_mem_forall_mem_of_ne_of_liesOver (Q.under ℤ_[p][X]) Q
  obtain ⟨P, hP, haP⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p][X]) a
  obtain ⟨i, hJ, hi⟩ := Ideal.exists_coeff_mem_comap_sdiff_comap_of_root_mem_sdiff
    (f := algebraMap ℤ_[p][X] _) (le_sup_right : Q ≤ Ideal.span {a} ⊔ Q)
    ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self a), ha⟩ (map_monic_ne_zero hP) (haP ▸ Q.zero_mem)
  obtain ⟨q, r, s, hq, e⟩ := exists_monic (mt (hQp _).2 hi)
  have : (X * q).map (algebraMap ℤ ℤ_[p]) ∈ (Ideal.span {a} ⊔ Q).under ℤ_[p][X] := by
    rw [Polynomial.map_mul, e]
    exact Ideal.mul_mem_left _ _
      (add_mem (Ideal.mem_sup_right ((hQp _).2 ⟨r, rfl⟩)) (Ideal.mul_mem_right _ _ hJ))
  obtain ⟨b, c, hc, e⟩ := Ideal.mem_span_singleton_sup.1 (Ideal.mem_comap.1 this)
  refine ⟨X * q, b * a, monic_X.mul hq, by simp [natDegree_X_mul hq.ne_zero], ?_, fun w hw hne => ?_⟩
  · rw [← aeval_map_algebraMap ℤ_[p], ← hx]
    rwa [eq_sub_of_add_eq' e, hQ] at hc
  obtain ⟨Q', h', hQ', hQp'⟩ := centre hw
  refine (hQ' _).1 (Q'.mul_mem_left b
    (hsep Q' h' ?_ ⟨Ideal.ext fun P => (hQp P).trans (hQp' P).symm⟩))
  rintro rfl
  exact hne ((le_of_centre_le hx hw hv fun a h => (hQ' a).1 ((hQ a).2 h)).antisymm
    (le_of_centre_le hx hv hw fun a h => (hQ a).1 ((hQ' a).2 h)))

omit [Algebra ℚ_[p] F] [IsScalarTower ℤ_[p] ℚ_[p] F] [CharZero F] in
theorem isChart [IsScalarTower ℤ_[p] ℤ_[p][X] F] {q : ℤ_[p][X]} (hq : q.Monic) (h0 : q.natDegree ≠ 0)
    (hy : aeval x q ≠ 0) : IsChart p F (algebraMap _ (integralClosure ℤ_[p][X] F) q) := by
  have e : algebraMap _ F (algebraMap _ (integralClosure ℤ_[p][X] F) q) = aeval x q := hx q
  refine ⟨e ▸ hy, ?_, fun W hW h => Contains.integralClosure fun P =>
    hx P ▸ hW.aeval_mem ((hW.aeval_mem_iff hq h0).1 (e ▸ h)) P, fun ⟨a, P, hP, ha⟩ => ?_⟩
  · exact finite_quotient hq
  rw [e]
  refine ⟨(Finset.range P.natDegree).sup fun i => (P.coeff i).natDegree, fun W hW h1 =>
    valuation_root_le hP ha (one_le_pow₀ h1) fun i hi => ?_⟩
  rw [hx]
  exact hW.valuation_aeval_le h1 (hW.le_valuation_aeval hq h0 h1)
    (Finset.le_sup (f := fun i => (P.coeff i).natDegree) (Finset.mem_range.2 hi))

end Contraction

open Contraction in
theorem contractionStep : ContractionStep := by
  intro p _ F _ _ x v _ hv
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  obtain ⟨_, _⟩ : ∃ _ : Algebra ℤ_[p] F, IsScalarTower ℤ_[p] ℚ_[p] F :=
    let _ := ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
    ⟨‹_›, .of_algebraMap_eq' rfl⟩
  obtain ⟨_, hx⟩ : ∃ _ : Algebra ℤ_[p][X] F, ∀ P : ℤ_[p][X], algebraMap _ F P = aeval x P :=
    ⟨(aeval x).toRingHom.toAlgebra, fun _ => rfl⟩
  have : IsScalarTower ℤ_[p] ℤ_[p][X] F := .of_algebraMap_eq fun c => by simp [hx]
  obtain ⟨_, _⟩ := finite_integralClosure hx hv
  obtain ⟨q, a, hq, h0, ha, hsep⟩ := exists_separating hx hv
  have hq' : (q + C 1).Monic :=
    hq.add_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero h0)))
  rw [← natDegree_add_C (a := 1)] at h0
  have hy := (isGauss_aeval_iff hq' h0).2 hv
  have hy0 := ne_zero_of_isGauss hy
  obtain ⟨t, ht⟩ := (isChart hx (hq'.map (algebraMap ℤ ℤ_[p])) (by rwa [hq'.natDegree_map])
    (by rwa [aeval_map_algebraMap])).exists_function a
  replace ht {z : F} {w W : ValuationSubring F} (h : IsGauss p z w) (hW : W ≤ w) :
      t ∈ W ↔ (aeval x (q + C 1))⁻¹ ∉ W → W.valuation a < 1 := by
    rw [ht W (contains_padicInt h hW) (valuation_prime_lt h hW), ← IsScalarTower.algebraMap_apply, hx,
      aeval_map_algebraMap, ← W.mem_nonunits_iff, W.mem_nonunits_iff_or, or_iff_right hy0]
    rfl
  refine ⟨t, fun w => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨hw, htw, W, hW, htW⟩ := isGauss_iff.1 h
    obtain ⟨hyW, haW⟩ := Classical.not_imp.1 (mt (ht h hW).2 htW)
    have haw := mt (valuation_lt_one_of_le hW) haW
    have := isGauss_inv (isGauss_iff.2 ⟨hw, not_not.1 (mt ((ht h le_rfl).1 htw) haw), W, hW, hyW⟩)
    rw [inv_inv, isGauss_aeval_iff hq' h0] at this
    exact not_not.1 (mt (hsep w this) haw)
  · rintro rfl
    obtain ⟨hw, hyw, W, hW, hyW⟩ := isGauss_iff.1 (isGauss_inv hy)
    refine isGauss_iff.2 ⟨hw, (ht hv le_rfl).2 (absurd hyw), W, hW, fun h => ?_⟩
    simpa using W.valuation.map_sub_lt (W.mem_nonunits_iff.1 (W.mem_nonunits_iff_or.2 (.inr hyW)))
      ((valuation_lt_one_congr (valuation_lt_one_of_le hW ha)).2 ((ht hv hW).1 h hyW))

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
