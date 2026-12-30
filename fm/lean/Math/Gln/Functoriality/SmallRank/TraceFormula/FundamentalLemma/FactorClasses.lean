import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisInduction
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.KappaLatticeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FiniteQuotients
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.FractionalIdeals
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.TraceDual
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.PowerBasisFunctional
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl.NormClassesAtFactor
open UnitaryTraceFormula.Fl

section wrap
variable {F : Type} [NormedField F] {K : Type} [CommRing K] [Algebra F K] [FiniteDimensional F K] {q : ℕ} {ϖ a b : F}

theorem exists_eq_norm_or_eq_uniformizer_mul_norm (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) (hK : IsField K) {t : K} (ht0 : t ≠ 0) (hU : IsAlgebraUniformizer F t) {x : K} (hx : x ≠ 0) :
    ∃ w : QuadraticBaseChange₂ a b K, x = QuadraticAlgebra.norm w ∨ x = t * QuadraticAlgebra.norm w := by
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field K := hK.toField
  exact ex_cls hF hQ ht0 hU hx

theorem uniformizer_mul_norm_ne_norm (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) (hK : IsField K)
    (hn : ∀ r : K, r ^ 2 ≠ algebraMap F K a + algebraMap F K b * r)
    {t : K} (ht0 : t ≠ 0) (hti : IsIntegral (oF F) t) (hU : IsAlgebraUniformizer F t) (w w' : QuadraticBaseChange₂ a b K)
    (hw : QuadraticAlgebra.norm w ≠ 0) : t * QuadraticAlgebra.norm w ≠ QuadraticAlgebra.norm w' := by
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field K := hK.toField
  exact no_cls hF hQ hn ht0 hti hU w w' hw
end wrap

section quo
variable {A : Type} [CommRing A] {e : A}

lemma mk_zero (he : e * e = e) {x : A} : Ideal.Quotient.mk (Ideal.span {1 - e}) x = 0 ↔ x * e = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    linear_combination -c * he
  · intro h
    exact ⟨x, by linear_combination -h⟩

lemma mk_e (he : e * e = e) : Ideal.Quotient.mk (Ideal.span {1 - e}) e = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {1 - e})), ← sub_eq_zero, ← map_sub, mk_zero he]
  linear_combination he

lemma isField_quotient_span_one_sub_idempotent (he : e * e = e) (he0 : e ≠ 0) (hf : ∀ x, x * e ≠ 0 → ∃ y, x * y = e) :
    IsField (A ⧸ Ideal.span {1 - e}) := by
  refine ⟨⟨0, 1, fun h => he0 ?_⟩, mul_comm, fun {x} hx => ?_⟩
  · have h1 : Ideal.Quotient.mk (Ideal.span {1 - e}) 1 = 0 := by rw [map_one]; exact h.symm
    have := (mk_zero he).1 h1
    rwa [one_mul] at this
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hf x (fun h => hx ((mk_zero he).2 h))
    exact ⟨Ideal.Quotient.mk _ y, by rw [← map_mul, hy, mk_e he]⟩
end quo

section loc
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {a b : F}

lemma norm_e {e : A} (he : e * e = e) (w : QuadraticBaseChange₂ a b A) :
    QuadraticAlgebra.norm (⟨w.re * e, w.im * e⟩ : QuadraticBaseChange₂ a b A) = QuadraticAlgebra.norm w * e := by
  simp only [QuadraticAlgebra.norm_def]
  linear_combination (w.re * w.re + algebraMap F A b * w.re * w.im - algebraMap F A a * w.im * w.im) * he

lemma norm_quotient_mk (I : Ideal A) (w : QuadraticBaseChange₂ a b A) :
    QuadraticAlgebra.norm (⟨Ideal.Quotient.mk I w.re, Ideal.Quotient.mk I w.im⟩ : QuadraticBaseChange₂ a b (A ⧸ I)) =
      Ideal.Quotient.mk I (QuadraticAlgebra.norm w) := by
  simp only [QuadraticAlgebra.norm_def, map_add, map_sub, map_mul]
  rfl

theorem loc_s {q : ℕ} {ϖ : F} (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) {e z x : A} (he : e * e = e) (hz : z * e = z)
    (hq : z * z - algebraMap F A b * z - algebraMap F A a * e = 0) (hx : x * e = x) :
    ∃ w : QuadraticBaseChange₂ a b A, w.re * e = w.re ∧ w.im * e = w.im ∧ QuadraticAlgebra.norm w = x := by
  haveI := hF.ultra
  haveI := hF.ch
  have hD0 : b ^ 2 + 4 * a ≠ 0 := by
    intro e0
    haveI := hF.proper
    letI : NontriviallyNormedField F :=
      { (inferInstance : NormedField F) with
        non_trivial := ⟨ϖ⁻¹, by
          rw [norm_inv]
          exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
    have h1 := UnitaryTraceFormula.Fl.QuadraticNormArithmetic.norm_discr_eq_one_of_isUnramifiedQuadratic hF hQ
    rw [e0, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨Di, hDi⟩ : ∃ Di : A, Di = algebraMap F A (b ^ 2 + 4 * a)⁻¹ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : A, B = algebraMap F A b := ⟨_, rfl⟩
  obtain ⟨A', hA⟩ : ∃ A' : A, A' = algebraMap F A a := ⟨_, rfl⟩
  have hD : Di * (B ^ 2 + 4 * A') = 1 := by
    have h0 : B ^ 2 + 4 * A' = algebraMap F A (b ^ 2 + 4 * a) := by
      rw [hB, hA, map_add, map_mul, map_pow, map_ofNat (algebraMap F A) 4]
    rw [h0, hDi, ← map_mul, inv_mul_cancel₀ hD0, map_one]
  rw [← hB, ← hA] at hq
  obtain ⟨c, hc⟩ : ∃ c : A, c = 2 * z - B * e := ⟨_, rfl⟩
  have hc2 : c * c = (B ^ 2 + 4 * A') * e := by
    rw [hc]; linear_combination 4 * hq - 4 * B * hz + B ^ 2 * he
  have hce : c * e = c := by
    rw [hc]; linear_combination 2 * hz - B * he
  obtain ⟨t, ht⟩ : ∃ t : A, t = (x - e) * c * Di := ⟨_, rfl⟩
  have hte : t * e = t := by
    rw [ht]; linear_combination (x - e) * Di * hce
  have hsc : t * c = x - e := by
    rw [ht]; linear_combination (x - e) * Di * hc2 + (x - e) * e * hD + hx - he
  obtain ⟨r, hr⟩ : ∃ r : A, r = e - t * (B * e - z) := ⟨_, rfl⟩
  have hre : r * e = r := by
    rw [hr]; linear_combination he - t * B * he + t * hz
  have h1 : r + t * z = x := by
    rw [hr]; rw [hc] at hsc; linear_combination hsc
  have h2 : r + t * (B * e - z) = e := by rw [hr]; ring
  have h3 : (r + t * z) * (r + t * (B * e - z)) = x * e := by rw [h1, h2]
  refine ⟨⟨r, t⟩, hre, hte, ?_⟩
  simp only [QuadraticAlgebra.norm_def]
  rw [← hB, ← hA]
  linear_combination h3 + hx - B * t * hre - B * t * t * hz + t * t * hq + A' * t * hte

variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}

section ns
variable [FiniteDimensional F A] {q : ℕ} {ϖ : F} (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) (D : Dec (F := F) a b e π s)
  (U : IsFactorUniformiserFamily (F := F) e π) (i : Fin k)
include D U

lemma kf : IsField (A ⧸ Ideal.span {1 - e i}) := isField_quotient_span_one_sub_idempotent (D.idem i) (D.ne i) (D.field i)

lemma fdq : FiniteDimensional F (A ⧸ Ideal.span {1 - e i}) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ F (Ideal.span {1 - e i})).toLinearMap Ideal.Quotient.mk_surjective

lemma t0 : Ideal.Quotient.mk (Ideal.span {1 - e i}) (π i) ≠ 0 := by
  intro h
  rw [mk_zero (D.idem i), U.pe i] at h
  obtain ⟨y, hy⟩ := U.pinv i
  rw [h, zero_mul] at hy
  exact D.ne i hy.symm

lemma isIntegral_quotient_mk_one_sub {x : A} (hx : IsIntegral (oF F) x) : IsIntegral (oF F) (Ideal.Quotient.mk (Ideal.span {1 - e i}) x) :=
  hx.map ((Ideal.Quotient.mkₐ F (Ideal.span {1 - e i})).restrictScalars (oF F))

lemma isAlgebraUniformizer_factorQuotient : IsAlgebraUniformizer F (Ideal.Quotient.mk (Ideal.span {1 - e i}) (π i)) := by
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : x * e i ≠ 0 := fun h => hx ((mk_zero (D.idem i)).2 h)
  obtain ⟨n, u, v, hu, hv, huv, h⟩ := U.unif i (x * e i) (by rw [mul_assoc, D.idem]) h1
  have h2 : Ideal.Quotient.mk (Ideal.span {1 - e i}) (x * e i) = Ideal.Quotient.mk _ x := by
    rw [map_mul, mk_e (D.idem i), mul_one]
  refine ⟨n, Ideal.Quotient.mk _ u, Ideal.Quotient.mk _ v, isIntegral_quotient_mk_one_sub D U i hu, isIntegral_quotient_mk_one_sub D U i hv,
    by rw [← map_mul, huv, mk_e (D.idem i)], ?_⟩
  rcases h with h | h
  · left
    rw [← h2, h, map_mul, map_pow]
  · right
    rw [← h2, ← h, map_mul _ _ (π i ^ n), map_pow]

include hF hQ in
theorem loc_ex {x : A} (hx : x * e i ≠ 0) : ∃ w : QuadraticBaseChange₂ a b A, w.re * e i = w.re ∧ w.im * e i = w.im ∧
    (x * e i = QuadraticAlgebra.norm w ∨ x * e i = π i * QuadraticAlgebra.norm w) := by
  haveI := fdq (F := F) D U i
  have he := D.idem i
  obtain ⟨w, hw⟩ := exists_eq_norm_or_eq_uniformizer_mul_norm hF hQ (kf D U i) (t0 D U i) (isAlgebraUniformizer_factorQuotient D U i) (fun h => hx ((mk_zero he).1 h))
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective w.re
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective w.im
  have hw' : w = ⟨Ideal.Quotient.mk _ (⟨r, t⟩ : QuadraticBaseChange₂ a b A).re, Ideal.Quotient.mk _ (⟨r, t⟩ : QuadraticBaseChange₂ a b A).im⟩ := by
    ext
    · exact hr.symm
    · exact ht.symm
  rw [hw', norm_quotient_mk] at hw
  refine ⟨⟨r * e i, t * e i⟩, by simp [mul_assoc, he], by simp [mul_assoc, he], ?_⟩
  rw [norm_e (w := (⟨r, t⟩ : QuadraticBaseChange₂ a b A)) he]
  rcases hw with hw | hw
  · left
    have := (mk_zero he).1 (show Ideal.Quotient.mk _ (x - QuadraticAlgebra.norm (⟨r, t⟩ : QuadraticBaseChange₂ a b A)) = 0 by
      rw [map_sub, hw, sub_self])
    linear_combination this
  · right
    rw [← map_mul] at hw
    have := (mk_zero he).1 (show Ideal.Quotient.mk _ (x - π i * QuadraticAlgebra.norm (⟨r, t⟩ : QuadraticBaseChange₂ a b A)) = 0 by
      rw [map_sub, hw, sub_self])
    linear_combination this

include hF hQ in
theorem loc_no (hi : i ∉ s) (w w' : QuadraticBaseChange₂ a b A) (hw : QuadraticAlgebra.norm w * e i ≠ 0) :
    π i * QuadraticAlgebra.norm w ≠ e i * QuadraticAlgebra.norm w' := by
  haveI := fdq (F := F) D U i
  have he := D.idem i
  intro h
  have hn : ∀ r : A ⧸ Ideal.span {1 - e i}, r ^ 2 ≠ algebraMap F _ a + algebraMap F _ b * r := by
    intro r hr
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h1 : Ideal.Quotient.mk (Ideal.span {1 - e i}) (r ^ 2 - (algebraMap F A a + algebraMap F A b * r)) = 0 := by
      rw [map_sub, map_pow, map_add, map_mul, hr]
      exact sub_eq_zero.2 rfl
    have h2 := (mk_zero he).1 h1
    refine hi ((D.spl i).2 ⟨r * e i, by rw [mul_assoc, he], ?_⟩)
    linear_combination h2 + r ^ 2 * he
  refine uniformizer_mul_norm_ne_norm hF hQ (kf D U i) hn (t0 D U i) (isIntegral_quotient_mk_one_sub D U i (U.isIntegralUniformiser i)) (isAlgebraUniformizer_factorQuotient D U i)
    ⟨Ideal.Quotient.mk _ w.re, Ideal.Quotient.mk _ w.im⟩ ⟨Ideal.Quotient.mk _ w'.re, Ideal.Quotient.mk _ w'.im⟩ ?_ ?_
  · rw [norm_quotient_mk]
    exact fun h0 => hw ((mk_zero he).1 h0)
  · rw [norm_quotient_mk, norm_quotient_mk, ← map_mul, h, map_mul, mk_e he, one_mul]
end ns
end loc
end UnitaryTraceFormula.Fl.NormClassesAtFactor
end
end
section
open Polynomial IsLocalRing
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
noncomputable section
namespace UnitaryTraceFormula.Fl.PowerBasisDecomposition

section
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]

theorem exists_integral_uniformizer {q : ℕ} {ϖ : F} (hF : LF F q ϖ) : ∃ t : K, t ≠ 0 ∧ IsIntegral (oF F) t ∧
    ∀ x : K, x ≠ 0 → ∃ (n : ℕ) (u v : K), IsIntegral (oF F) u ∧ IsIntegral (oF F) v ∧ u * v = 1 ∧
      (x = t ^ n * u ∨ x * t ^ n = u) := by
  have hg := UnitaryTraceFormula.SchwartzProductAlgebras.gd hF
  haveI := hg.dvr
  haveI := UnitaryTraceFormula.IntegralClosureIndex.frac hF
  haveI := UnitaryTraceFormula.QuadraticRootFiniteField.loc (F := F) (A := K)
  obtain ⟨t, e, ht, -, -⟩ := UnitaryTraceFormula.QuadraticRootFiniteField.ef (oF F) F K (UnitaryTraceFormula.IntegralClosureIndex.pi_irr hF)
  haveI : IsPrincipalIdealRing (integralClosure (oF F) K) := UnitaryTraceFormula.IntegralClosureIndex.isPrincipalIdealRing_integralClosure (oF F) F K
  haveI : IsDiscreteValuationRing (integralClosure (oF F) K) := ⟨by
    intro h
    have h1 : t ∈ maximalIdeal (integralClosure (oF F) K) := (IsLocalRing.mem_maximalIdeal _).2 ht.not_isUnit
    rw [h] at h1
    exact ht.ne_zero ((Submodule.mem_bot _).1 h1)⟩
  haveI : IsFractionRing (integralClosure (oF F) K) K :=
    integralClosure.isFractionRing_of_finite_extension F K
  have ht0 : (t : K) ≠ 0 := fun e0 => ht.ne_zero (Subtype.ext e0)
  have key : ∀ z : K, z ≠ 0 → (∃ s : integralClosure (oF F) K, (s : K) = z) →
      ∃ (n : ℕ) (u : (integralClosure (oF F) K)ˣ), z = (t : K) ^ n * ((u : integralClosure (oF F) K) : K) := by
    rintro z hz ⟨s, rfl⟩
    have hs0 : s ≠ 0 := fun e0 => hz (by rw [e0]; rfl)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0 ht
    refine ⟨n, u, ?_⟩
    have := congrArg (Subtype.val) hu
    simpa [mul_comm] using this
  refine ⟨t, ht0, t.2, fun x hx => ?_⟩
  have hU : ∀ u : (integralClosure (oF F) K)ˣ, ((u : integralClosure (oF F) K) : K) *
      (((u⁻¹ : (integralClosure (oF F) K)ˣ) : integralClosure (oF F) K) : K) = 1 := fun u => by
    rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
  rcases ValuationRing.isInteger_or_isInteger (integralClosure (oF F) K) x with h | h
  · obtain ⟨s, hs⟩ := h
    obtain ⟨n, u, hu⟩ := key x hx ⟨s, hs⟩
    exact ⟨n, _, _, (u : integralClosure (oF F) K).2, ((u⁻¹ : (integralClosure (oF F) K)ˣ) : integralClosure (oF F) K).2,
      hU u, Or.inl hu⟩
  · obtain ⟨s, hs⟩ := h
    obtain ⟨n, u, hu⟩ := key x⁻¹ (inv_ne_zero hx) ⟨s, hs⟩
    refine ⟨n, _, _, ((u⁻¹ : (integralClosure (oF F) K)ˣ) : integralClosure (oF F) K).2,
      (u : integralClosure (oF F) K).2, ?_, Or.inr ?_⟩
    · rw [mul_comm]; exact hU u
    · have h1 : x * ((t : K) ^ n * ((u : integralClosure (oF F) K) : K)) = 1 := by
        rw [← hu]; exact mul_inv_cancel₀ hx
      calc x * (t : K) ^ n = x * (t : K) ^ n * (((u : integralClosure (oF F) K) : K) *
            (((u⁻¹ : (integralClosure (oF F) K)ˣ) : integralClosure (oF F) K) : K)) := by rw [hU, mul_one]
        _ = (x * ((t : K) ^ n * ((u : integralClosure (oF F) K) : K))) *
            (((u⁻¹ : (integralClosure (oF F) K)ˣ) : integralClosure (oF F) K) : K) := by ring
        _ = _ := by rw [h1, one_mul]
end

theorem exists_integral_uniformizer_of_isField {F : Type} [NormedField F] {q : ℕ} {ϖ : F} (hF : LF F q ϖ) {K : Type} [CommRing K] [Algebra F K]
    [FiniteDimensional F K] (hK : IsField K) : ∃ t : K, t ≠ 0 ∧ IsIntegral (oF F) t ∧
    ∀ x : K, x ≠ 0 → ∃ (n : ℕ) (u v : K), IsIntegral (oF F) u ∧ IsIntegral (oF F) v ∧ u * v = 1 ∧
      (x = t ^ n * u ∨ x * t ^ n = u) := by
  haveI := hF.ultra
  haveI := hF.ch
  haveI := hF.proper
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨ϖ⁻¹, by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hF.ne)).2 hF.lt⟩ }
  letI : Field K := hK.toField
  exact exists_integral_uniformizer hF

section
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {ι : Type} [Fintype ι]
  {K : ι → Type} [∀ i, CommRing (K i)] (E : A ≃+* ∀ i, K i)

def sg (i : ι) (x : K i) : A := E.symm (Pi.single i x)

lemma equiv_singleLift (i : ι) (x : K i) : E (sg E i x) = Pi.single i x := by simp [sg]

lemma equiv_singleLift_self (i : ι) (x : K i) : E (sg E i x) i = x := by rw [equiv_singleLift]; simp

lemma singleLift_zero (i : ι) : sg E i (0 : K i) = 0 := by simp [sg]

lemma mul_singleLift (y : A) (i : ι) (x : K i) : y * sg E i x = sg E i (E y i * x) := by
  apply E.injective
  rw [map_mul, equiv_singleLift, equiv_singleLift]
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

lemma singleLift_mul_singleLift (i : ι) (x y : K i) : sg E i x * sg E i y = sg E i (x * y) := by
  rw [mul_singleLift, equiv_singleLift_self]

lemma sg_mul_sg_eq_zero_of_ne {i j : ι} (h : i ≠ j) (x : K i) (y : K j) : sg E i x * sg E j y = 0 := by
  rw [mul_singleLift, equiv_singleLift, Pi.single_eq_of_ne h.symm, zero_mul, singleLift_zero]

lemma eq_singleLift_of_mul_eq (x : A) (i : ι) (h : x * sg E i 1 = x) : x = sg E i (E x i) := by
  calc x = x * sg E i 1 := h.symm
    _ = sg E i (E x i) := by rw [mul_singleLift, mul_one]

lemma sum_singleLift_one : ∑ i, sg E i (1 : K i) = 1 := by
  apply E.injective
  rw [map_sum, map_one]
  simp only [equiv_singleLift]
  exact Finset.univ_sum_single _

lemma isIntegral_singleLift [∀ i, Algebra (oF F) (K i)]
    (hE : ∀ i (r : oF F), E (algebraMap (oF F) A r) i = algebraMap (oF F) (K i) r) (i : ι) {t : K i}
    (ht : IsIntegral (oF F) t) : IsIntegral (oF F) (sg E i t) := by
  obtain ⟨p, hp, h0⟩ := ht
  refine ⟨X * p, monic_X.mul hp, ?_⟩
  rw [eval₂_mul, eval₂_X, mul_comm, mul_singleLift]
  let g : A →+* K i := (Pi.evalRingHom K i).comp E.toRingHom
  have h1 : g.comp (algebraMap (oF F) A) = algebraMap (oF F) (K i) := RingHom.ext (hE i)
  have h2 : E (eval₂ (algebraMap (oF F) A) (sg E i t) p) i = 0 := by
    have := hom_eval₂ p (algebraMap (oF F) A) g (sg E i t)
    rw [h1] at this
    have h3 : g (sg E i t) = t := equiv_singleLift_self E i t
    rw [h3, h0] at this
    exact this
  rw [h2, zero_mul, singleLift_zero]

theorem dec_of [∀ i, Algebra (oF F) (K i)]
    (hE : ∀ i (r : oF F), E (algebraMap (oF F) A r) i = algebraMap (oF F) (K i) r)
    {k : ℕ} (σ : Fin k ≃ ι) (hf : ∀ i, IsField (K i)) (t : ∀ i, K i) (ht0 : ∀ i, t i ≠ 0)
    (hti : ∀ i, IsIntegral (oF F) (t i))
    (hU : ∀ i, ∀ x : K i, x ≠ 0 → ∃ (n : ℕ) (u v : K i), IsIntegral (oF F) u ∧ IsIntegral (oF F) v ∧ u * v = 1 ∧
      (x = t i ^ n * u ∨ x * t i ^ n = u)) (a b : F) :
    Dec (F := F) a b (fun j => sg E (σ j) (1 : K (σ j))) (fun j => sg E (σ j) (t (σ j)))
      (Finset.univ.filter fun j => ∃ z : A, z * sg E (σ j) (1 : K (σ j)) = z ∧
        z * z - algebraMap F A b * z - algebraMap F A a * sg E (σ j) (1 : K (σ j)) = 0) := by
  refine ⟨fun j => ?_, fun i j h => ?_, ?_, fun j => ?_, fun j x hx => ?_, fun j => by simp, fun j _ => ?_,
    fun j _ => isIntegral_singleLift E hE _ (hti _), fun j _ => ?_, fun j _ x hx hne => ?_⟩
  · rw [singleLift_mul_singleLift, mul_one]
  · exact sg_mul_sg_eq_zero_of_ne E (fun e => h (σ.injective e)) _ _
  · rw [Equiv.sum_comp σ (fun i => sg E i (1 : K i))]
    exact sum_singleLift_one E
  · intro h
    have h1 := equiv_singleLift_self E (σ j) (1 : K (σ j))
    rw [h, map_zero] at h1
    exact (hf (σ j)).nontrivial.exists_pair_ne.elim fun p hp => hp.elim fun q hq => hq (by
      have h2 : ∀ z : K (σ j), z = 0 := fun z => by
        have := congrArg (· * z) h1
        simpa using this.symm
      rw [h2 p, h2 q])
  · have h0 : E x (σ j) ≠ 0 := fun e => hx (by rw [mul_singleLift, e, zero_mul, singleLift_zero])
    obtain ⟨y, hy⟩ := (hf (σ j)).mul_inv_cancel h0
    exact ⟨sg E (σ j) y, by rw [mul_singleLift, hy]⟩
  · rw [singleLift_mul_singleLift, mul_one]
  · obtain ⟨y, hy⟩ := (hf (σ j)).mul_inv_cancel (ht0 (σ j))
    exact ⟨sg E (σ j) y, by rw [singleLift_mul_singleLift, hy]⟩
  · have hxs := eq_singleLift_of_mul_eq E x (σ j) hx
    have h0 : E x (σ j) ≠ 0 := fun e => hne (by rw [hxs, e, singleLift_zero])
    obtain ⟨n, u, v, hu, hv, huv, h⟩ := hU (σ j) _ h0
    refine ⟨n, sg E (σ j) u, sg E (σ j) v, isIntegral_singleLift E hE _ hu, isIntegral_singleLift E hE _ hv, by rw [singleLift_mul_singleLift, huv], ?_⟩
    have hp : E (sg E (σ j) (t (σ j)) ^ n) (σ j) = t (σ j) ^ n := by
      rw [map_pow, Pi.pow_apply, equiv_singleLift_self]
    rcases h with h | h
    · left
      rw [mul_singleLift, hp, ← h]
      exact hxs
    · right
      have h3 := mul_singleLift E (sg E (σ j) (t (σ j)) ^ n) (σ j) (E x (σ j))
      rw [← hxs, hp, mul_comm (t (σ j) ^ n), h] at h3
      rw [mul_comm]
      exact h3
end

end UnitaryTraceFormula.Fl.PowerBasisDecomposition
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl
namespace NormClassesAtFactor

section
variable {F : Type} [NormedField F] {A : Type} [CommRing A] [Algebra F A] {a b : F} {k : ℕ} {e π : Fin k → A}
  {s : Finset (Fin k)}

lemma fac_ne (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) {i j : Fin k} (h : j ≠ i) :
    (π j + (1 - e j)) * e i = e i := by
  have h1 : π j * e i = 0 := by rw [← U.pe j, mul_assoc, D.orth j i h, mul_zero]
  have h2 := D.orth j i h
  linear_combination h1 - h2

lemma fac_eq (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) (i : Fin k) : (π i + (1 - e i)) * e i = π i := by
  linear_combination U.pe i - D.idem i

lemma sh_out (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) {i : Fin k} {p : Finset (Fin k)} (h : i ∉ p) :
    sh e π p 1 * e i = e i := by
  simp only [sh, one_mul]
  induction p using Finset.induction_on with
  | empty => simp
  | insert j p hj ih =>
    rw [Finset.prod_insert hj, mul_assoc, ih (fun m => h (Finset.mem_insert_of_mem m))]
    exact fac_ne D U fun e0 => h (e0 ▸ Finset.mem_insert_self _ _)

lemma sh_in (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) {i : Fin k} {p : Finset (Fin k)} (h : i ∈ p) :
    sh e π p 1 * e i = π i := by
  have h1 := sh_out D U (Finset.notMem_erase i p)
  simp only [sh, one_mul] at h1 ⊢
  rw [← Finset.mul_prod_erase p _ h, mul_assoc, h1, fac_eq D U]

lemma sub_of [FiniteDimensional F A] {q : ℕ} {ϖ : F} (hF : LF F q ϖ) (hQ : IsUnramifiedQuadratic F a b) (D : Dec (F := F) a b e π s)
    (U : IsFactorUniformiserFamily (F := F) e π) {p p' : Finset (Fin k)} (hp : p ⊆ Finset.univ \ s) (w w' : (QuadraticBaseChange₂ a b A)ˣ)
    (h : sh e π p 1 * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) = sh e π p' 1 * QuadraticAlgebra.norm (w' : QuadraticBaseChange₂ a b A)) :
    p ⊆ p' := by
  intro i hi
  by_contra hi'
  have his : i ∉ s := (Finset.mem_sdiff.1 (hp hi)).2
  have h1 : sh e π p 1 * QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A) * e i =
      sh e π p' 1 * QuadraticAlgebra.norm (w' : QuadraticBaseChange₂ a b A) * e i := by rw [h]
  rw [mul_right_comm, sh_in D U hi, mul_right_comm (sh e π p' 1), sh_out D U hi'] at h1
  have hu : IsUnit (QuadraticAlgebra.norm (w : QuadraticBaseChange₂ a b A)) := w.isUnit.map QuadraticAlgebra.norm
  refine loc_no hF hQ D U i his w w' (fun h0 => D.ne i ?_) h1
  exact (hu.mul_right_eq_zero).1 h0
end
end NormClassesAtFactor

theorem uniformiserDecomposition_holds : UniformiserDecomposition := by
  intro F _ q ϖ a b A _ _ hF hQ hfd hred
  haveI : IsArtinianRing A := IsArtinianRing.of_finite F A
  haveI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let E : A ≃+* ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal := (IsArtinianRing.equivPi A).toRingEquiv
  have hf : ∀ m : MaximalSpectrum A, IsField (A ⧸ m.asIdeal) := fun m =>
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 m.isMaximal
  haveI : ∀ m : MaximalSpectrum A, FiniteDimensional F (A ⧸ m.asIdeal) := fun m =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F m.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  choose t ht0 hti hU using fun m : MaximalSpectrum A => PowerBasisDecomposition.exists_integral_uniformizer_of_isField hF (hf m)
  have D := PowerBasisDecomposition.dec_of E (fun m r => rfl) (Fintype.equivFin _).symm hf t ht0 hti hU a b
  have D0 := PowerBasisDecomposition.dec_of E (fun m r => rfl) (Fintype.equivFin (MaximalSpectrum A)).symm hf t ht0 hti hU 0 0
  have hall : ∀ j, j ∈ Finset.univ.filter fun j : Fin (Fintype.card (MaximalSpectrum A)) =>
      ∃ z : A, z * PowerBasisDecomposition.sg E ((Fintype.equivFin _).symm j) (1 : A ⧸ ((Fintype.equivFin _).symm j).asIdeal) = z ∧
        z * z - algebraMap F A 0 * z - algebraMap F A 0 * PowerBasisDecomposition.sg E ((Fintype.equivFin _).symm j)
          (1 : A ⧸ ((Fintype.equivFin _).symm j).asIdeal) = 0 := fun j => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, by simp⟩
  exact ⟨_, _, _, _, D, ⟨fun i => D0.pe i (hall i), fun i => D0.isIntegralOfMem i (hall i), fun i => D0.pinv i (hall i),
    fun i => D0.unif i (hall i)⟩⟩

theorem cls : NormClassRepresentatives := by
  intro F _ q ϖ a b A _ _ hF hQ hfd hred k e π s D U h
  have hh : ∀ i, (h : A) * e i ≠ 0 := fun i h0 => D.ne i ((h.isUnit.mul_right_eq_zero).1 h0)
  have hloc : ∀ i, ∃ w : QuadraticBaseChange₂ a b A, w.re * e i = w.re ∧ w.im * e i = w.im ∧
      ((h : A) * e i = QuadraticAlgebra.norm w ∨ (i ∉ s ∧ (h : A) * e i = π i * QuadraticAlgebra.norm w)) := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨z, hz, hq⟩ := (D.spl i).1 hi
      obtain ⟨w, h1, h2, h3⟩ := NormClassesAtFactor.loc_s hF hQ (D.idem i) hz hq (x := (h : A) * e i) (by rw [mul_assoc, D.idem])
      exact ⟨w, h1, h2, Or.inl h3.symm⟩
    · obtain ⟨w, h1, h2, h3⟩ := NormClassesAtFactor.loc_ex hF hQ D U i (hh i)
      exact ⟨w, h1, h2, h3.imp id fun e0 => ⟨hi, e0⟩⟩
  choose v hv1 hv2 hv3 using hloc
  obtain ⟨p, hp⟩ : ∃ p : Finset (Fin k), p = Finset.univ.filter fun i => (h : A) * e i ≠ QuadraticAlgebra.norm (v i) := ⟨_, rfl⟩
  have hps : p ⊆ Finset.univ \ s := fun i hi => by
    rw [hp, Finset.mem_filter] at hi
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ((hv3 i).resolve_left hi.2).1⟩
  obtain ⟨W, hW⟩ : ∃ W : QuadraticBaseChange₂ a b A, W = ⟨∑ i, (v i).re, ∑ i, (v i).im⟩ := ⟨_, rfl⟩
  have hre : ∀ i, W.re * e i = (v i).re := fun i => by
    rw [hW]
    show (∑ j, (v j).re) * e i = _
    rw [Finset.sum_mul, Finset.sum_eq_single i, hv1]
    · intro j _ hj
      rw [← hv1 j, mul_assoc, D.orth j i hj, mul_zero]
    · simp
  have him : ∀ i, W.im * e i = (v i).im := fun i => by
    rw [hW]
    show (∑ j, (v j).im) * e i = _
    rw [Finset.sum_mul, Finset.sum_eq_single i, hv2]
    · intro j _ hj
      rw [← hv2 j, mul_assoc, D.orth j i hj, mul_zero]
    · simp
  have hN : ∀ i, QuadraticAlgebra.norm W * e i = QuadraticAlgebra.norm (v i) := fun i => by
    rw [← NormClassesAtFactor.norm_e (D.idem i), hre, him]
  have hpt : ∀ i, (h : A) * e i = sh e π p 1 * QuadraticAlgebra.norm W * e i := fun i => by
    have hNe : QuadraticAlgebra.norm (v i) * e i = QuadraticAlgebra.norm (v i) := by
      rw [← hN, mul_assoc, D.idem]
    have key : sh e π p 1 * QuadraticAlgebra.norm (v i) = sh e π p 1 * e i * QuadraticAlgebra.norm (v i) := by
      linear_combination (-(sh e π p 1)) * hNe
    rw [mul_assoc, hN, key]
    by_cases hi : i ∈ p
    · have h1 := hi
      rw [hp, Finset.mem_filter] at h1
      rw [((hv3 i).resolve_left h1.2).2, NormClassesAtFactor.sh_in D U hi]
    · have h1 : (h : A) * e i = QuadraticAlgebra.norm (v i) := by
        by_contra hc
        exact hi (by rw [hp, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩)
      rw [h1, NormClassesAtFactor.sh_out D U hi, mul_comm, hNe]
  have hprod : (h : A) = sh e π p 1 * QuadraticAlgebra.norm W := by
    calc (h : A) = (h : A) * ∑ i, e i := by rw [D.one, mul_one]
      _ = (sh e π p 1 * QuadraticAlgebra.norm W) * ∑ i, e i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hpt i
      _ = _ := by rw [D.one, mul_one]
  have hWu : IsUnit W := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
    exact isUnit_of_mul_isUnit_right (hprod ▸ h.isUnit)
  obtain ⟨w, rfl⟩ := hWu
  refine ⟨p, ⟨hps, w, hprod⟩, ?_⟩
  rintro p' ⟨hp', w', h'⟩
  exact Finset.Subset.antisymm (NormClassesAtFactor.sub_of hF hQ D U hp' w' w (h'.symm.trans hprod))
    (NormClassesAtFactor.sub_of hF hQ D U hps w w' (hprod.symm.trans h'))
end UnitaryTraceFormula.Fl
end
end
section
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.AlternatingSubsetSums
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}
variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}

theorem alt0 (p : Finset (Fin k) → Prop) (i : Fin k) (h : ∀ U, i ∉ U → (p U ↔ p (insert i U))) :
    ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℤ) ^ U.card * (if p U then 1 else 0) = 0 := by
  have e1 : (Finset.univ : Finset (Fin k)) = insert i (Finset.univ.erase i) := by simp
  rw [e1, Finset.sum_powerset_insert (Finset.notMem_erase i _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun U hU => ?_
  have hi : i ∉ U := fun m => Finset.notMem_erase i _ (Finset.mem_powerset.1 hU m)
  rw [Finset.card_insert_of_notMem hi, pow_succ]
  by_cases hp : p U
  · simp [hp, (h U hi).1 hp]
  · have hn : ¬ p (insert i U) := fun m => hp ((h U hi).2 m)
    simp [hp, hn]

theorem alt_sub {G : Type} [AddCommGroup G] [Module (oF F) G] (S : Submodule (oF F) G) (f : Finset (Fin k) → G) (i : Fin k)
    (d : G) (hd : d ∈ S) (h : ∀ U, i ∉ U → f (insert i U) = f U + d) :
    ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℤ) ^ U.card * (if f U ∈ S then 1 else 0) = 0 :=
  alt0 _ i fun U hU => by rw [h U hU, Submodule.add_mem_iff_left S hd]

theorem sh_ins_of_Dec (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) {i : Fin k} {V : Finset (Fin k)} (h : i ∉ V) (c : A) :
    sh e π (insert i V) c = sh e π V c + c * (π i - e i) := by
  have h1 := UnitaryTraceFormula.Fl.NormClassesAtFactor.sh_out D U h
  have h2 := U.pe i
  have h3 := D.idem i
  simp only [sh, one_mul] at h1 ⊢
  rw [Finset.prod_insert h]
  linear_combination c * (π i - e i) * h1 + (c - c * ∏ j ∈ V, (π j + (1 - e j))) * h2 +
    (c * (∏ j ∈ V, (π j + (1 - e j))) - c) * h3

theorem int_F (hF : LF F q ϖ) {c : F} (h : IsIntegral (oF F) c) : ‖c‖ ≤ 1 := by
  haveI := integers_isDiscreteValuationRing₄ hF
  haveI := frac hF
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]; exact (mem_integers_iff_norm_le_one₁₈ hF).1 y.2

theorem int_idem {x : A} (h : x * x = x) : IsIntegral (oF F) x := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub (by simp)
  · simp [pow_two, h]

theorem int_smul (hF : LF F q ϖ) {c : F} (hc : ‖c‖ ≤ 1) {x : A} (h : IsIntegral (oF F) x) : IsIntegral (oF F) (c • x) := by
  have : c • x = ((⟨c, (mem_integers_iff_norm_le_one₁₈ hF).2 hc⟩ : oF F)) • x := rfl
  rw [this]; exact h.smul _

theorem idem_bd (hF : LF F q ϖ) {c : F} {x : A} (hx : x * x = x) (h0 : x ≠ 0) (h : IsIntegral (oF F) (c • x)) : ‖c‖ ≤ 1 := by
  set I := Ideal.span {1 - x} with hI
  have h1 : Ideal.Quotient.mk I x = 1 := UnitaryTraceFormula.Fl.NormClassesAtFactor.mk_e hx
  haveI : Nontrivial (A ⧸ I) := by
    refine ⟨⟨1, 0, fun e0 => h0 ?_⟩⟩
    have h2 : Ideal.Quotient.mk I x = 0 := h1.trans e0
    have := (UnitaryTraceFormula.Fl.NormClassesAtFactor.mk_zero hx).1 h2
    rwa [hx] at this
  have h3 := h.map ((Ideal.Quotient.mkₐ F I).restrictScalars (oF F))
  have h4 : (Ideal.Quotient.mkₐ F I).restrictScalars (oF F) (c • x) = algebraMap F (A ⧸ I) c := by
    rw [AlgHom.restrictScalars_apply, map_smul, Ideal.Quotient.mkₐ_eq_mk, h1, Algebra.algebraMap_eq_smul_one]
  rw [h4] at h3
  exact int_F hF ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F (A ⧸ I)).injective).1 h3)

theorem cond (hF : LF F q ϖ) (hadj : Algebra.adjoin F {X} = ⊤) (hint : IsIntegral (oF F) X) [FiniteDimensional F A] [IsReduced A] :
    ∃ D : ℕ, ∀ y : A, IsIntegral (oF F) y → ϖ ^ D • y ∈ MonogenicOrder (F := F) X := by
  obtain ⟨c, hc⟩ := bdd hF (isLattice_monogenicOrder hF hadj hint) (isLattice_integralClosureLattice (E := A) hF).1
  exact ⟨c, fun y hy => hc y (mem_integralClosureLattice.2 hy)⟩

theorem monogenicOrder_bounded (hF : LF F q ϖ) (hR : (MonogenicOrder (F := F) X).FG) (lam : A →ₗ[F] F) :
    ∃ E : ℕ, ∀ r ∈ MonogenicOrder (F := F) X, ‖lam (ϖ ^ E • r)‖ ≤ 1 := by
  haveI := hF.ultra
  obtain ⟨S, hS⟩ := hR
  obtain ⟨N, hN⟩ := UnitaryTraceFormula.Fl.LatticeVolumeRatio.exists_pow (ι := S) hF (fun x => lam x)
  refine ⟨N, fun r hr => ?_⟩
  rw [← hS] at hr
  induction hr using Submodule.span_induction with
  | mem x hx => simpa [map_smul] using hN ⟨x, hx⟩
  | zero => simp
  | add x y _ _ h1 h2 =>
    rw [smul_add, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  | smul c y _ h1 =>
    have : ϖ ^ N • c • y = (c : F) • ϖ ^ N • y := by
      rw [smul_comm]; rfl
    rw [this, map_smul, smul_eq_mul, norm_mul]
    exact mul_le_one₀ ((mem_integers_iff_norm_le_one₁₈ hF).1 c.2) (norm_nonneg _) h1

theorem unif_pi (hF : LF F q ϖ) (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) (i : Fin k) :
    ∃ (m : ℕ) (u v : A), IsIntegral (oF F) u ∧ IsIntegral (oF F) v ∧ u * v = e i ∧ ϖ • e i = π i ^ m * u := by
  have hx0 : ϖ • e i ≠ 0 := smul_ne_zero hF.ne (D.ne i)
  obtain ⟨n, u, v, hu, hv, huv, h | h⟩ := U.unif i (ϖ • e i) (by rw [smul_mul_assoc, D.idem]) hx0
  · exact ⟨n, u, v, hu, hv, huv, h⟩
  · exfalso
    have hw : IsIntegral (oF F) (e i * π i ^ n * v) :=
      ((int_idem (D.idem i)).mul ((U.isIntegralUniformiser i).pow n)).mul hv
    have h2 : ϖ • (e i * π i ^ n * v) = e i := by
      rw [← smul_mul_assoc, ← smul_mul_assoc, h, huv]
    have h3 : ϖ⁻¹ • e i = e i * π i ^ n * v := by
      rw [← h2, smul_smul, inv_mul_cancel₀ hF.ne, one_smul, h2]
    have h4 := idem_bd hF (D.idem i) (D.ne i) (h3 ▸ hw)
    rw [norm_inv] at h4
    have h5 := one_lt_inv₀ (norm_pos_iff.2 hF.ne) |>.2 hF.lt
    linarith

end UnitaryTraceFormula.AlternatingSubsetSums
end
end
section
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.AlternatingSubsetSums
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}
variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}

theorem comp_int (hF : LF F q ϖ) {D0 : ℕ} (hD0 : ∀ y : A, IsIntegral (oF F) y → ϖ ^ D0 • y ∈ MonogenicOrder (F := F) X)
    (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) (i : Fin k) {Q : Submodule (oF F) A} (hX : ∀ y ∈ Q, X * y ∈ Q)
    (hi : π i - e i ∉ Q) {x : A} (hx : x ∈ Q) : IsIntegral (oF F) (ϖ ^ (D0 + 1) • (x * e i)) := by
  have hn1 : ∀ n : ℕ, ‖ϖ ^ n‖ ≤ 1 := norm_uniformizer_pow_le_one hF
  obtain ⟨m, u, v, hu, hv, huv, hm⟩ := unif_pi hF D U i
  have he := D.idem i
  have hie : IsIntegral (oF F) (e i) := int_idem he
  have hepow : ∀ n : ℕ, e i ^ (n + 1) = e i := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, he]
  have hpow : ϖ ^ (D0 + 1) • e i = π i ^ (m * (D0 + 1)) * u ^ (D0 + 1) := by
    have := congrArg (· ^ (D0 + 1)) hm
    simp only [smul_pow, mul_pow, hepow, ← pow_mul] at this
    exact this
  by_cases h0 : x * e i = 0
  · rw [h0, smul_zero]; exact isIntegral_zero
  obtain ⟨n, u', v', hu', hv', huv', h | h⟩ := U.unif i (x * e i) (by rw [mul_assoc, he]) h0
  · rw [h]; exact int_smul hF (hn1 _) (((U.isIntegralUniformiser i).pow n).mul hu')
  by_cases hn : m * (D0 + 1) ≤ n
  · exfalso; apply hi
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    set K := m * (D0 + 1) with hK
    have hxt : x * (π i ^ (K + n') * v' * e i) = e i := by
      calc x * (π i ^ (K + n') * v' * e i) = x * e i * π i ^ (K + n') * v' := by ring
        _ = e i := by rw [h, huv']
    have hKe : π i ^ K * e i = ϖ ^ (D0 + 1) • (e i * v ^ (D0 + 1)) := by
      have h1 : (u * v) ^ (D0 + 1) = e i := by rw [huv, hepow]
      rw [← smul_mul_assoc, hpow, mul_assoc, ← mul_pow, h1]
    set y0 := (π i - e i) * (π i ^ n' * v') * (e i * v ^ (D0 + 1)) with hy0
    have hy0i : IsIntegral (oF F) y0 :=
      (((U.isIntegralUniformiser i).sub hie).mul (((U.isIntegralUniformiser i).pow n').mul hv')).mul (hie.mul (hv.pow _))
    have hr : (π i - e i) * (π i ^ (K + n') * v' * e i) ∈ MonogenicOrder (F := F) X := by
      have e1 : (π i - e i) * (π i ^ (K + n') * v' * e i) = ϖ ^ D0 • ϖ • y0 := by
        rw [smul_smul, ← pow_succ, hy0, ← mul_smul_comm, ← hKe]; ring
      rw [e1]; exact hD0 _ (int_smul hF hF.lt.le hy0i)
    have h1 := monogenicOrder_mul_mem hX hr hx
    have e2 : (π i - e i) * (π i ^ (K + n') * v' * e i) * x = π i - e i := by
      have h2 := U.pe i
      calc _ = (π i - e i) * (x * (π i ^ (K + n') * v' * e i)) := by ring
        _ = π i * e i - e i * e i := by rw [hxt]; ring
        _ = π i - e i := by rw [h2, he]
    rwa [e2] at h1
  · rw [not_le] at hn
    obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_lt hn
    have e1 : ϖ ^ (D0 + 1) • (x * e i) = u' * π i ^ (n' + 1) * u ^ (D0 + 1) := by
      calc ϖ ^ (D0 + 1) • (x * e i) = x * e i * (ϖ ^ (D0 + 1) • e i) := by rw [mul_smul_comm, mul_assoc, he]
        _ = x * e i * π i ^ n * π i ^ (n' + 1) * u ^ (D0 + 1) := by rw [hpow, hn']; ring
        _ = _ := by rw [h]
    rw [e1]
    exact (hu'.mul ((U.isIntegralUniformiser i).pow _)).mul (hu.pow _)

theorem key (hF : LF F q ϖ) (hadj : Algebra.adjoin F {X} = ⊤) (hint : IsIntegral (oF F) X) [FiniteDimensional F A] [IsReduced A]
    (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) (lam : A →ₗ[F] F) :
    ∃ E : ℕ, ∀ Q : Submodule (oF F) A, (∀ y ∈ Q, X * y ∈ Q) → (∀ i, π i - e i ∉ Q) → ∀ x ∈ Q, ‖lam (ϖ ^ E • x)‖ ≤ 1 := by
  obtain ⟨D0, hD0⟩ := cond hF hadj hint
  obtain ⟨E0, hE0⟩ := monogenicOrder_bounded hF (isLattice_monogenicOrder hF hadj hint).1 lam
  refine ⟨E0 + D0 + (D0 + 1), fun Q hX hQ x hx => ?_⟩
  have h1 : IsIntegral (oF F) (ϖ ^ (D0 + 1) • x) := by
    have e1 : ϖ ^ (D0 + 1) • x = ∑ i, ϖ ^ (D0 + 1) • (x * e i) := by
      rw [← Finset.smul_sum, ← Finset.mul_sum, D.one, mul_one]
    rw [e1]
    exact IsIntegral.sum _ fun i _ => comp_int hF hD0 D U i hX (hQ i) hx
  have h2 := hE0 _ (hD0 _ h1)
  rwa [smul_smul, smul_smul, ← pow_add, ← pow_add] at h2

end UnitaryTraceFormula.AlternatingSubsetSums
end
end
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.Fl

theorem dec : ReducedAlgebraDecomposition := by
  intro F _ q ϖ a b A _ _ hF hQ hfd hred
  haveI : IsArtinianRing A := IsArtinianRing.of_finite F A
  haveI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let E : A ≃+* ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal := (IsArtinianRing.equivPi A).toRingEquiv
  have hf : ∀ m : MaximalSpectrum A, IsField (A ⧸ m.asIdeal) := fun m =>
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 m.isMaximal
  haveI : ∀ m : MaximalSpectrum A, FiniteDimensional F (A ⧸ m.asIdeal) := fun m =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F m.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  choose t ht0 hti hU using fun m : MaximalSpectrum A => PowerBasisDecomposition.exists_integral_uniformizer_of_isField hF (hf m)
  exact ⟨_, _, _, _, PowerBasisDecomposition.dec_of E (fun m r => rfl) (Fintype.equivFin _).symm hf t ht0 hti hU a b⟩

theorem nrm : SelfDualNormalisation := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hD r1 r2
  obtain ⟨hF, hQ, hfd, hadj, hint, hs⟩ := hD
  haveI := UnitaryTraceFormula.SchwartzProductAlgebras.gd hF
  have hnd := UnitaryTraceFormula.SchwartzProductAlgebras.exists_apply_mul_ne_zero_of_isSelfDualOrder hF hint hs
  haveI f1 : FiniteDimensional F A₁ :=
    Module.Finite.of_surjective (LinearMap.fst F A₁ A₂) LinearMap.fst_surjective
  haveI f2 : FiniteDimensional F A₂ :=
    Module.Finite.of_surjective (LinearMap.snd F A₁ A₂) LinearMap.snd_surjective
  have adj1 : Algebra.adjoin F {X₁} = ⊤ := by
    have h := AlgHom.map_adjoin (AlgHom.fst F A₁ A₂) {(X₁, X₂)}
    rw [hadj, Set.image_singleton, Algebra.map_top] at h
    rw [show X₁ = AlgHom.fst F A₁ A₂ (X₁, X₂) from rfl, ← h]
    exact (AlgHom.range_eq_top _).2 fun x => ⟨(x, 0), rfl⟩
  have adj2 : Algebra.adjoin F {X₂} = ⊤ := by
    have h := AlgHom.map_adjoin (AlgHom.snd F A₁ A₂) {(X₁, X₂)}
    rw [hadj, Set.image_singleton, Algebra.map_top] at h
    rw [show X₂ = AlgHom.snd F A₁ A₂ (X₁, X₂) from rfl, ← h]
    exact (AlgHom.range_eq_top _).2 fun x => ⟨(0, x), rfl⟩
  have int1 : IsIntegral (oF F) X₁ := UnitaryTraceFormula.SchwartzProductAlgebras.int_map (AlgHom.fst F A₁ A₂) hint
  have int2 : IsIntegral (oF F) X₂ := UnitaryTraceFormula.SchwartzProductAlgebras.int_map (AlgHom.snd F A₁ A₂) hint
  have nd1 : ∀ y : A₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0 := fun y hy => by
    obtain ⟨x, hx⟩ := hnd (y, 0) (fun e => hy (congrArg Prod.fst e))
    exact ⟨x.1, by simpa using hx⟩
  have nd2 : ∀ y : A₂, y ≠ 0 → ∃ x, l₂ (x * y) ≠ 0 := fun y hy => by
    obtain ⟨x, hx⟩ := hnd (0, y) (fun e => hy (congrArg Prod.snd e))
    exact ⟨x.2, by simpa using hx⟩
  obtain ⟨u₁, h₁⟩ := PowerBasisDecomposition.fac hF adj1 int1 l₁ nd1
  obtain ⟨u₂, h₂⟩ := PowerBasisDecomposition.fac hF adj2 int2 l₂ nd2
  exact ⟨⟨u₁, hF, hQ, f1, adj1, int1, h₁⟩, ⟨u₂, hF, hQ, f2, adj2, int2, h₂⟩⟩
end UnitaryTraceFormula.Fl
end
end
section
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.DualLatticeEta
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.AlternatingSubsetSums
section one
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A : Type} [CommRing A] [Algebra F A] {X : A} {lam : A →ₗ[F] F}
variable {k : ℕ} {e π : Fin k → A} {s : Finset (Fin k)}

theorem lam_sc (hF : LF F q ϖ) {E n : ℕ} (h : E ≤ n) {x : A} (hx : ‖lam (ϖ ^ E • x)‖ ≤ 1) : ‖lam (ϖ ^ n • x)‖ ≤ 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul, map_smul, smul_eq_mul, norm_mul]
  exact mul_le_one₀ (norm_uniformizer_pow_le_one hF t) (norm_nonneg _) hx

theorem mul_mem_dualLattice_of_stable [IsUltrametricDist F] (hnd : ∀ y : A, y ≠ 0 → ∃ x, lam (x * y) ≠ 0) {P : Submodule (oF F) A}
    (hX : ∀ y ∈ P, X * y ∈ P) {z : A} (hz : z ∈ dl lam P) : X * z ∈ dl lam P := by
  rw [mem_dualLattice_iff_norm_le_one hnd] at hz ⊢
  intro x hx
  have := hz _ (hX x hx)
  rwa [show x * (X * z) = X * x * z by ring]

theorem deep (hD : NondegenerateFunctionalData F q ϖ X lam) [IsReduced A] (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) :
    ∃ E : ℕ, ∀ M d : ℕ, E + d ≤ 2 * M → ∀ P ∈ StableLatticesUnder F X,
      (∀ i, algebraMap F A (ϖ ^ (2 * M)) * (π i - e i) ∉ dl lam P) → (ϖ ^ d)⁻¹ • (1 : A) ∈ P := by
  obtain ⟨hF, hfd, hadj, hint, hnd⟩ := hD
  haveI := hfd
  haveI := hF.ultra
  obtain ⟨E, hE⟩ := key hF hadj hint D U lam
  refine ⟨E, fun M d hMd P hP hy => ?_⟩
  obtain ⟨hL, hX⟩ := hP
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hMd
  have hc0 : ϖ ^ (2 * M) ≠ 0 := pow_ne_zero _ hF.ne
  set S : Submodule (oF F) A := (dl lam P).comap (LinearMap.mulLeft (oF F) (algebraMap F A (ϖ ^ (2 * M)))) with hS
  have memS : ∀ z, z ∈ S ↔ algebraMap F A (ϖ ^ (2 * M)) * z ∈ dl lam P := fun z => Iff.rfl
  have hSX : ∀ y ∈ S, X * y ∈ S := fun y hy' => by
    rw [memS] at hy' ⊢
    rw [show algebraMap F A (ϖ ^ (2 * M)) * (X * y) = X * (algebraMap F A (ϖ ^ (2 * M)) * y) by ring]
    exact mul_mem_dualLattice_of_stable hnd hX hy'
  have hB := hE S hSX (fun i hi => hy i ((memS _).1 hi))
  have e0 : dl lam (dl lam P) = P := LatticeVolumeRatio.perp_perp hF (good_lam hnd) hL
  rw [← e0]
  refine (mem_dualLattice_iff_norm_le_one hnd).2 fun z hz => ?_
  have hz' : (ϖ ^ (2 * M))⁻¹ • z ∈ S := by
    rw [memS, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hc0, one_smul]; exact hz
  have e3 : z * ((ϖ ^ d)⁻¹ • (1 : A)) = ϖ ^ (E + t) • (ϖ ^ (2 * M))⁻¹ • z := by
    rw [mul_smul_comm, mul_one, smul_smul]
    congr 1
    rw [ht, pow_add, pow_add, pow_add]
    have h1 : ϖ ^ d ≠ 0 := pow_ne_zero _ hF.ne
    have h2 : ϖ ^ E ≠ 0 := pow_ne_zero _ hF.ne
    have h3 : ϖ ^ t ≠ 0 := pow_ne_zero _ hF.ne
    field_simp
  rw [e3]
  exact lam_sc hF (Nat.le_add_right E t) (hB _ hz')

theorem miss_X (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) {Q : Submodule (oF F) A} (h : AlternatingMembershipSum e π Q ≠ 0) (i : Fin k) :
    π i - e i ∉ Q := fun hi => h <|
  alt_sub Q (fun V => sh e π V 1) i _ hi fun V hV => by rw [sh_ins_of_Dec D U hV, one_mul]

theorem miss_Y (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) {c : A} {P : Submodule (oF F) A}
    (h : AlternatingDualMembershipSum lam e π c P ≠ 0) (i : Fin k) : c * (π i - e i) ∉ dl lam P := fun hi => h <|
  alt_sub (dl lam P) (fun V => sh e π V c) i _ hi fun V hV => sh_ins_of_Dec D U hV c

theorem pw1' (hD : NondegenerateFunctionalData F q ϖ X lam) [IsReduced A] (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ P ∈ StableLatticesUnder F X, AlternatingDualMembershipSum lam e π (algebraMap F A (ϖ ^ (2 * M))) P ≠ 0 → (1 : A) ∈ P := by
  obtain ⟨E, hE⟩ := deep hD D U
  refine ⟨E, fun M hM P hP hY => ?_⟩
  have := hE M 0 (by omega) P hP (miss_Y D U hY)
  simpa using this

theorem pw2' (hD : NondegenerateFunctionalData F q ϖ X lam) [IsReduced A] (D : Dec (F := F) a b e π s) (U : IsFactorUniformiserFamily (F := F) e π) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ Q ∈ StableLatticesUnder F X, AlternatingMembershipSum e π Q ≠ 0 → algebraMap F A (ϖ ^ (2 * M)) ∈ dl lam Q := by
  obtain ⟨hF, hfd, hadj, hint, hnd⟩ := hD
  haveI := hfd
  obtain ⟨E, hE⟩ := key hF hadj hint D U lam
  refine ⟨E, fun M hM Q hQ hX => Submodule.subset_span fun x hx => ?_⟩
  have h1 := lam_sc hF (show E ≤ 2 * M by omega) (hE Q hQ.2 (miss_X D U hX) x hx)
  rwa [Algebra.smul_def, mul_comm] at h1
end one

end UnitaryTraceFormula.AlternatingSubsetSums
end
end
section
open UnitaryTraceFormula.Fl UnitaryTraceFormula.IntegralClosureIndex UnitaryTraceFormula.DualLatticeEta
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.AlternatingSubsetSums
variable {F : Type} [NormedField F] {q : ℕ} {ϖ a b : F}
variable {A₁ A₂ : Type} [CommRing A₁] [Algebra F A₁] [CommRing A₂] [Algebra F A₂]
variable {l₁ : A₁ →ₗ[F] F} {l₂ : A₂ →ₗ[F] F}

theorem mem_fstProjectionLattice {L : Submodule (oF F) (A₁ × A₂)} {x : A₁} : x ∈ prL L ↔ ∃ y, (x, y) ∈ L := by
  simp only [prL, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, v⟩, h, rfl⟩; exact ⟨v, h⟩
  · rintro ⟨y, h⟩; exact ⟨(x, y), h, rfl⟩

theorem mem_sndSliceLattice {L : Submodule (oF F) (A₁ × A₂)} {y : A₂} : y ∈ scL L ↔ ((0 : A₁), y) ∈ L := Iff.rfl

theorem isLattice_fstProjectionLattice (hF : LF F q ϖ) {L : Submodule (oF F) (A₁ × A₂)} (hL : Lat (F := F) L) : Lat (F := F) (prL L) := by
  haveI := hF.ultra
  refine LatticeVolumeRatio.lat_of_pow hF (hL.1.map _) fun x => ?_
  obtain ⟨N, hN⟩ := LatticeVolumeRatio.pow_mem hF hL (x, (0 : A₂))
  refine ⟨N, mem_fstProjectionLattice.2 ⟨0, ?_⟩⟩
  simpa using hN

theorem inl_mem_dualLattice_coprod_iff [IsUltrametricDist F] (hnd : ∀ y : A₁ × A₂, y ≠ 0 → ∃ x, (l₁.coprod l₂) (x * y) ≠ 0)
    (hnd₁ : ∀ y : A₁, y ≠ 0 → ∃ x, l₁ (x * y) ≠ 0) {L : Submodule (oF F) (A₁ × A₂)} {y : A₁} :
    (y, (0 : A₂)) ∈ dl (l₁.coprod l₂) L ↔ y ∈ dl l₁ (prL L) := by
  rw [mem_dualLattice_iff_norm_le_one hnd, mem_dualLattice_iff_norm_le_one hnd₁]
  constructor
  · intro h x hx
    obtain ⟨v, hv⟩ := mem_fstProjectionLattice.1 hx
    simpa using h (x, v) hv
  · rintro h ⟨x, v⟩ hv
    simpa using h x (mem_fstProjectionLattice.2 ⟨v, hv⟩)

theorem pw' {X₁ : A₁} {X₂ : A₂} (hD : Dat F q ϖ a b (A₁ × A₂) (X₁, X₂) (l₁.coprod l₂)) [IsReduced A₁] [IsReduced A₂]
    {k₁ : ℕ} {e₁ π₁ : Fin k₁ → A₁} {s₁ : Finset (Fin k₁)} {k₂ : ℕ} {e₂ π₂ : Fin k₂ → A₂} {s₂ : Finset (Fin k₂)}
    (D₁ : Dec (F := F) a b e₁ π₁ s₁) (U₁ : IsFactorUniformiserFamily (F := F) e₁ π₁) (D₂ : Dec (F := F) a b e₂ π₂ s₂) (U₂ : IsFactorUniformiserFamily (F := F) e₂ π₂) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ L ∈ StableLatticesUnder F ((X₁, X₂) : A₁ × A₂),
    (∑ U ∈ (Finset.univ : Finset (Fin k₂)).powerset, (-1 : ℤ) ^ U.card * if ((1 : A₁), sh e₂ π₂ U 1) ∈ L then 1 else 0) *
    (∑ U ∈ (Finset.univ : Finset (Fin k₁)).powerset, (-1 : ℤ) ^ U.card *
      if (sh e₁ π₁ U (algebraMap F A₁ (ϖ ^ (2 * M))), algebraMap F A₂ (ϖ ^ (2 * M))) ∈ dl (l₁.coprod l₂) L then 1 else 0) =
    AlternatingMembershipSum e₂ π₂ (scL L) * AlternatingDualMembershipSum l₁ e₁ π₁ (algebraMap F A₁ (ϖ ^ (2 * M))) (prL L) := by
  obtain ⟨nd0, nd1, nd2⟩ := UnitaryTraceFormula.Fl.KappaLatticeIdentity.ND_prod_and_ND_factors hD
  have hF := nd0.1
  haveI := hF.ultra
  haveI := nd0.2.1
  haveI := nd2.2.1
  haveI : IsReduced (A₁ × A₂) := ⟨fun x ⟨n, hn⟩ => Prod.ext
    (IsReduced.eq_zero _ ⟨n, by simpa using congrArg Prod.fst hn⟩)
    (IsReduced.eq_zero _ ⟨n, by simpa using congrArg Prod.snd hn⟩)⟩
  have hnd := nd0.2.2.2.2
  have hnd₁ := nd1.2.2.2.2
  obtain ⟨D0, hD0⟩ := cond (X := ((X₁, X₂) : A₁ × A₂)) hF nd0.2.2.1 nd0.2.2.2.1
  obtain ⟨E₁, hE₁⟩ := deep nd1 D₁ U₁
  obtain ⟨E₂, hE₂⟩ := key hF nd2.2.2.1 nd2.2.2.2.1 D₂ U₂ l₂
  refine ⟨E₁ + E₂ + D0, fun M hM L hL => ?_⟩
  obtain ⟨hLat, hLX⟩ := hL
  have r1 := hD0 ((1, 0) : A₁ × A₂) (int_idem (by simp))
  have r2 := hD0 ((0, 1) : A₁ × A₂) (int_idem (by simp))
  have hPX : ∀ y ∈ prL L, X₁ * y ∈ prL L := fun y hy => by
    obtain ⟨v, hv⟩ := mem_fstProjectionLattice.1 hy
    exact mem_fstProjectionLattice.2 ⟨X₂ * v, hLX _ hv⟩
  have hQX : ∀ y ∈ scL L, X₂ * y ∈ scL L := fun y hy => by
    have := hLX _ (mem_sndSliceLattice.1 hy)
    exact mem_sndSliceLattice.2 (by simpa using this)
  by_cases H1 : ∀ i, algebraMap F A₁ (ϖ ^ (2 * M)) * (π₁ i - e₁ i) ∉ dl l₁ (prL L)
  swap
  · push Not at H1
    obtain ⟨i, hi⟩ := H1
    have Ya := alt_sub (dl (l₁.coprod l₂) L)
      (fun V => (sh e₁ π₁ V (algebraMap F A₁ (ϖ ^ (2 * M))), algebraMap F A₂ (ϖ ^ (2 * M)))) i
      (algebraMap F A₁ (ϖ ^ (2 * M)) * (π₁ i - e₁ i), 0) ((inl_mem_dualLattice_coprod_iff hnd hnd₁).2 hi)
      (fun V hV => by rw [sh_ins_of_Dec D₁ U₁ hV]; simp)
    have Yb : AlternatingDualMembershipSum l₁ e₁ π₁ (algebraMap F A₁ (ϖ ^ (2 * M))) (prL L) = 0 :=
      alt_sub (dl l₁ (prL L)) (fun V => sh e₁ π₁ V (algebraMap F A₁ (ϖ ^ (2 * M)))) i _ hi fun V hV => sh_ins_of_Dec D₁ U₁ hV _
    rw [Ya, Yb, mul_zero, mul_zero]
  by_cases H2 : ∀ j, π₂ j - e₂ j ∉ scL L
  swap
  · push Not at H2
    obtain ⟨j, hj⟩ := H2
    have Xa := alt_sub L (fun V => ((1 : A₁), sh e₂ π₂ V 1)) j (0, π₂ j - e₂ j) (mem_sndSliceLattice.1 hj)
      (fun V hV => by rw [sh_ins_of_Dec D₂ U₂ hV]; simp)
    have Xb : AlternatingMembershipSum e₂ π₂ (scL L) = 0 :=
      alt_sub (scL L) (fun V => sh e₂ π₂ V 1) j _ hj fun V hV => by rw [sh_ins_of_Dec D₂ U₂ hV, one_mul]
    rw [Xa, Xb, zero_mul, zero_mul]
  have h10 : ((1 : A₁), (0 : A₂)) ∈ L := by
    have h1 := hE₁ M D0 (by omega) (prL L) ⟨isLattice_fstProjectionLattice hF hLat, hPX⟩ H1
    obtain ⟨v, hv⟩ := mem_fstProjectionLattice.1 h1
    have h2 := monogenicOrder_mul_mem hLX r1 hv
    have hc : ϖ ^ D0 ≠ 0 := pow_ne_zero _ hF.ne
    have e3 : ϖ ^ D0 • ((1, 0) : A₁ × A₂) * ((ϖ ^ D0)⁻¹ • (1 : A₁), v) = (1, 0) := by
      refine Prod.ext ?_ ?_
      · simp [smul_smul, hc]
      · simp
    rwa [e3] at h2
  have h0c : ((0 : A₁), algebraMap F A₂ (ϖ ^ (2 * M))) ∈ dl (l₁.coprod l₂) L := by
    refine Submodule.subset_span ?_
    rintro ⟨x, y⟩ hxy
    have h1 := monogenicOrder_mul_mem hLX r2 hxy
    have e3 : ϖ ^ D0 • ((0, 1) : A₁ × A₂) * (x, y) = (0, ϖ ^ D0 • y) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp
    rw [e3] at h1
    have h2 := hE₂ (scL L) hQX H2 _ (mem_sndSliceLattice.2 h1)
    rw [smul_smul, ← pow_add] at h2
    have h3 := lam_sc hF (show E₂ + D0 ≤ 2 * M by omega) h2
    rw [Algebra.smul_def, mul_comm] at h3
    simpa using h3
  have Xeq : (∑ U ∈ (Finset.univ : Finset (Fin k₂)).powerset, (-1 : ℤ) ^ U.card *
      if ((1 : A₁), sh e₂ π₂ U 1) ∈ L then 1 else 0) = AlternatingMembershipSum e₂ π₂ (scL L) :=
    Finset.sum_congr rfl fun U _ => by
      have : ((1 : A₁), sh e₂ π₂ U 1) ∈ L ↔ sh e₂ π₂ U 1 ∈ scL L := by
        rw [mem_sndSliceLattice, show ((1 : A₁), sh e₂ π₂ U 1) = (1, 0) + (0, sh e₂ π₂ U 1) by simp]
        exact Submodule.add_mem_iff_right L h10
      simp only [this]
  have Yeq : (∑ U ∈ (Finset.univ : Finset (Fin k₁)).powerset, (-1 : ℤ) ^ U.card *
      if (sh e₁ π₁ U (algebraMap F A₁ (ϖ ^ (2 * M))), algebraMap F A₂ (ϖ ^ (2 * M))) ∈ dl (l₁.coprod l₂) L then 1 else 0) =
      AlternatingDualMembershipSum l₁ e₁ π₁ (algebraMap F A₁ (ϖ ^ (2 * M))) (prL L) :=
    Finset.sum_congr rfl fun U _ => by
      have : (sh e₁ π₁ U (algebraMap F A₁ (ϖ ^ (2 * M))), algebraMap F A₂ (ϖ ^ (2 * M))) ∈ dl (l₁.coprod l₂) L ↔
          sh e₁ π₁ U (algebraMap F A₁ (ϖ ^ (2 * M))) ∈ dl l₁ (prL L) := by
        rw [← inl_mem_dualLattice_coprod_iff hnd hnd₁, show (sh e₁ π₁ U (algebraMap F A₁ (ϖ ^ (2 * M))), algebraMap F A₂ (ϖ ^ (2 * M))) =
          (sh e₁ π₁ U (algebraMap F A₁ (ϖ ^ (2 * M))), 0) + (0, algebraMap F A₂ (ϖ ^ (2 * M))) by simp]
        exact Submodule.add_mem_iff_left _ h0c
      simp only [this]
  rw [Xeq, Yeq]

end UnitaryTraceFormula.AlternatingSubsetSums
end
end
section
open UnitaryTraceFormula.Fl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula

theorem pw : AlternatingSumProductIdentity := by
  intro F _ q ϖ a b A₁ A₂ _ _ _ _ X₁ X₂ l₁ l₂ hD r₁ r₂ k₁ e₁ π₁ s₁ k₂ e₂ π₂ s₂ D₁ U₁ D₂ U₂
  haveI := r₁
  haveI := r₂
  exact AlternatingSubsetSums.pw' hD D₁ U₁ D₂ U₂

theorem pw1 : AlternatingDualSumSupport := by
  intro F _ q ϖ a b A _ _ X lam hD r k e π s D U
  haveI := r
  exact AlternatingSubsetSums.pw1' hD D U

theorem pw2 : AlternatingSumSupport := by
  intro F _ q ϖ a b A _ _ X lam hD r k e π s D U
  haveI := r
  exact AlternatingSubsetSums.pw2' hD D U

end UnitaryTraceFormula
end
end
