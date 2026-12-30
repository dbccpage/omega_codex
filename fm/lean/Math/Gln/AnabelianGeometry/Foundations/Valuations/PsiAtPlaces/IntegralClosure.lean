import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.Basic
import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.FrobeniusDecomposition
import Gln.AnabelianGeometry.Foundations.Algebra.PsiOperator.ThetaLinear

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open FrobeniusLevelData IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {X : FrobeniusLevelData}

theorem frobenius_exponent_pos : 0 < X.q := Nat.pos_of_ne_zero (NeZero.ne _)

theorem charP_function_field (hX : X.IsFrobeniusLevelData) : CharP X.K X.p := by
  have := PAdicIdealPowers.charP_residue_field hX
  exact charP_of_injective_algebraMap (algebraMap X.k X.K).injective X.p

theorem add_pow_frobenius_exponent (hX : X.IsFrobeniusLevelData) (a b : X.K) : (a + b) ^ X.q = a ^ X.q + b ^ X.q := by
  obtain ⟨f, -, hq⟩ := PAdicIdealPowers.q_eq hX
  have : Fact X.p.Prime := ⟨PAdicIdealPowers.prime hX⟩
  have := charP_function_field hX
  rw [hq]
  exact add_pow_char_pow a b X.p f

theorem transcendental_reduction_coordinate (hX : X.IsFrobeniusLevelData) : Transcendental X.k (X.red X.Dt.y) := by
  intro halg
  obtain ⟨-, ⟨x, hx, -⟩, -⟩ := X.isFunField_of_ax hX
  have hint : IsIntegral X.k (X.red X.Dt.y) := halg.isIntegral
  have : FiniteDimensional X.k X.K0 := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional X.K0 X.K := X.finiteDimensional_of_isFrobeniusLevelData hX
  have : FiniteDimensional X.k X.K := Module.Finite.trans X.K0 X.K
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

abbrev IntegralClosureAdjoin₂ (X : FrobeniusLevelData) : Subalgebra (Algebra.adjoin X.k {X.red X.Dt.y}) X.K :=
  integralClosure (Algebra.adjoin X.k {X.red X.Dt.y}) X.K

theorem isDedekindDomain_integralClosure_adjoin₂ (hX : X.IsFrobeniusLevelData) : IsDedekindDomain (IntegralClosureAdjoin₂ X) := by
  let A := Algebra.adjoin X.k {X.red X.Dt.y}
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective
    (Polynomial.algEquivOfTranscendental X.k _ (transcendental_reduction_coordinate hX)).toRingHom (AlgEquiv.surjective _)
  have : IsDedekindDomain A := inferInstance
  have : FiniteDimensional X.K0 X.K := X.finiteDimensional_of_isFrobeniusLevelData hX
  have : IsGalois X.K0 X.K := X.isGalois_of_isFrobeniusLevelData hX
  exact integralClosure.isDedekindDomain A X.K0 X.K

theorem isFractionRing_integralClosure_adjoin₂ (hX : X.IsFrobeniusLevelData) : IsFractionRing (IntegralClosureAdjoin₂ X) X.K := by
  let A := Algebra.adjoin X.k {X.red X.Dt.y}
  have : FiniteDimensional X.K0 X.K := X.finiteDimensional_of_isFrobeniusLevelData hX
  exact IsIntegralClosure.isFractionRing_of_finite_extension A X.K0 X.K (IntegralClosureAdjoin₂ X)

theorem exists_red_eq_of_mem_integralClosure (hX : X.IsFrobeniusLevelData) (o : X.K) (ho : o ∈ IntegralClosureAdjoin₂ X) : ∃ a : X.A, X.red a = o := by
  have : o ∈ Set.range X.red := by
    rw [X.range_reduction_of_isFrobeniusLevelData hX]; exact ⟨o, ho, 0, by simp⟩
  exact this

theorem exists_eq_reduction_div_reduction (hX : X.IsFrobeniusLevelData) (x : X.K) : ∃ a b : X.A, X.red b ≠ 0 ∧ x = X.red a / X.red b := by
  have := isFractionRing_integralClosure_adjoin₂ hX
  obtain ⟨o1, o2, ho2, rfl⟩ := IsFractionRing.div_surjective (A := IntegralClosureAdjoin₂ X) x
  obtain ⟨a, ha⟩ := exists_red_eq_of_mem_integralClosure hX _ o1.2
  obtain ⟨b, hb⟩ := exists_red_eq_of_mem_integralClosure hX _ o2.2
  refine ⟨a, b, ?_, ?_⟩
  · rw [hb]
    exact fun h => nonZeroDivisors.ne_zero ho2 (Subtype.ext h)
  · rw [ha, hb]; rfl

theorem exists_common_denominator_reduction (hX : X.IsFrobeniusLevelData) {ι : Type} (s : Finset ι) (c : ι → X.K) :
    ∃ b : X.A, X.red b ≠ 0 ∧ ∀ i ∈ s, ∃ e : X.A, X.red b * c i = X.red e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun i hi => by simp at hi⟩
  | insert j s hj ih =>
    obtain ⟨b, hb, hbe⟩ := ih
    obtain ⟨a', b', hb', he'⟩ := exists_eq_reduction_div_reduction hX (c j)
    refine ⟨b * b', by rw [map_mul]; exact mul_ne_zero hb hb', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨b * a', by rw [he', map_mul, map_mul]; field_simp⟩
    · obtain ⟨e, he⟩ := hbe i hi
      exact ⟨b' * e, by rw [map_mul, map_mul, ← he]; ring⟩

theorem red_frobeniusLift (hX : X.IsFrobeniusLevelData) (a : X.A) : X.red (X.Dt.si a) = X.red a ^ X.q := by
  have h := PAdicIdealPowers.si_sub_pow_q_mem_pA hX a
  rw [← X.ker_reduction_of_isFrobeniusLevelData hX, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero] at h
  exact h

theorem red_p_eq_zero (hX : X.IsFrobeniusLevelData) : X.red (algebraMap X.Wk X.A X.pk) = 0 := by
  have : algebraMap X.Wk X.A X.pk ∈ X.pA := Ideal.mem_span_singleton_self _
  rw [← X.ker_reduction_of_isFrobeniusLevelData hX] at this
  exact this

theorem isPowerBasisOverPowers_reduction_coordinate (hX : X.IsFrobeniusLevelData) : IsPowerBasisOverPowers X.q (X.red X.Dt.y) := by
  constructor
  · intro x
    obtain ⟨a, b, hb, rfl⟩ := exists_eq_reduction_div_reduction hX x
    obtain ⟨e, he⟩ := X.Dt.dec.2 (a * b ^ (X.q - 1))
    simp only at he
    refine ⟨fun i => X.red (e i) / X.red b, ?_⟩
    have key : X.red a * X.red b ^ (X.q - 1) =
        ∑ i, X.red (e i) ^ X.q * X.red X.Dt.y ^ (i : ℕ) := by
      rw [← map_pow, ← map_mul, ← he, map_sum]
      simp only [map_mul, map_pow, red_frobeniusLift hX]
    have e2 : ∑ i, (X.red (e i) / X.red b) ^ X.q * X.red X.Dt.y ^ (i : ℕ) =
        (∑ i, X.red (e i) ^ X.q * X.red X.Dt.y ^ (i : ℕ)) / X.red b ^ X.q := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow]; ring
    rw [e2, ← key]
    obtain ⟨n, hn⟩ : ∃ n, X.q = n + 1 := ⟨X.q - 1, by have := frobenius_exponent_pos (X := X); omega⟩
    rw [hn, Nat.add_sub_cancel, pow_succ]
    field_simp
  · intro c hc i
    obtain ⟨b, hb, hbe⟩ := exists_common_denominator_reduction hX Finset.univ c
    have hbe' : ∀ i, ∃ e, X.red b * c i = X.red e := fun i => hbe i (Finset.mem_univ _)
    choose e he using hbe'
    have h0 : X.red (∑ i, X.Dt.si (e i) * X.Dt.y ^ (i : ℕ)) = 0 := by
      rw [map_sum]
      simp only [map_mul, map_pow, red_frobeniusLift hX, ← he, mul_pow]
      calc ∑ i, X.red b ^ X.q * c i ^ X.q * X.red X.Dt.y ^ (i : ℕ) =
          X.red b ^ X.q * ∑ i, c i ^ X.q * X.red X.Dt.y ^ (i : ℕ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = 0 := by rw [hc, mul_zero]
    have hmem : (∑ i, X.Dt.si (e i) * X.Dt.y ^ (i : ℕ)) ∈ X.pA := by
      rw [← X.ker_reduction_of_isFrobeniusLevelData hX]; exact h0
    obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.1 hmem
    obtain ⟨f, hf⟩ := X.Dt.dec.2 a'
    simp only at hf
    have hef : e = fun i => algebraMap X.Wk X.A X.pk * f i := by
      apply X.Dt.dec.1
      simp only
      rw [← ha', ← hf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, PAdicIdealPowers.si_algebraMap_Wk hX]; ring
    have h1 : X.red b * c i = 0 := by
      rw [he, hef]; simp only; rw [map_mul, red_p_eq_zero hX, zero_mul]
    exact (mul_eq_zero.1 h1).resolve_left hb

abbrev ResiduePsi (hX : X.IsFrobeniusLevelData) : X.K → X.K := PsiConstantCoeff (isPowerBasisOverPowers_reduction_coordinate hX) frobenius_exponent_pos

theorem red_psi_eq_residuePsi (hX : X.IsFrobeniusLevelData) (a : X.A) :
    X.red (PsiSemilinearData.psi X.Dt a) = ResiduePsi hX (X.red a) := by
  set e := (Equiv.ofBijective _ X.Dt.dec).symm a with he
  have ha : a = ∑ i, X.Dt.si (e i) * X.Dt.y ^ (i : ℕ) :=
    (Equiv.ofBijective_apply_symm_apply _ X.Dt.dec a).symm
  have hr : X.red a = ∑ i, X.red (e i) ^ X.q * X.red X.Dt.y ^ (i : ℕ) := by
    conv_lhs => rw [ha]
    rw [map_sum]; simp only [map_mul, map_pow, red_frobeniusLift hX]
  rw [hr, ResiduePsi, psiConstantCoeff_sum₂ (add_pow_frobenius_exponent hX) (isPowerBasisOverPowers_reduction_coordinate hX) frobenius_exponent_pos]
  rfl

theorem red_psi_iterate (hX : X.IsFrobeniusLevelData) (n : ℕ) (a : X.A) :
    X.red ((PsiSemilinearData.psi X.Dt)^[n] a) = (ResiduePsi hX)^[n] (X.red a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, red_psi_eq_residuePsi]

def ResidueTheta (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (x : X.K) : X.K :=
  (ResiduePsi hX)^[n0] (X.red (∏ j, X.H j ^ (Function.update x0 X.ist i) j) * x)

theorem reduction_theta_eq_residueTheta (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a : X.A) :
    X.red (X.ThetaOperator₂ n0 x0 i a) = ResidueTheta hX n0 x0 i (X.red a) := by
  rw [FrobeniusLevelData.ThetaOperator₂, red_psi_iterate, map_mul]; rfl

theorem residueTheta_pow_mul (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i : ℕ) (a x : X.K) :
    ResidueTheta hX n0 x0 i (a ^ (X.q ^ n0) * x) = a * ResidueTheta hX n0 x0 i x := by
  unfold ResidueTheta
  rw [mul_left_comm]
  have hψ : ∀ a x : X.K, ResiduePsi hX (a ^ X.q * x) = a * ResiduePsi hX x :=
    psiConstantCoeff_mul (add_pow_frobenius_exponent hX) (isPowerBasisOverPowers_reduction_coordinate hX) frobenius_exponent_pos
  have gen : ∀ (n : ℕ) (a z : X.K), (ResiduePsi hX)^[n] (a ^ (X.q ^ n) * z) =
      a * (ResiduePsi hX)^[n] z := by
    intro n
    induction n with
    | zero => intro a z; simp
    | succ n ih =>
      intro a z
      rw [Function.iterate_succ_apply, pow_succ, pow_mul, hψ, ih, Function.iterate_succ_apply]
  exact gen n0 a _

end Hzk
end G
end PadicSections
