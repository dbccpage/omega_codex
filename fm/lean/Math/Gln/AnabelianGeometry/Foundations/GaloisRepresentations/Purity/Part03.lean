import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.WeightZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.TensorProductLift
import Gln.AnabelianGeometry.Foundations.FieldTheory.Fibration.AlgebraicClosureGenerators
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteNormalization.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution
theorem exists_prime_not_mem_trdeg_quotient_le_one {ka kb A : Type} [Field ka] [Field kb] [Algebra ka kb] [IsAlgClosure ka kb] [CommRing A] [IsDomain A] [Algebra ka A] [Algebra.FiniteType ka A] {a' : A} (z : A →ₐ[ka] kb) (h : a' ≠ 0) :
    ∃ Q : Ideal A, Q.IsPrime ∧ a' ∉ Q ∧ (∀ x ∈ Q, z x = 0) ∧ Algebra.trdeg ka (A ⧸ Q) ≤ 1 := by
  have : IsAlgClosed kb := IsAlgClosure.isAlgClosed ka
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ka A
  letI : Algebra (MvPolynomial (Fin s) ka) A := g.toRingHom.toAlgebra
  haveI : IsScalarTower ka (MvPolynomial (Fin s) ka) A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  haveI : Module.Finite (MvPolynomial (Fin s) ka) A := hfin
  haveI : FaithfulSMul (MvPolynomial (Fin s) ka) A := (faithfulSMul_iff_algebraMap_injective _ A).mpr hinj
  obtain ⟨N, hN, N0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.comap_ne_bot_of_integral_mem (R := MvPolynomial (Fin s) ka) h (Ideal.mem_span_singleton_self a') (Algebra.IsIntegral.isIntegral a'))
  obtain ⟨w, hw⟩ : ∃ w : Fin s → kb, MvPolynomial.aeval w N ≠ 0 := by
    by_contra! H
    refine N0 (MvPolynomial.map_injective _ (algebraMap ka kb).injective (MvPolynomial.funext fun w => ?_))
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, H]; simp
  let φ : MvPolynomial (Fin s) ka →ₐ[ka] kb[X] := MvPolynomial.aeval fun i => C (z (g (MvPolynomial.X i))) + X * C (w i - z (g (MvPolynomial.X i)))
  have e0 : ((aeval (0 : kb)).restrictScalars ka).comp φ = z.comp g := MvPolynomial.algHom_ext fun i => by simp [φ]
  have e1 : ((aeval (1 : kb)).restrictScalars ka).comp φ = MvPolynomial.aeval w := MvPolynomial.algHom_ext fun i => by simp [φ]
  have := RingHom.ker_isPrime φ
  have := RingHom.ker_isPrime z
  obtain ⟨Q, q1, q2, q3⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := RingHom.ker φ) (q := (RingHom.ker z).under _) (RingHom.ker z) fun x hx => by
    change z.comp g x = 0
    rw [← e0, AlgHom.comp_apply, show φ x = 0 from hx, map_zero]
  refine ⟨Q, q2, fun ha => hw ?_, q1, ?_⟩
  · have : N ∈ RingHom.ker φ := by rw [q3.over]; exact (Ideal.span_singleton_le_iff_mem _).2 ha hN
    rw [← e1, AlgHom.comp_apply, show φ N = 0 from this, map_zero]
  · rw [← FibrationGenerators.td ka (MvPolynomial (Fin s) ka ⧸ RingHom.ker φ) (A ⧸ Q)]
    refine (trdeg_le_of_injective _ (Ideal.kerLiftAlg_injective φ)).trans ?_
    rw [← trdeg_add_eq ka kb, trdeg_eq_zero, Polynomial.trdeg_of_isDomain, zero_add]
theorem exists_curve_through_point : P3 := by
  intro ka kb _ _ _ l _ A _ _ _ a a' z hb hf h0 hz
  have := hb.1
  have := hb.2.1
  have : IsAlgClosed kb := IsAlgClosure.isAlgClosed ka
  obtain ⟨Q, _, q1, q2, q3⟩ := exists_prime_not_mem_trdeg_quotient_le_one z h0
  let D := integralClosure (A ⧸ Q) (FractionRing (A ⧸ Q))
  have : Module.Finite (A ⧸ Q) D := Mv.fN_of ka _ _
  have hi : Function.Injective (algebraMap (A ⧸ Q) D) := fun x y h => IsFractionRing.injective (A ⧸ Q) (FractionRing (A ⧸ Q)) (congrArg Subtype.val h)
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have : IsIntegrallyClosed D := integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing (A ⧸ Q))
  obtain ⟨y, hy⟩ := RigD.exists_extension_comp_eq_of_isIntegral _ hi (algebraMap_isIntegral_iff.2 inferInstance) (Ideal.Quotient.lift Q z.toRingHom q2)
  let f : A →ₐ[ka] D := (IsScalarTower.toAlgHom ka (A ⧸ Q) D).comp (Ideal.Quotient.mkₐ ka Q)
  have hf' : ∀ x, y (f x) = z x := fun x => RingHom.congr_fun hy (Ideal.Quotient.mk Q x)
  have a0 : f a ≠ 0 := fun e => hz (by rw [← hf', e, map_zero])
  refine ⟨D, inferInstance, inferInstance, inferInstance, f, ⟨y, fun c => by rw [← f.commutes, ← z.commutes]; exact hf' _⟩,
    ⟨a0, Algebra.FiniteType.trans (S := A ⧸ Q) inferInstance inferInstance, isIntegrallyClosed_of_isLocalization _ _ (powers_le_nonZeroDivisors_of_noZeroDivisors a0)⟩,
    (FibrationGenerators.td ka (A ⧸ Q) D).ge.trans q3, fun e => q1 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff _ hi).1 e)), AlgHom.ext hf'⟩
end PadicSections.G.PurityGeneralLinear
