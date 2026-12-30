import Mathlib

noncomputable section

namespace PadicSections
namespace V

open scoped nonZeroDivisors
open Matrix

attribute [local instance] FractionRing.liftAlgebra

theorem exists_algebraMap_eq_mul_of_isIntegral {P A : Type*} [CommRing P] [IsDomain P] [CommRing A] [IsDomain A]
    [Algebra P A] [Algebra.IsIntegral P A] {s : A} (hs : s ≠ 0) :
    ∃ p : P, p ≠ 0 ∧ ∃ a : A, algebraMap P A p = s * a := by
  have h := Ideal.comap_ne_bot_of_integral_mem (R := P) hs (Ideal.mem_span_singleton_self s)
    (Algebra.IsIntegral.isIntegral s)
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hp
  obtain ⟨a, ha⟩ := hp
  exact ⟨p, hp0, a, by rw [← ha, mul_comm]⟩

theorem isLocalization_fractionRing_of_isIntegral {P A : Type*} [CommRing P] [IsDomain P] [CommRing A] [IsDomain A]
    [Algebra P A] [Algebra.IsIntegral P A] (hinj : Function.Injective (algebraMap P A)) :
    IsLocalization (Algebra.algebraMapSubmonoid A P⁰) (FractionRing A) := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, p, hp, rfl⟩
    refine IsUnit.mk0 _ ?_
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff (R := A)]
    intro h0
    exact nonZeroDivisors.ne_zero hp (hinj (by rw [map_zero]; exact h0))
  · intro z
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    obtain ⟨p, hp, a', ha'⟩ := exists_algebraMap_eq_mul_of_isIntegral (P := P) (nonZeroDivisors.ne_zero hs)
    refine ⟨⟨a * a', ⟨algebraMap P A p, p, mem_nonZeroDivisors_of_ne_zero hp, rfl⟩⟩, ?_⟩
    simp only
    have hs' : algebraMap A (FractionRing A) s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    rw [ha', map_mul, map_mul, div_mul_eq_mul_div, mul_div_assoc, mul_comm (algebraMap _ _ s),
      mul_div_assoc, div_self hs', mul_one, mul_comm]
  · intro x y h
    exact ⟨1, by rw [IsFractionRing.injective A (FractionRing A) h]⟩

theorem exists_eq_det_trace_mul {P A ι : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing A] [IsDomain A] [Algebra P A] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι P A)
    (f : FractionRing A) (hf : IsIntegral A f) :
    ∃ a : A, algebraMap A (FractionRing A) a =
      algebraMap A (FractionRing A) (algebraMap P A
        (Matrix.det (fun i j => Algebra.trace P A (b i * b j)))) * f := by
  have hinj : Function.Injective (algebraMap P A) := by
    intro p q h
    obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact one_ne_zero (b.repr.injective (by ext i; simp [hc i]))
    have := congrArg (fun y => b.repr y i) h
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hi this
  have : Module.Finite P A := Module.Finite.of_basis b
  have : Module.Free P A := Module.Free.of_basis b
  have : FaithfulSMul P (FractionRing A) := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq P A (FractionRing A)]
    exact (IsFractionRing.injective A (FractionRing A)).comp hinj
  have := isLocalization_fractionRing_of_isIntegral (P := P) hinj
  have : FiniteDimensional (FractionRing P) (FractionRing A) :=
    Module.Finite.of_isLocalization P A P⁰
  let b' := b.localizationLocalization (FractionRing P) P⁰ (FractionRing A)
  have hb' : ∀ i, b' i = algebraMap A (FractionRing A) (b i) := fun i => b.localizationLocalization_apply (FractionRing P) P⁰ (FractionRing A) i
  have htr : ∀ a : A, Algebra.trace (FractionRing P) (FractionRing A) (algebraMap A (FractionRing A) a) = algebraMap P (FractionRing P) (Algebra.trace P A a) :=
    fun a => Algebra.trace_localization P P⁰ a
  have hfP : IsIntegral P f := isIntegral_trans f hf
  have hτ : ∀ i, ∃ t : P, algebraMap P (FractionRing P) t = Algebra.trace (FractionRing P) (FractionRing A) (f * b' i) := by
    intro i
    refine IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (R := P) ?_)
    refine hfP.mul ?_
    rw [hb']
    exact (Algebra.IsIntegral.isIntegral (R := P) (b i)).map (IsScalarTower.toAlgHom P A (FractionRing A))
  choose τ hτ using hτ
  set T : Matrix ι ι P := fun i j => Algebra.trace P A (b i * b j) with hT
  set ρ : ι → (FractionRing P) := fun j => b'.repr f j
  have hf' : f = ∑ j, ρ j • b' j := (b'.sum_repr f).symm
  have hlin : (algebraMap P (FractionRing P)).mapMatrix T *ᵥ ρ = fun i => algebraMap P (FractionRing P) (τ i) := by
    funext i
    rw [hτ i]
    conv_rhs => rw [hf']
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul, Matrix.mulVec,
      dotProduct, hb', ← map_mul, htr, hT]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (b j) (b i), mul_comm]
    rfl
  have hdet : ((algebraMap P (FractionRing P)).mapMatrix T).det • ρ =
      fun j => algebraMap P (FractionRing P) ((T.adjugate *ᵥ τ) j) := by
    have := congrArg (fun v => ((algebraMap P (FractionRing P)).mapMatrix T).adjugate *ᵥ v) hlin
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      at this
    rw [this, ← RingHom.map_adjugate]
    funext j
    rw [RingHom.map_mulVec]
    rfl
  refine ⟨∑ j, (T.adjugate *ᵥ τ) j • b j, ?_⟩
  rw [← RingHom.map_det] at hdet
  conv_rhs => rw [hf']
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := congrFun hdet j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  rw [Algebra.smul_def, map_mul, hb', Algebra.smul_def, ← mul_assoc,
    ← IsScalarTower.algebraMap_apply P A (FractionRing A),
    ← IsScalarTower.algebraMap_apply P A (FractionRing A),
    IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing A),
    IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing A), ← hj, map_mul]

end V
end PadicSections
