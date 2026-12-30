import Gln.ForMathlib.CommutativeAlgebra.Etale.TranscendenceDegree
import Gln.ForMathlib.Curve.Defs
import Gln.ForMathlib.Field.Transcendence.Basis
later_mathlib

open IntermediateField Module

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem isTranscendenceBasis_of_isAlgebraic_adjoin {x : K} (hx : Transcendental k x)
    [Algebra.IsAlgebraic k⟮x⟯ K] : IsTranscendenceBasis k fun _ : Unit ↦ x := by
  have independent : AlgebraicIndependent k fun _ : Unit ↦ x :=
    algebraicIndependent_unique_type_iff.2 hx
  rwa [independent.isTranscendenceBasis_iff_isAlgebraic, Set.range_const,
    ← isAlgebraic_adjoin_iff_top]

theorem IsSeparating.isTranscendenceBasis {t : K} (ht : IsSeparating k t) :
    IsTranscendenceBasis k fun _ : Unit ↦ t :=
  have := ht.finite
  isTranscendenceBasis_of_isAlgebraic_adjoin ht.transcendental

theorem trdeg_eq_one_of_isAlgebraic_adjoin {x : K} (hx : Transcendental k x)
    [Algebra.IsAlgebraic k⟮x⟯ K] : Algebra.trdeg k K = 1 := by
  simpa using (isTranscendenceBasis_of_isAlgebraic_adjoin hx).lift_cardinalMk_eq_trdeg.symm

theorem _root_.Transcendental.isTranscendenceBasis (σ : Type*) [Unique σ] {x : K}
    (hx : Transcendental k x) (trdeg : Algebra.trdeg k K = 1) :
    IsTranscendenceBasis k fun _ : σ ↦ x :=
  (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_lift_trdeg_le_of_finite
    (by simp [trdeg])

variable (k K) in
theorem IsFunctionField.trdeg_eq [IsFunctionField k K] : Algebra.trdeg k K = 1 :=
  have ⟨_, transcendental, _, _⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  trdeg_eq_one_of_isAlgebraic_adjoin transcendental

instance IsFunctionField.essFiniteType (k K : Type*) [Field k] [Field K] [Algebra k K]
    [IsFunctionField k K] : Algebra.EssFiniteType k K :=
  have ⟨t, _, _, _⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  .comp k k⟮t⟯ K

theorem finiteDimensional_adjoin [IsFunctionField k K] {f : K} (hf : Transcendental k f) :
    FiniteDimensional k⟮f⟯ K :=
  have basis := hf.isTranscendenceBasis Unit (IsFunctionField.trdeg_eq k K)
  Set.range_const (ι := Unit) ▸ basis.finiteDimensional_adjoin

theorem IsFunctionField.of_trdeg_eq_one [PerfectField k] [Algebra.EssFiniteType k K]
    (trdeg : Algebra.trdeg k K = 1) : IsFunctionField k K := by
  obtain ⟨s, basis, separable⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  obtain ⟨t, rfl⟩ : ∃ t, s = {t} := by
    rw [← Finset.card_eq_one]
    simpa [trdeg] using basis.cardinalMk_eq_trdeg
  rw [Finset.coe_singleton] at separable
  have fg_adjoin : Algebra.EssFiniteType k⟮t⟯ K := .of_comp k k⟮t⟯ K
  exact ⟨t,
    { transcendental := basis.1.transcendental ⟨t, Finset.mem_singleton_self t⟩
      finite := Algebra.finite_of_essFiniteType_of_isAlgebraic
      separable := separable }⟩

theorem IsFunctionField.of_finiteDimensional [PerfectField k] {x : K} (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ K] : IsFunctionField k K :=
  have : Algebra.EssFiniteType k K := .comp k k⟮x⟯ K
  .of_trdeg_eq_one (trdeg_eq_one_of_isAlgebraic_adjoin hx)

theorem isSeparating_of_charZero [CharZero k] [IsFunctionField k K] {f : K}
    (hf : Transcendental k f) : IsSeparating k f where
  transcendental := hf
  finite := finiteDimensional_adjoin hf
  separable :=
    have := finiteDimensional_adjoin hf
    Algebra.IsSeparable.of_integral k⟮f⟯ K

theorem IsSeparating.inv {t : K} (ht : IsSeparating k t) : IsSeparating k t⁻¹ where
  transcendental := IsAlgebraic.inv_iff.not.mpr ht.transcendental
  finite := adjoin_simple_inv (k := k) t ▸ ht.finite
  separable := adjoin_simple_inv (k := k) t ▸ ht.separable

theorem IsFunctionField.exists_isSeparating_mem (k : Type*) [Field k] [Algebra k K]
    [IsFunctionField k K] (V : ValuationSubring K) : ∃ t ∈ V, IsSeparating k t := by
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  obtain mem | inv_mem := V.mem_or_inv_mem t
  · exact ⟨t, mem, ht⟩
  · exact ⟨t⁻¹, inv_mem, ht.inv⟩

theorem IsSeparating.of_adjoin_eq_top {t : K} (ht : Transcendental k t) (top : k⟮t⟯ = ⊤) :
    IsSeparating k t where
  transcendental := ht
  finite := Module.finite_of_finrank_eq_succ (finrank_eq_one_iff_eq_top.2 top)
  separable := ⟨fun x ↦ isSeparable_algebraMap (⟨x, top.ge trivial⟩ : k⟮t⟯)⟩

variable (k) in
theorem isSeparating_X : IsSeparating k (RatFunc.X : RatFunc k) :=
  .of_adjoin_eq_top RatFunc.transcendental_X RatFunc.adjoin_X

instance : IsFunctionField k (RatFunc k) := ⟨_, isSeparating_X k⟩

end Curve
