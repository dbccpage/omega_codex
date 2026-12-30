import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.ScalarCommutators.Main

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.ScalarCommutators Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

theorem alg_of_L (S : gaussFieldSetting p CC) {L : Type} [Field L] [Algebra S.FF L]
    [FiniteDimensional S.FF L] [Algebra L CC]
    (hLF : ∀ a : S.FF, algebraMap L CC (algebraMap S.FF L a) = a) (x : L) :
    isAlgebraicOverSubfield S.FF (algebraMap L CC x) := by
  have hx : IsIntegral S.FF x := IsIntegral.of_finite S.FF x
  have hcomp : (algebraMap L CC).comp (algebraMap S.FF L) = S.FF.subtype :=
    RingHom.ext fun a => hLF a
  refine ⟨(minpoly S.FF x).map S.FF.subtype, ?_, fun n => ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff S.FF.subtype_injective).2 (minpoly.ne_zero hx)
  · rw [Polynomial.coeff_map]
    exact ((minpoly S.FF x).coeff n).2
  · rw [Polynomial.eval_map, ← hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
      minpoly.aeval, map_zero]

theorem isAlgebraicOverSubfield_of_pow {K : Subfield CC} {s : CC} {N : ℕ} (hN : 0 < N) (h : isAlgebraicOverSubfield K (s ^ N)) :
    isAlgebraicOverSubfield K s := by
  obtain ⟨q, hq0, hqK, hqs⟩ := h
  refine ⟨Polynomial.expand CC N q, ?_, fun n => ?_, ?_⟩
  · rwa [Ne, Polynomial.expand_eq_zero hN]
  · rw [Polynomial.coeff_expand hN]
    split_ifs
    · exact hqK _
    · exact K.zero_mem
  · rw [Polynomial.expand_eval]
    exact hqs

variable [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem cupCoboundaryOfFiniteExtension_thm : cupCoboundaryOfFiniteExtension := by
  intro p _ CC _ _ _ _ _ S ε h k m P ψ L M _ _ _ _ _ _ _ π T c hε hLF hπs hπc hm hbij hTπ
    hsemi hrel hcω
  have hq : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  obtain ⟨n, α, hα, hdep, hcoc⟩ := scalarCommutatorCochain_holds (p ^ k) m S.FF L CC M (isometricAutFixing S.FF) π
    (isometricAutFixing S.FF).subtype (ε k) (cupCochainModPow S k ψ P) T c hq hπs hπc
    (fun z => IsAlgClosed.exists_pow_nat_eq z hq) (isCompatibleRootsOfUnity_isPrimitiveRoot hε k)
    (fun g => isometricAutFixing_fix_eps S hε g k) hm hbij hTπ hsemi hrel hcω
  classical
  let b := Module.finBasis S.FF L
  refine ⟨n, ⟨insert α (Finset.univ.image fun i => algebraMap L CC (b i)), ?_, ?_⟩, hcoc⟩
  · intro s hs
    rw [Finset.mem_insert, Finset.mem_image] at hs
    rcases hs with rfl | ⟨i, -, rfl⟩
    · obtain ⟨y, hy⟩ := hα
      refine isAlgebraicOverSubfield_of_pow hq ?_
      rw [← hy]
      exact alg_of_L S hLF y
    · exact alg_of_L S hLF (b i)
  · intro σ τ hst
    have hb : ∀ i, π σ (b i) = π τ (b i) := by
      intro i
      apply (algebraMap L CC).injective
      rw [← hπc, ← hπc]
      exact hst _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hπ : π σ = π τ := by
      have hlin : (π σ).toLinearMap = (π τ).toLinearMap := b.ext hb
      exact AlgEquiv.ext fun x => LinearMap.congr_fun hlin x
    exact hdep σ τ hπ (hst α (Finset.mem_insert_self _ _))

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
