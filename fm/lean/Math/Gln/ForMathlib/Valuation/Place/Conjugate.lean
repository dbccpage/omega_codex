import Gln.ForMathlib.CommutativeAlgebra.IntegralExtension.Conjugate
import Gln.ForMathlib.Field.Automorphism.Complex
import Gln.ForMathlib.Valuation.Extension.Basic
import Gln.ForMathlib.Valuation.Extension.Finite
import Gln.ForMathlib.Valuation.Inertia.Basic
import Gln.ForMathlib.Valuation.IntegralClosure.Basic

theorem Ideal.exists_forall_smul_mem {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
    [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b) {𝔞 𝔭 : Ideal B} [𝔭.IsPrime]
    (le : ∀ a ∈ 𝔞, (∀ g : G, g • a = a) → a ∈ 𝔭) : ∃ g : G, ∀ b ∈ 𝔞, g • b ∈ 𝔭 := by
  let A := FixedPoints.subring B G
  have : Algebra.IsIntegral A B := ⟨fun b ↦ MulAction.isIntegral_of_finite_orbit
    (locallyConstant b).range_finite fun a _ fixed ↦ ⟨⟨a, fixed⟩, rfl⟩⟩
  let f := algebraMap B (AlgebraicClosure 𝔭.ResidueField)
  have zero_iff {b} : f b = 0 ↔ b ∈ 𝔭 :=
    (map_eq_zero (algebraMap 𝔭.ResidueField _)).trans Ideal.algebraMap_residueField_eq_zero
  obtain ⟨f', agree, kills : 𝔞 ≤ RingHom.ker f'⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral
    (f.comp (algebraMap A B)) fun a ha ↦ zero_iff.2 (le a ha a.2)
  obtain ⟨g, conjugate : ∀ b, f' b = f (g • b)⟩ :=
    RingHom.exists_eq_comp_smul_of_eqOn_invariants (f := f) (f' := f') locallyConstant
      fun a fixed ↦ congr($agree ⟨a, fixed⟩)
  exact ⟨g, fun b hb ↦ zero_iff.1 ((conjugate b).symm.trans (kills hb))⟩

namespace ValuationSubring

variable {E L Ω : Type*} [Field E] [Field L] [Field Ω] [Algebra E L] [Algebra E Ω] [IsAlgClosed Ω]
  {O : ValuationSubring Ω} {O' : ValuationSubring L}

theorem pow_mem_iff (O : ValuationSubring L) {x : L} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ O ↔ x ∈ O := by
  simp only [← O.valuation_le_one_iff, map_pow, pow_le_one_iff hn]

section

open MulSemiringAction

variable {K G : Type*} [Field K] [Algebra E K] [Group G] [MulSemiringAction G K]
  [SMulCommClass G E K] [TopologicalSpace G] (V : ValuationSubring K)
  (locallyConstant : ∀ b : K, IsLocallyConstant fun g : G ↦ g • b)
include locallyConstant

theorem isLocallyConstant_smul (c : integralClosure (V.comap (algebraMap E K)) K) :
    IsLocallyConstant fun g : G ↦ g • c :=
  .desc _ Subtype.val (locallyConstant c) Subtype.val_injective

variable [CompactSpace G] [Algebra.IsInvariant E K G]

omit [TopologicalSpace G] [CompactSpace G] locallyConstant in
instance instIsInvariantSubtypeMemComapAlgebraMapSubalgebraIntegralClosure : Algebra.IsInvariant (V.comap (algebraMap E K))
    (integralClosure (V.comap (algebraMap E K)) K) G where
  isInvariant := fun ⟨c, integral⟩ fixed ↦ by
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := E) c (congr($(fixed ·).1))
    exact ⟨⟨a, mem_of_isIntegral_comap (O := V) integral⟩, rfl⟩

theorem exists_smul_mem_iff [Algebra.IsAlgebraic E K] {V' : ValuationSubring K}
    (agree : ∀ a : E, algebraMap E K a ∈ V' ↔ algebraMap E K a ∈ V) :
    ∃ g : G, ∀ x, g • x ∈ V ↔ x ∈ V' := by
  let A := V.comap (algebraMap E K)
  have hV : V.LiesOver A := rfl
  have hV' : V'.LiesOver A := SetLike.ext agree
  let P := RingHom.ker (toResidueField hV')
  let Q := RingHom.ker (toResidueField hV)
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, conjugate⟩ : ∃ g : G, ∀ c ∈ P, g • c ∈ Q := by
    refine Ideal.exists_forall_smul_mem
      (V.isLocallyConstant_smul locallyConstant) fun c mem fixed ↦ ?_
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) c fixed
    rw [mem_ker_toResidueField] at mem ⊢
    exact (valuation_algebraMap_lt_one_iff hV).2 ((valuation_algebraMap_lt_one_iff hV').1 mem)
  have hg : (V.comap (toRingHom G K g)).LiesOver A := SetLike.ext (by simp [A])
  refine ⟨g, SetLike.ext_iff.1 (eq_of_ker_toResidueField_le hV' hg fun c hc ↦ ?_).symm⟩
  rw [mem_ker_toResidueField, valuation_comap_lt_one_iff]
  exact (mem_ker_toResidueField hV).1 (conjugate c hc)

end

theorem exists_algHom_comap_eq [CharZero E] [Algebra.IsAlgebraic E L]
    (agree : ∀ a : E, algebraMap E L a ∈ O' ↔ algebraMap E Ω a ∈ O) :
    ∃ φ : L →ₐ[E] Ω, O.comap (φ : L →+* Ω) = O' := by
  let N := AlgebraicClosure L
  let ι : N →ₐ[E] Ω := IsAlgClosed.lift
  obtain ⟨U', rfl⟩ := O'.exists_comap_eq (L := N)
  obtain ⟨σ, same⟩ := (O.comap (ι : N →+* Ω)).exists_smul_mem_iff (V' := U')
    (AlgEquiv.isLocallyConstant_smul E) fun a : E ↦ by simpa using! agree a
  exact ⟨(ι.comp σ).comp (IsScalarTower.toAlgHom E L N), SetLike.ext fun _ ↦ same _⟩

end ValuationSubring
