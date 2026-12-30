import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section

open Classical

namespace PadicSections.G.TranscendentalOverConstants

open PadicSections.G.ThetaVarieties Algebra

theorem k0_alg (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hk : Algebra.IsAlgebraic K k) :
    Algebra.IsAlgebraic K (k0 K k Ω) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨c, hc⟩ := y.2
  have h1 : IsAlgebraic K (y : Ω) := by
    rw [← hc]
    exact (hk.isAlgebraic c).algHom (IsScalarTower.toAlgHom K k Ω)
  exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom K (k0 K k Ω) Ω) Subtype.val_injective).mp h1

theorem exists_transc (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (A : Subalgebra (k0 K k Ω) Ω)
    [Algebra.FiniteType (k0 K k Ω) A] : ∃ t : Ω, Transcendental A t := by
  by_contra hcon
  have : Algebra.IsAlgebraic A Ω := ⟨fun b => not_not.1 fun h => hcon ⟨b, h⟩⟩
  have : FaithfulSMul (k0 K k Ω) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective A Ω).mpr Subtype.val_injective
  have : FaithfulSMul K (k0 K k Ω) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul (k0 K k Ω) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq (k0 K k Ω) A (A := Ω)
  rw [trdeg_eq_zero (R := A) (A := Ω), add_zero] at h1
  have hA : Algebra.trdeg (k0 K k Ω) A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hkalg : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  have : Algebra.IsAlgebraic K (k0 K k Ω) := k0_alg K k Ω hkalg
  have h2 := trdeg_add_eq K (k0 K k Ω) (A := Ω)
  rw [trdeg_eq_zero (R := K) (A := k0 K k Ω), zero_add] at h2
  have h3 := trdeg_add_eq K k (A := Ω)
  have h4 : Algebra.trdeg k Ω ≤ Algebra.trdeg K Ω := by rw [← h3]; exact le_add_self
  have h5 : Cardinal.aleph0 < Cardinal.aleph0 := by
    calc Cardinal.aleph0 ≤ Algebra.trdeg k Ω := hU.2.2.2
      _ ≤ Algebra.trdeg K Ω := h4
      _ = Algebra.trdeg (k0 K k Ω) Ω := h2.symm
      _ = Algebra.trdeg (k0 K k Ω) A := h1.symm
      _ < Cardinal.aleph0 := hA
  exact lt_irrefl _ h5

end PadicSections.G.TranscendentalOverConstants
