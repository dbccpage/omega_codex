import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.ResidueDegreeOne

namespace PadicSections
namespace Y
open PadicSections.B IsDedekindDomain

section
variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [CharZero F']
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] PadicSections.H.isDedekindDomain_integralClosure_place₃ PadicSections.H.LNormE_frac PadicSections.H.LNormF_fin PadicSections.H.isTorsionFree_place_integralClosure

variable (w : HeightOneSpectrum (integralClosure P.1 F))

theorem integralClosure_mem_placeOver_ring (s : integralClosure P.1 F) : (s : F) ∈ (PadicSections.H.LNormE_Q P w).ring := by
  show (s : F) ∈ (w.valuation F).valuationSubring
  rw [Valuation.mem_valuationSubring_iff]
  exact w.valuation_le_one (K := F) s

theorem placeOver_valuation_lt_one_iff_mem (s : integralClosure P.1 F) :
    (PadicSections.H.LNormE_Q P w).1.valuation (s : F) < 1 ↔ s ∈ w.asIdeal := by
  have eqv : (w.valuation F).IsEquiv (PadicSections.H.LNormE_Q P w).1.valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]; rfl
  have h : w.valuation F (s : F) < 1 ↔ (PadicSections.H.LNormE_Q P w).1.valuation (s : F) < 1 :=
    Valuation.isEquiv_iff_val_lt_one.1 eqv
  exact h.symm.trans (w.valuation_lt_one_iff_mem (K := F) s)

noncomputable def IntegralClosureToPlaceResidueMap : integralClosure P.1 F →+
    ((PadicSections.H.LNormE_Q P w).ring ⧸ ((PadicSections.H.LNormE_Q P w).max).comap (PadicSections.H.LNormE_Q P w).ring.subtype) :=
  (Submodule.mkQ _).toAddMonoidHom.comp
    { toFun := fun s => ⟨(s : F), integralClosure_mem_placeOver_ring P w s⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem integralClosureToPlaceResidueMap_eq_zero (s : integralClosure P.1 F) : IntegralClosureToPlaceResidueMap P w s = 0 ↔ s ∈ w.asIdeal := by
  change Submodule.Quotient.mk _ = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact placeOver_valuation_lt_one_iff_mem P w s

noncomputable def PrimeQuotientResidueMap : (integralClosure P.1 F ⧸ w.asIdeal) →+
    ((PadicSections.H.LNormE_Q P w).ring ⧸ ((PadicSections.H.LNormE_Q P w).max).comap (PadicSections.H.LNormE_Q P w).ring.subtype) :=
  QuotientAddGroup.lift w.asIdeal.toAddSubgroup (IntegralClosureToPlaceResidueMap P w)
    (fun s hs => (AddMonoidHom.mem_ker).2 ((integralClosureToPlaceResidueMap_eq_zero P w s).2 hs))

theorem primeQuotientResidueMap_mk (s : integralClosure P.1 F) :
    PrimeQuotientResidueMap P w (Ideal.Quotient.mk w.asIdeal s) = IntegralClosureToPlaceResidueMap P w s := rfl

theorem primeQuotientResidueMap_inj : Function.Injective (PrimeQuotientResidueMap P w) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective m
  rw [primeQuotientResidueMap_mk, integralClosureToPlaceResidueMap_eq_zero] at hm
  exact Ideal.Quotient.eq_zero_iff_mem.2 hm

end
end Y
end PadicSections
