import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ResidueMapInjective

namespace PadicSections
namespace Y
open PadicSections.B IsDedekindDomain

section
variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [CharZero F']
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] PadicSections.H.isDedekindDomain_integralClosure_place₃ PadicSections.H.LNormE_frac PadicSections.H.LNormF_fin PadicSections.H.isTorsionFree_place_integralClosure

variable (w : HeightOneSpectrum (integralClosure P.1 F))

theorem exists_integralClosureResidueMap_eq {a : F} (ha : a ∈ (PadicSections.H.LNormE_Q P w).ring) (u t : integralClosure P.1 F)
    (hu : u ∉ w.asIdeal) (h : a * (u : F) = (t : F)) :
    ∃ s, IntegralClosureToPlaceResidueMap P w s = Submodule.Quotient.mk ⟨a, ha⟩ := by
  obtain ⟨y, i, hi, hyi⟩ := w.isMaximal.exists_inv hu
  refine ⟨t * y, ?_⟩
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  change (PadicSections.H.LNormE_Q P w).1.valuation (((t * y : integralClosure P.1 F) : F) - a) < 1
  have hyi' : (y : F) * u + i = 1 := by
    have := congrArg Subtype.val hyi
    push_cast at this
    exact this
  have e1 : ((t * y : integralClosure P.1 F) : F) - a = a * (-(i : F)) := by
    push_cast
    rw [← h]
    linear_combination a * hyi'
  rw [e1, map_mul, Valuation.map_neg]
  have ha1 : (PadicSections.H.LNormE_Q P w).1.valuation a ≤ 1 :=
    ((PadicSections.H.LNormE_Q P w).1.valuation_le_one_iff a).2 ha
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ha1) ((placeOver_valuation_lt_one_iff_mem P w i).2 hi)

theorem primeQuotientResidueMap_surjective : Function.Surjective (PrimeQuotientResidueMap P w) := by
  intro m
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨n, d, h | h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq (K := F) a
  · obtain ⟨s, hs⟩ := exists_integralClosureResidueMap_eq P w ha d n d.2 h
    exact ⟨Ideal.Quotient.mk _ s, hs⟩
  · have hn : n ∉ w.asIdeal := fun hn => by
      refine d.2 (show (d : integralClosure P.1 F) ∈ w.asIdeal from ?_)
      rw [← placeOver_valuation_lt_one_iff_mem]
      have e := congrArg (PadicSections.H.LNormE_Q P w).1.valuation h
      rw [map_mul] at e
      change _ = (PadicSections.H.LNormE_Q P w).1.valuation ((d : integralClosure P.1 F) : F) at e
      rw [← e]
      have ha1 : (PadicSections.H.LNormE_Q P w).1.valuation a ≤ 1 :=
        ((PadicSections.H.LNormE_Q P w).1.valuation_le_one_iff a).2 ha
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha1) ((placeOver_valuation_lt_one_iff_mem P w n).2 hn)
    obtain ⟨s, hs⟩ := exists_integralClosureResidueMap_eq P w ha n d hn h
    exact ⟨Ideal.Quotient.mk _ s, hs⟩

end
end Y
end PadicSections
