import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.Statements

noncomputable section

namespace PadicSections.G.FixedStepMinpolyBound

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.MinpolyDegreeBoundStatements Polynomial

theorem fixedElementPowerInBase_holds : FixedElementPowerInBase := by
  intro p _ d k _ _ _ c hc
  classical
  haveI : IsAlgClosed k := IsAlgClosure.isAlgClosed (MvRatFuncZMod p d)
  haveI : Normal (MvRatFuncZMod p d) k := IsAlgClosure.normal (MvRatFuncZMod p d) k
  haveI : CharP (MvRatFuncZMod p d) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective (Ap p d) (MvRatFuncZMod p d)) p
  haveI : ExpChar (MvRatFuncZMod p d) p := ExpChar.prime Fact.out
  have hci : IsIntegral (MvRatFuncZMod p d) c := Algebra.IsIntegral.isIntegral c
  have hsep : (minpoly (MvRatFuncZMod p d) c).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed (E := k), Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext z
    simp only [Multiset.mem_toFinset, Finset.mem_singleton, mem_aroots]
    constructor
    · rintro ⟨-, hz⟩
      have h1 : minpoly (MvRatFuncZMod p d) c = minpoly (MvRatFuncZMod p d) z :=
        minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hci) hz (minpoly.monic hci)
      obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := MvRatFuncZMod p d) (E := k)).mp h1.symm
      rw [← hσ]
      exact hc σ
    · rintro rfl
      refine ⟨?_, minpoly.aeval _ _⟩
      simpa using minpoly.ne_zero hci
  exact (minpoly.natSepDegree_eq_one_iff_pow_mem p).mp hsep

end PadicSections.G.FixedStepMinpolyBound
