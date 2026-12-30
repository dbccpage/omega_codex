import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Purity.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusElement
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.HoweDegreeTwist
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE FunctionFieldLanglands FunctionFieldLanglands.B2 CommonElement
theorem purity_lemma_of_finiteDeterminantTwist : CuspFormHypothesesConjunction → LC → K0 → Z2 := by
  intro kf lc k0 ka K _ _ _ _ l _ sq r hK hl hsq S A σ z hS hz ho rt
  obtain ⟨-, -, -, -, g0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tw, -⟩ := kf
  obtain ⟨gen, K1, om, ψ, fr⟩ := exists_genusZeroFrobeniusCriterion (FunctionFieldLFunctionRoots.weilDifferentialExists_holds FunctionFieldLFunctionRoots.base_holds) hK l
  obtain ⟨N, d, τ, la, a, b⟩ := cons k0 hK hl σ (hS.subset (by
    rintro _ ⟨x, rfl, n⟩; exact not_not.1 fun t => n (rt x t).1)) hz ho
  choose C c1 c2 using fun i => (lc ka K l sq (d i) hK hl hsq).2.1 (τ i) (a i).1
  refine ⟨N, d, fun i => (C i).tw (la i), fun i => ?_, fun V hV => ?_⟩
  · obtain ⟨d1, φ, M, cf, ⟨x, ax, nx⟩, e⟩ := cuspidal_mono_places (S' := S) (c1 i) fun V hV => not_mem_ramified_iff_unramified.2 ((a i).2.2 V (rt V hV).1)
    have l0 := (a i).2.1.isUnit.ne_zero
    exact ⟨d1, _, M, isFiniteOrderCuspForm_degree_twist g0 fr (a i).2.1.exists_pow_eq_one cf, ⟨x, ax, mul_ne_zero (zpow_ne_zero _ l0) nx⟩, fun V hV =>
      ⟨(e V hV).1, (tw ka K _ gen K1 om ψ _ fr sq M φ φ V _ hsq (au_top_of_isFiniteOrderCuspForm cf) (e V hV).1 (e V hV).2).1 _ l0⟩⟩
  · obtain ⟨p, hp⟩ := CharP.exists ka
    obtain ⟨w, -, hw, g, hg⟩ := frobenius_element_exists p (CharP.char_is_prime ka p) ka K hK V.1 V.2.2
    rw [← (rt V hV).2 w hw g hg, b g _ (actsAsPowerOnRootsOfUnity_of_frobAt hK V hw hg)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(c2 i V ((a i).2.2 V (rt V hV).1)).2 w hw g hg]; rfl
end PadicSections.G.PurityGeneralLinear
