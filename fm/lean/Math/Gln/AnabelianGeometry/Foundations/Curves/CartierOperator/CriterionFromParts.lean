import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.InjectiveOnNewForms
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.NonzeroKernelForm
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.RegularityStatement
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.FromSteps
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem singleField_criterion_of_steps (hK : CartierKernelExact) (hT : KummerTowerPowerBasis) (hA : KummerAutomorphismExists) (hP : TowerFormPullbackInjective)
    (hL : FormsOneDimensional) (hR : ComponentRegularIffOrderBound) (hAv : RegularFormComponentsRegular) (hF : FormDivisorOrderCriterion)
    (hD : ExactFormHasDivisor) : CartierInjectivityCriterion := by
  intro p l a k F E₁ E _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp2 hl hlp hpla hFF hE₁ hE c hadj f hf A B D
    hAB hDf CE hCE
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; have := hp.two_le; simp at hpla; omega
    · exact h
  obtain ⟨hfin, hdec1, hdec, hind⟩ :=
    hT p l a k F E₁ E hp hp2 hl hlp hpla hFF hE₁ hE c hadj f hf A B D hAB hDf
  obtain ⟨t, hdt, Z, hZ⟩ := hD p k F hp hFF
  have hPθ := hP p l a k F E₁ E hp hp2 hl hlp hpla hFF hE₁ hE c hadj f hf hfin _ hdt
  have hline := hL p k F hp hFF _ hdt
  have hP1 : pull E₁ (dd (k := k) t) ≠ 0 := by
    intro h; apply hPθ; rw [h, map_zero]
  have hline1 := hL p k E₁ hp hE₁ _ hP1
  have hKer := hK p k E hp hE CE hCE
  obtain ⟨-, hU, hDv, -⟩ := PadicSections.V.CBaseT_base k F hFF
  have hf0 : f ≠ 0 := bOrdGlue_f0 hFF hDf
  have hcf0 : c.f ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hl.ne_zero)] at hf
    exact hf0 ((map_eq_zero_iff _ (algebraMap F E₁).injective).1 hf.symm)
  have hy0 : c.y ≠ 0 := by
    intro h
    have e := c.pow
    rw [h, zero_pow hl.ne_zero] at e
    exact hcf0 ((map_eq_zero_iff _ (algebraMap E₁ E).injective).1 e.symm)
  have hcF : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hn : ((l ^ a : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h)).symm
  have hcop : Nat.Coprime p (l ^ a) :=
    Nat.Coprime.pow_right a ((Nat.coprime_primes hp hl).2 (Ne.symm hlp))
  have hReg := fun j hj g hg =>
    hR p l a k F E₁ E hp hp2 hl hlp hpla hFF hE₁ hE c hadj f hf hfin A B D hAB hDf _ hDf _ Z hZ
      j hj g hg
  have hForm := hF k F hFF _ Z hZ
  obtain ⟨ζ, hζ, σ, hσs, hσF, hσy⟩ :=
    hA p l a k F E₁ E hp hp2 hl hlp hpla hFF hE₁ hE c hadj f hf hfin
  have hAvg := hAv p l a k F E₁ E hp hp2 hl hlp hpla hFF hE₁ hE c hadj f hf hfin ζ hζ σ hσs hσF
    hσy (dd (k := k) t)
  constructor
  · intro hinj
    exact nonzero_cartierKernel_form_of_exact c _ hcop hl ha hf hy0 hf0 hline hPθ CE hCE hU hDv hDf hAB
      (fun j hj g hg hb => (hReg j hj g hg).2 hb) hForm hinj
  · intro hGood
    exact cartier_injective_on_newForms c _ hcop hl ha hf hy0 hn hf0 hdec1 hdec hind hline hline1 hPθ CE hCE hKer hU
      hDv hDf hAB (fun j hj g hg hm => (hReg j hj g hg).1 hm) hForm hAvg hGood

end G
end PadicSections

end
