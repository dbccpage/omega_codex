import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.MeromorphicStrip
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ArchimedeanConstants
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace GT.H
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.QuadraticBaseChangeDatum
open TotallyRealFunctoriality.Ba (InducedArchimedeanData ArchimedeanContinuousParameter ArchimedeanDiscreteParameter gN gD qj pj)
open TotallyRealFunctoriality.InductionCentralCharacter (pE parametersMinusHalfWeight)
theorem archimedean_prod_eq_of_exponents {W : Type} [Fintype W] (lw : W → ℤ) (rw : W → ℝ) (l₁ : Fin 2 → W → ℤ) (z₁ : Fin 2 → W → ℂ)
    (L : W → Fin 2 → ℤ) (Z : W → Fin 2 → ℂ)
    (hp : ∀ w, pE (L w) (Z w) = pE (fun i => l₁ i w) (fun i => z₁ i w))
    (hq : ∀ w, parametersMinusHalfWeight (L w) (Z w) = parametersMinusHalfWeight (fun i => l₁ i w) (fun i => z₁ i w)) :
    MeromorphicEq (fun s => ∏ j, ∏ w, gC (lw w + l₁ j w) (rw w * I + z₁ j w) s)
      fun s => ∏ w, (gC (L w 0 + lw w) (Z w 0 + rw w * I) s * gC (L w 1 + lw w) (Z w 1 + rw w * I) s) := by
  refine (MeromorphicEq.of_eq fun s => Finset.prod_comm).trans (MeromorphicEq.prod Finset.univ fun w _ => ?_)
  have r := TotallyRealFunctoriality.InductionCentralCharacter.prod_complexGamma_eq_of_exponents_eq (I := Unit) (fun _ => lw w) (fun _ => rw w * I) (hp w).symm (hq w).symm
  refine (MeromorphicEq.of_eq fun s => ?_).trans (r.trans (MeromorphicEq.of_eq fun s => ?_))
  · simp only [Finset.univ_unique, Finset.prod_singleton]
  · simp only [Finset.univ_unique, Finset.prod_singleton, Fin.prod_univ_two]
    rw [add_comm (lw w), add_comm (lw w), add_comm (rw w * I), add_comm (rw w * I)]
theorem asmArch : AsmArch := by
  intro hx hK k k' _ _ s₀ σ η C hT π Sg d L Z α τ c e' t' l r a b uπ up uτ uS hA ci g x h1 h2
  obtain ⟨iπ, -, -, bZ, ex⟩ := up
  obtain ⟨dS, iS⟩ := TotallyRealFunctoriality.Ba.ind_ex Sg
  have m := hx k 2 2 Sg π dS.e dS.u dS.l dS.z d.e d.u d.l d.z a b two_pos two_pos uS uπ iS iπ g
  have kj := fun j => hK k k' s₀ σ η C hT τ Sg c dS e' t' l r uτ uS hA iS ci (qj d j) (pj d j)
  have pw := archimedean_prod_eq_of_exponents l r (fun j => upL C.le (qj d j)) (fun j => baseChangeComplexParameter C.le (pj d j)) L Z (fun w => (ex w).1) fun w => (ex w).2
  have e1 := m.trans ((MeromorphicEq.of_eq fun s => TotallyRealFunctoriality.Ba.gammaPair_eq_prod_gammaNum_div_gammaDen dS d s).trans (MeromorphicEq.prod Finset.univ fun j _ => kj j))
  have e3 : MeromorphicEq (a / b) fun s => (∏ᶠ v, c v) ^ 2 * ∏ w, archimedeanGammaGL2 L Z w (l w) (r w) s := by
    filter_upwards [e1, pw] with s p q
    rw [p, Finset.prod_mul_distrib, q]
    simp [archimedeanGammaGL2, Fintype.card_fin]
  have ct : ∀ w i, ContinuousAt (gC (L w i + l w) (Z w i + r w * I)) x := fun w i => by
    refine TotallyRealFunctoriality.InductionCentralCharacter.continuousAt_complexGammaFactor _ _ _ ?_
    have := abs_le.1 (bZ w i)
    simp
    linarith
  have cG : ContinuousAt (fun s => (∏ᶠ v, c v) ^ 2 * ∏ w, archimedeanGammaGL2 L Z w (l w) (r w) s) x := by
    refine continuousAt_const.mul (tendsto_finsetProd _ fun w _ => ?_)
    exact (ct w 0).mul (ct w 1)
  rw [TotallyRealFunctoriality.InductionCentralCharacter.xy_fin g.1 g.2.1 g.2.2.2.1 e3 x cG]
  ring
end GT.H
