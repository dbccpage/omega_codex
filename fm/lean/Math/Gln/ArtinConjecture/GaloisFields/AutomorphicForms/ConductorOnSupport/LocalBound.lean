import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConductorOnSupport.CongruenceSubgroups
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConductorCarrier
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem place : ArtinGalois.AutomorphicHeckeAnalysis.CCPlace := by
  intro hT hAw hC r hr
  obtain ⟨C, hCl⟩ := hT.levCond r
  refine ⟨C, ?_⟩
  intro a ε rec hL k _ _ v L hL0
  refine ⟨LocalPrincipalCongruenceSubgroup v r L, KL_open v L hL0, KL_cpt v L hL0, fun w hw y hy g => lev_KL v L w hw y hy g, ?_⟩
  rintro σ hσg ⟨b, hb0, hbU⟩
  obtain ⟨e, he⟩ := exists_exp v L hL0
  refine ⟨e, he.le, ?_⟩
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    have hcond := (hAw a ε rec hL (lf v) r (rec _ r σ)).1
    obtain ⟨-, hNV⟩ := hC.2.2 a ε rec hL
    by_contra hlt
    have hpos' : 0 < weilDeligneArtinConductor ε (rec _ r σ) := by omega
    have hbot := (hNV (lf v) r σ _ hr hσg hcond).2 0 hpos'
    have hb : b ∈ WeilDeligneDictionary.fixed σ 0 := by
      unfold WeilDeligneDictionary.fixed
      refine (Submodule.mem_iInf _).2 fun g => (Submodule.mem_iInf _).2 fun hg => ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Module.End.one_apply]
      refine hbU g ⟨hg.1, fun i j => ?_⟩
      rw [he]
      simp only [CharP.cast_eq_zero, neg_zero, WithZero.exp_zero]
      rw [Matrix.sub_apply]
      refine Valuation.map_sub_le _ (valuation_entry_le_one_of_mem_maximalCompact hg.1 i j) ?_
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hbot] at hb
    exact hb0 ((Submodule.mem_bot ℂ).1 hb)
  · obtain ⟨l, rfl⟩ : ∃ l, e = l + 1 := ⟨e - 1, by omega⟩
    refine hCl a ε rec hL (lf v) σ l hσg ⟨b, hb0, fun g hg => hbU g ?_⟩
    have hlt : WithZero.exp (-(l + 1 : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    refine ⟨mem_maximalCompact_of_sub_one_small v g fun i j => lt_of_le_of_lt (hg i j) hlt, fun i j => ?_⟩
    rw [he]
    push_cast
    exact hg i j

end ArtinGaloisProofs.ConductorCarrier
