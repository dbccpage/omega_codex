import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem tw (glob : BaseChangeAndInduction.Glob) (art : SolubleTowers.ArtinReciprocityForCharacters) : DworkFamily.BrauerGaloisStep.FiniteLevelCharacterTwist := by
  intro K _ _ n π c η hn hU hF hA
  obtain ⟨η', hA', hfo⟩ := (art K).1 c hF
  have e : η.χ = η'.χ := MonoidHom.ext fun a => (hA a).trans (hA' a).symm
  obtain ⟨m, hm, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 hfo
  rw [← e] at hp
  have hm0 : m ≠ 0 := hm.ne'
  have uh : BaseChangeAndInduction.UH η := fun a => by
    have h1 : (η.χ a) ^ m = 1 := congrFun (congrArg DFunLike.coe hp) a
    have h2 : ((η.χ a : ℂˣ) : ℂ) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0).1 (by rw [← norm_pow, h2, norm_one])
  obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
  refine ⟨((glob K n π (PolarisedDeformation.pt K P hP).v hn).2.2.2.2.2.2.2.1 η).2 uh hU, fun φ => ?_, ?_⟩
  · exact BrauerSubgroupMaps.inf_tw π η (BrauerSubgroupMaps.fin_C η hm0 hp) φ
  · rintro Q ⟨hQ, hc⟩
    refine ⟨hQ, ?_⟩
    have e2 := ((glob K n π (PolarisedDeformation.pt K Q hQ).v hn).2.2.2.2.2.2.2.1 η).1
    have h3 : Cu (localComponentClass (π.tw η) (PolarisedDeformation.pt K Q hQ).v) := by
      rw [e2]
      exact BrauerSubgroupMaps.supercuspidal_twist₂ _ (AutomorphicRepresentationsGL.Hecke.loc_cont η _) hc
    exact h3
end DworkFamily.BrauerGaloisStep
