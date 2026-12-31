import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.CharacterClauses
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.LocalBaseChange
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open BaseChangeAndInduction.LocalBaseChange₃
theorem locBC2 (LG : GammaComparisonOverExtensions) (hgl : Glob) (WO : WeakLiftFormalProperties) (hP : P1) (P : AutomorphicTensorProduct.Places) (hG : SupercuspidalGlobalisation) (hBC : BCw) (hAI : AIw) :
    LocBC2 := by
  intro k k' _ _ d s σ η C dp _ _ uk uk' v w hw
  have gl1 : ∀ a : Cl (ptV k v), Cu a → ∃ (π : CF k) (z : ℂ), π.f.Unitary ∧ localComponentClass π.f v = tw (nu _ z) a :=
    fun a ha => hG k v a ha
  choose πa' za' hπ using gl1
  let πa : Cl (ptV k v) → CF k := fun a => if h : Cu a then πa' a h else trivialCuspForm k
  let za : Cl (ptV k v) → ℂ := fun a => if h : Cu a then za' a h else 0
  have hπe : ∀ a (h : Cu a), πa a = πa' a h := fun a h => dif_pos h
  have hze : ∀ a (h : Cu a), za a = za' a h := fun a h => dif_pos h
  have bc1 : ∀ a (h : Cu a), ∃ A' : Isob k', AutomorphicTensorProduct.Unit A' ∧ WBC C.le {πa a} A' := fun a h => by
    obtain ⟨A', u, hw', -⟩ := hBC k k' d s σ η C dp uk uk' {πa a}
      (unit_single (by rw [hπe a h]; exact (hπ a h).1))
    exact ⟨A', u, hw'⟩
  choose Aa' hAa using bc1
  let Aa : Cl (ptV k v) → Isob k' := fun a => if h : Cu a then Aa' a h else 0
  have hAe : ∀ a (h : Cu a), Aa a = Aa' a h := fun a h => dif_pos h
  have H : ∀ a, Cu a → LocalBaseChange₃.IsGlobalisationWithWeakLift C.le v πa za Aa a := fun a h =>
    ⟨by rw [hπe a h]; exact (hπ a h).1, by rw [hπe a h, hze a h]; exact (hπ a h).2,
      by rw [hAe a h]; exact (hAa a h).1, by rw [hAe a h]; exact (hAa a h).2⟩
  have hG' : ∀ c : Cl (ptV k' w), Cu c → ∃ (τ : CF k') (z : ℂ), τ.f.Unitary ∧ localComponentClass τ.f w = tw (nu _ z) c :=
    fun c hc => hG k' w c hc
  have hAI' : ∀ τ : CF k', τ.f.Unitary → ∃ Sg : Isob k, AutomorphicTensorProduct.Unit Sg ∧ IsWeakAutomorphicInduction C.le {τ} Sg := fun τ uτ => by
    obtain ⟨A, u, hA, -⟩ := hAI k k' d s σ η C dp uk uk' {τ} (unit_single uτ)
    exact ⟨A, u, hA⟩
  refine ⟨LocalBaseChangeSupport w za Aa, fun A A' uA uA' hA => isobaricSupport_eq_bind_localLift LG hgl hP WO C dp hw H uA uA' hA,
    fun a ha => ⟨cuspidal_localLift hgl w za Aa a, rank_localLift hgl WO (H a ha), fun χ hχ =>
      localLift_twist LG hgl hP WO C dp hw χ hχ (H a ha) (H _ (ha.tw hχ)) ha⟩,
    fun a b ha hb => scalarProduct_localLift_eq_card LG hgl hP WO C dp hw (H a ha) (H b hb) ha hb,
    fun χ hχ => localLift_character LG hgl hP WO P C dp hw χ hχ (H _ (cuspidal_charClass hχ)),
    fun a ha => ⟨fun hu => norm_centralChar_eq_one_of_mem_localLift LG hgl hP WO C dp hw H ha hu hG' hAI',
      localLift_classDual LG hgl hP WO C dp hw (H a ha) (H _ ha.dualClass_supercuspidal) ha,
      fun hfix => rank_eq_mul_rank_of_mem_localLift LG hgl hP WO C dp hw (H a ha) ha hfix hG' hAI'⟩⟩
theorem localBaseChange_of_gammaComparison (LG : GammaComparisonOverExtensions) (hgl : Glob) (WO : WeakLiftFormalProperties) (hP : P1) (P : AutomorphicTensorProduct.Places) (hG : SupercuspidalGlobalisation) (hBC : BCw) (hAI : AIw) :
    LocalBaseChangeOfSupports := by
  intro k k' _ _ d s σ η C dp _ _ uk uk' v w hw
  obtain ⟨B, h1, h2, h3, h4, -⟩ := locBC2 LG hgl WO hP P hG hBC hAI k k' d s σ η C dp uk uk' v w hw
  exact ⟨B, h1, h2, h3, h4⟩
end BaseChangeAndInduction


end
end
section
namespace BaseChangeAndInduction
example : GammaComparisonOverExtensions → Glob → WeakLiftFormalProperties → P1 → AutomorphicTensorProduct.Places → WeakLiftNonSplitProperties := locN
example : GammaComparisonOverExtensions → Glob → WeakLiftFormalProperties → P1 → AutomorphicTensorProduct.Places → SupercuspidalGlobalisation → BCw → AIw → LocBC2 := locBC2
example : GammaComparisonOverExtensions → Glob → WeakLiftFormalProperties → P1 → AutomorphicTensorProduct.Places → SupercuspidalGlobalisation → BCw → AIw → LocalBaseChangeOfSupports := localBaseChange_of_gammaComparison
end BaseChangeAndInduction
end
