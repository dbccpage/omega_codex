import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnitaryTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.Statement
open NumberField Filter
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar InfinitePlace
open ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem pE_eq_pC_of_comp_eq_embedding₂ (hd' : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (P1h : P1) (WO : WeakLiftFormalProperties)
    [IsTotallyComplex k] [IsTotallyComplex k'] (C : CycExt k k' d s σ η) (hd : d.Prime) {A : Isob k} {A' : Isob k'}
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A') (w : CP k) (ψ0 : k' →+* ℂ)
    (h0 : ψ0.comp (incl C.le) = w.1.embedding) : pE A' ψ0 = complexPlaceParameters A w := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨hcj, -, -, -, hwai⟩ := (P1h k k' d s σ η C hd A A A' A' uA uA uA' uA').1 hW
  have hrk : rank A' = rank A := ((WO k k' C.le A A A' A').2 hW).2.1
  obtain ⟨hp, hq⟩ := pq_multisets_weakInduction C.le hd' LG gl FE G MS uA' (unitary_twistOrbit C hd uA) hwai w
  rw [pC_orbT_eq_nsmul I C hd A w] at hp hq
  have hX : ParameterSumOverPlace C.le A' w = d • complexPlaceParameters A w := ArchimedeanBaseChange.characters_eq_of_exponents_eq_of_abs_re_lt_half (abs_re_parameterSumOverPlace_lt_half C.le I MS uA' w)
    (fun x hx => abs_re_isobaricComplexParam_lt_half I MS uA w x (Multiset.mem_of_mem_nsmul hx)) hp hq
  have hE := sum_ext C.le (fun X => X) A' w
  rw [← ParameterSumOverPlace, hX] at hE
  set E := Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl C.le) = w.1.embedding)
  set O := (Finset.range d).image (fun j => ψ0.comp (σ ^ j).toRingHom)
  have hO : O ⊆ E := fun ψ hψ => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hψ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← h0]; ext a
    show ψ0 ((σ ^ j) (incl C.le a)) = ψ0 (incl C.le a)
    rw [sig_pow_fix C j a]
  have inj : Set.InjOn (fun j => ψ0.comp (σ ^ j).toRingHom) (Finset.range d) := by
    have key : ∀ i j, i ≤ j → j < d → ψ0.comp (σ ^ i).toRingHom = ψ0.comp (σ ^ j).toRingHom → i = j := by
      intro i j hij hj e
      have e' : σ ^ i = σ ^ j := RingEquiv.ext fun x => ψ0.injective (RingHom.congr_fun e x)
      have : σ ^ (j - i) = 1 := by rw [pow_sub σ hij, ← e', mul_inv_cancel]
      have hdvd := dvd_of_pow C _ this
      by_contra hne
      have hpos : 0 < j - i := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    intro i hi j hj e
    rcases le_total i j with h | h
    · exact key i j h (Finset.mem_range.1 hj) e
    · exact (key j i h (Finset.mem_range.1 hi) e.symm).symm
  have hO_sum : ∑ ψ ∈ O, pE A' ψ = d • pE A' ψ0 := by
    rw [Finset.sum_image inj]
    simp only [pE_comp_pow_eq_of_cjI_eq I A' σ hcj ψ0, Finset.sum_const, Finset.card_range]
  rw [← Finset.sum_sdiff hO, hO_sum] at hE
  have hc := congrArg Multiset.card hE
  simp only [Multiset.card_add, Multiset.card_nsmul, card_isobaricEmbeddingParam I, card_isobaricComplexParam I, hrk] at hc
  have hR : ∑ ψ ∈ E \ O, pE A' ψ = 0 := Multiset.card_eq_zero.1 (by omega)
  rw [hR, zero_add] at hE
  exact nsmul_cancel hd.pos hE
theorem arch2T (hd' : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (P1h : P1) (WO : WeakLiftFormalProperties)
    [IsTotallyComplex k] (C : CycExt k k' d s σ η) (hd : d.Prime) (A : Isob k) (A' : Isob k') (uA : AutomorphicTensorProduct.Unit A)
    (uA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A') (φ' : k' →+* ℂ) : pE A' φ' = pE A (φ'.comp (incl C.le)) := by
  let _ := (incl C.le).toAlgebra
  have : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  have key := pE_eq_pC_of_comp_eq_embedding₂ hd' LG gl FE G MS P1h WO C hd uA uA' hW (wOf (φ'.comp (incl C.le)))
  rcases embedding_mk_eq (φ'.comp (incl C.le)) with e | e
  · have e' : (wOf (φ'.comp (incl C.le))).1.embedding = φ'.comp (incl C.le) := e
    rw [key φ' e'.symm, ← isobaricEmbeddingParam_embedding, e']
  · have e' : (wOf (φ'.comp (incl C.le))).1.embedding = conjugate (φ'.comp (incl C.le)) := e
    have := key (conjugate φ') (by rw [conj_comp, e'])
    rw [isobaricEmbeddingParam_conjugate, ← isobaricEmbeddingParam_embedding, e', isobaricEmbeddingParam_conjugate] at this
    rw [← negMultiset_negMultiset (pE A' φ'), this, negMultiset_negMultiset]
end UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar CyclicInfinitesimalCharacter
theorem infinitesimalCharacter_prime_cyclic (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (im : UnitaryWhittaker.InfinitesimalCharacterBaseChange) : WeakBaseChangeInfinitesimalCharacter := by
  intro k k' _ _ d s σ η C hp hO A A' uA uA'
  by_cases ht : IsTotallyComplex k
  · refine ⟨fun hW φ => ?_, fun _ hW φ =>
      infinitesimalCharacter_eq_sum_of_isWeakInduction C.le hd BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms uA' uA hW φ⟩
    rw [isobaricInfChar_eq_pPart, isobaricInfChar_eq_pPart, arch2T hd BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms BaseChangeAndInduction.Main.p1 BaseChangeAndInduction.Main.wOps
      C hp A A' uA uA' hW φ]
  · obtain ⟨h2, hc⟩ := hO.resolve_left ht
    exact ⟨fun hW φ => im k k' d s σ η C hp h2 hc A A' uA uA' hW φ, fun h => absurd h ht⟩
end UnitaryConverseTheorem.SolubleBaseChangeInduction
