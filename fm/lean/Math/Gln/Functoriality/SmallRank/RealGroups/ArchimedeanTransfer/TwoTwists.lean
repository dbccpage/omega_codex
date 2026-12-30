import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.TwistsAndDuals
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.CMCharacterTwists
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
theorem twC (H2 : RankinSelbergTheory.H2) (gl : Glob) : TwistComponentsAgree := by
  intro k _ _ m T l τ z τ' z' hτ hτ'
  refine ⟨H2 k _ τ τ' hτ.1 hτ'.1 fun φ => ((hτ.2.2.1 φ).2.trans (hτ'.2.2.1 φ).2.symm), fun w hw => ?_⟩
  set c := (IsCMField.complexConj k).toRingEquiv
  obtain ⟨e, he⟩ := ((gl k _ τ w (by omega)).2.2.2.2.2.2.2.2.1 c).1
  have tp := splE_aut he
  show SymplecticTransfer.qv (below c.toRingHom w) = SymplecticTransfer.qv w ∧ Cu (localComponentClass τ (below c.toRingHom w)) ∧
    localComponentClass τ' (below c.toRingHom w) = tw (nu (ptV k (below c.toRingHom w)) (z w - z' w)) (localComponentClass τ (below c.toRingHom w))
  have side : ∀ (π : Cusp k (Fin (2 * m + 1))) (y : AutomorphicTensorProduct.Pl k → ℂ), TwZ T l π y →
      localComponentClass π (below c.toRingHom w) = tw (nu _ (-y w)) (mirrorClass (pull e.toRingHom (T.τ0 w))) := fun π y hπ => by
    have g := gl k _ π w (by omega)
    have g' := gl k _ π (below c.toRingHom w) (by omega)
    have e1 := (g.2.2.2.2.2.2.2.2.1 c).2 _ e he
    rw [hπ.2.1, g'.2.2.2.2.2.1, hπ.2.2.2 w hw, tw_pull, nu_pull tp] at e1
    rw [← mirrorClass_mirrorClass (localComponentClass π (below c.toRingHom w)), e1, classDual_twist, nu_neg]
  refine ⟨(AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (over_below c w)).symm, ?_, ?_⟩
  · rw [side τ z hτ]
    exact ((cuspidal_pull_class tp (T.cu w hw).1).dualClass_supercuspidal).tw (nu_cont _)
  · rw [side τ z hτ, side τ' z' hτ', tw_tw, ← nu_add]; congr 2; ring
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
open ComplexEmbedding (conjugate)
theorem card_complexParam (I : T.LocInf) {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (w : CP K) :
    Multiset.card (π.parC w) = n := by
  obtain ⟨a, -, e, -⟩ := (((I K n π).2 w).1 (π.parC w)).2 rfl
  rw [e]; simp
theorem card_embeddingParam (I : T.LocInf) {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
    (π : Cusp K (Fin n)) (ψ : K →+* ℂ) : Multiset.card (π.parameterAtEmbedding ψ) = n := by
  rw [embeddingParam_eq_ite₂ π ψ (wOf ψ) rfl]; split_ifs <;> simp [negateWeights₃, card_complexParam I]
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem card_isobaricEmbeddingParam (I : T.LocInf) [IsTotallyComplex k] (A : Isob k) (ψ : k →+* ℂ) : Multiset.card (pE A ψ) = rank A := by
  unfold pE rank; rw [Multiset.card_bind]; congr 1; exact Multiset.map_congr rfl fun π _ => card_embeddingParam I π.f ψ
theorem card_isobaricComplexParam (I : T.LocInf) (A : Isob k) (w : CP k) : Multiset.card (complexPlaceParameters A w) = rank A := by
  unfold complexPlaceParameters rank; rw [Multiset.card_bind]; congr 1; exact Multiset.map_congr rfl fun π _ => card_complexParam I π.f w
theorem isobaricEmbeddingParam_embedding (A : Isob k) (w : CP k) : pE A w.1.embedding = complexPlaceParameters A w := by
  unfold pE complexPlaceParameters; exact Multiset.bind_congr fun π _ => embeddingParam_embedding₂ π.f w
theorem nsmul_cancel {d : ℕ} (hd : 0 < d) {X Y : Multiset (ℤ × ℂ)} (h : d • X = d • Y) : X = Y := by
  ext x; have := congrArg (Multiset.count x) h
  simp only [Multiset.count_nsmul] at this
  exact Nat.eq_of_mul_eq_mul_left hd this
variable {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem unitary_twistOrbit (C : CycExt k k' d s σ η) (hd : d.Prime) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (twistOrbitSum η d A) :=
  fun π hπ => by
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hπ
    obtain ⟨π0, h0, rfl⟩ := Multiset.mem_map.1 hj
    exact (uA π0 h0).tw (unitary_cyclicChar_pow C hd j)
theorem sig_pow_fix (C : CycExt k k' d s σ η) (j : ℕ) (a : k) : (σ ^ j) (incl C.le a) = incl C.le a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ]; show (σ ^ j) (σ (incl C.le a)) = _; rw [cyc_fix C a, ih]
theorem pE_eq_pC_of_comp_eq_embedding (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (P1h : P1) (WO : WeakLiftFormalProperties) [IsCMField k]
    [IsTotallyComplex k'] (C : CycExt k k' d s σ η) (hd : d.Prime) {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A)
    (uA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le A A') (w : CP k) (ψ0 : k' →+* ℂ) (h0 : ψ0.comp (incl C.le) = w.1.embedding) :
    pE A' ψ0 = complexPlaceParameters A w := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨hcj, -, -, -, hwai⟩ := (P1h k k' d s σ η C hd A A A' A' uA uA uA' uA').1 hW
  have hrk : rank A' = rank A := ((WO k k' C.le A A A' A').2 hW).2.1
  obtain ⟨hp, hq⟩ := pPart_qPart_eq_of_isWeakInduction₂ C.le LG gl FE G MS uA' (unitary_twistOrbit C hd uA) hwai w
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
end BaseChangeAndInduction.Ar
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct Ar InfinitePlace
open ComplexEmbedding (conjugate)
theorem archimedean_embeddingParam_weakBaseChange (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (P1h : P1) (WO : WeakLiftFormalProperties) :
    Cyc fun k k' _ _ _ _ _ _ C => IsCMField k → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
      WBC C.le A A' → ∀ φ, pE A' φ = pE A (φ.comp (incl C.le)) := by
  intro k k' _ _ d s σ η C hd hCM A A' uA uA' hW φ'
  let _ := (incl C.le).toAlgebra
  have : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  have key := pE_eq_pC_of_comp_eq_embedding LG gl FE G MS P1h WO C hd uA uA' hW (wOf (φ'.comp (incl C.le)))
  rcases embedding_mk_eq (φ'.comp (incl C.le)) with e | e
  · have e' : (wOf (φ'.comp (incl C.le))).1.embedding = φ'.comp (incl C.le) := e
    rw [key φ' e'.symm, ← isobaricEmbeddingParam_embedding, e']
  · have e' : (wOf (φ'.comp (incl C.le))).1.embedding = conjugate (φ'.comp (incl C.le)) := e
    have := key (conjugate φ') (by rw [conj_comp, e'])
    rw [isobaricEmbeddingParam_conjugate, ← isobaricEmbeddingParam_embedding, e', isobaricEmbeddingParam_conjugate] at this
    rw [← negMultiset_negMultiset (pE A' φ'), this, negMultiset_negMultiset]
theorem arch (H2 : RankinSelbergTheory.H2) (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (P1h : P1) (WO : WeakLiftFormalProperties) :
    Arch :=
  ⟨sameInf_of_infChar_eq_and_infChar_eq_pPart H2, archimedean_embeddingParam_weakBaseChange LG gl FE G MS P1h WO⟩
theorem infChar_baseChange_and_induction (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (P1h : P1) (WO : WeakLiftFormalProperties) : InfinitesimalCharacterOfLifts := by
  intro k k' _ _ d s σ η C hd hCM A A' uA uA'
  refine ⟨fun hW φ => ?_, fun hW φ => inf_ind LG gl FE G MS C.le uA' uA hW φ⟩
  rw [isobaricInfChar_eq_pPart, isobaricInfChar_eq_pPart, archimedean_embeddingParam_weakBaseChange LG gl FE G MS P1h WO k k' d s σ η C hd hCM A A' uA uA' hW φ]
end BaseChangeAndInduction
end
end
section
end
