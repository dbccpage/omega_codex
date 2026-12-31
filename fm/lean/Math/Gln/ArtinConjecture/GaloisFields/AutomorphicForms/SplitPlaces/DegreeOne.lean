import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part02
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanSeparation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.PlaceComparison
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeInductionRestriction
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceBaseChange

theorem not_isReal_of_ringHom {k K : Type} [Field k] [Field K] (f : k →+* K) (hk : ∀ φ : k →+* ℂ, ¬ ComplexEmbedding.IsReal φ)
    (φ : K →+* ℂ) : ¬ ComplexEmbedding.IsReal φ := fun h => hk _ (h.comp f)

theorem isTotallyComplex_of_not_isReal {k : Type} [Field k] (hk : ∀ φ : k →+* ℂ, ¬ ComplexEmbedding.IsReal φ) : IsTotallyComplex k :=
  ⟨fun w => by rw [← InfinitePlace.mk_embedding w, InfinitePlace.isComplex_mk_iff]; exact hk _⟩

theorem not_isReal_of_isTotallyComplex {k : Type} [Field k] [IsTotallyComplex k] (φ : k →+* ℂ) : ¬ ComplexEmbedding.IsReal φ :=
  InfinitePlace.isComplex_mk_iff.1 (IsTotallyComplex.isComplex (InfinitePlace.mk φ))

theorem abs_re_exponent_lt_half₂ {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsTotallyComplex k] {A : AutomorphicTensorProduct.Isob k} (uA : AutomorphicTensorProduct.Unit A) (φ : k →+* ℂ) :
    ∀ x ∈ BaseChangeAndInduction.pE A φ, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨π, hπ, hx⟩ := Multiset.mem_bind.1 hx
  have hnr : ¬ (InfinitePlace.mk φ).IsReal := by
    rw [InfinitePlace.isReal_mk_iff]; exact not_isReal_of_isTotallyComplex φ
  have key : ∃ y ∈ π.f.parC ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hnr⟩, y.2 = x.2 := by
    unfold AutomorphicRepresentationsGL.Cusp.parameterAtEmbedding at hx
    rw [dif_neg hnr] at hx
    split_ifs at hx
    · exact ⟨x, hx, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact ⟨y, hy, rfl⟩
  obtain ⟨y, hy, hxy⟩ := key
  rw [← hxy]
  exact TotallyRealFunctoriality.RealPlaceInduction.small_co RankinSelbergTheory.H.MS_holds uA _ y (Multiset.mem_bind.2 ⟨π, hπ, hy⟩)

theorem pE_base_change (pq : CyclicBaseChange.C.SmallParametersDetermined) {k0 k1 : CharactersWithLocalConditions.Fld} [NumberField k0] [NumberField k1] [IsTotallyComplex k0]
    [IsTotallyComplex k1] {d : ℕ} {t : CharactersWithLocalConditions.G} {τ : k1 ≃+* k1} {η : AutomorphicRepresentationsGL.Hecke k0} (C : AutomorphicRepresentationsGL.CycExt k0 k1 d t τ η)
    (hd : d.Prime) (A : AutomorphicTensorProduct.Isob k0) (B : AutomorphicTensorProduct.Isob k1) (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (w : AutomorphicTensorProduct.WBC C.le A B)
    (φ : k1 →+* ℂ) : BaseChangeAndInduction.pE B φ = BaseChangeAndInduction.pE A (φ.comp (AutomorphicRepresentationsGL.incl C.le)) := by
  have I := (ClosedImplications.SO.M.infO ModusPonensForm.ga1 k0 k1 d t τ η C hd (Or.inl inferInstance) A B uA uB).1 w
  have h1 : AutomorphicRepresentationsGL.pz (BaseChangeAndInduction.pE B φ) = AutomorphicRepresentationsGL.pz (BaseChangeAndInduction.pE A (φ.comp (AutomorphicRepresentationsGL.incl C.le))) := by
    rw [← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, ← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, I]
  have h2 : AutomorphicRepresentationsGL.antiholomorphicExponents (BaseChangeAndInduction.pE B φ) = AutomorphicRepresentationsGL.antiholomorphicExponents (BaseChangeAndInduction.pE A (φ.comp (AutomorphicRepresentationsGL.incl C.le))) := by
    rw [← BaseChangeAndInduction.Ar.pPart_negWeight, ← BaseChangeAndInduction.Ar.pPart_negWeight, ← BaseChangeAndInduction.Ar.isobaricEmbeddingParam_conjugate, ← BaseChangeAndInduction.Ar.isobaricEmbeddingParam_conjugate, ← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, ← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, I,
      ComplexEmbedding.conjugate_comp]
  refine pq.1 _ _ (fun x hx => ?_) h1 h2
  rcases Multiset.mem_add.1 hx with h | h
  · exact abs_re_exponent_lt_half₂ uB φ x h
  · exact abs_re_exponent_lt_half₂ uA _ x h

theorem split_of (I : AutomorphicTensorProduct.In) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {k0 k1 : CharactersWithLocalConditions.Fld} [NumberField k0] [NumberField k1] [Algebra k0 k1] {d : ℕ} {t : CharactersWithLocalConditions.G} {τ : k1 ≃+* k1}
    {η : AutomorphicRepresentationsGL.Hecke k0} (C : AutomorphicRepresentationsGL.CycExt k0 k1 d t τ η) (hd : d.Prime) (hinc : RamanujanSelberg.Inc k0 k1) (s : k0 ≃+* F) (σ : k1 ≃+* K)
    (hc : ∀ x, σ (algebraMap k0 k1 x) = algebraMap F K (s x)) (w : RamanujanSelberg.Pl K)
    (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hf : w.asIdeal.inertiaDeg (𝓞 F) = 1) :
    AutomorphicTensorProduct.SplitIn C.le (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F))) ∧ AutomorphicTensorProduct.und C.le (AutomorphicRepresentationsGL.plE σ w) = AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)) := by
  have P := SolubleTowers.plD I k0 k1 C.le hinc
  have hu : AutomorphicTensorProduct.und C.le (AutomorphicRepresentationsGL.plE σ w) = AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)) := (P.1 _).1.trans (AutomorphicRepComparison.SatakeInductionRestriction.plE_under_eq_plE_under s σ hc w)
  refine ⟨?_, hu⟩
  by_contra ns
  obtain ⟨u, hu'⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd _).1 ns
  have memov := (AutomorphicTensorProduct.places k0 k1 d t τ η C hd (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)))).1
  have eq_w : ∀ x : AutomorphicTensorProduct.Pl k1, AutomorphicTensorProduct.und C.le x = AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)) → x = AutomorphicRepresentationsGL.plE σ w := fun x hx => by
    have a := (memov x).2 hx
    have b := (memov _).2 hu
    rw [hu', Finset.mem_singleton] at a b
    rw [a, b]
  have unr := (P.2.2.1 _ (fun x hx => by
    rw [eq_w x ((P.1 x).1.trans hx), AutomorphicRepComparison.SatakeInductionRestriction.ramificationIdx_plE s σ hc, he])).1
  have hset : {x | AutomorphicTensorProduct.und C.le x = AutomorphicRepresentationsGL.plE s (w.under (𝓞 F))} = {AutomorphicRepresentationsGL.plE σ w} :=
    Set.ext fun x => ⟨eq_w x, fun h => (Set.mem_singleton_iff.1 h) ▸ hu⟩
  rw [AutomorphicTensorProduct.UnrIn, hset, finsum_mem_singleton, (P.1 _).2, AutomorphicRepComparison.SatakeInductionRestriction.inertiaDeg_plE s σ hc, hf, AutomorphicTensorProduct.relfinrank_cyc C hd] at unr
  exact hd.one_lt.ne unr

end ArtinGaloisProofs.SplitPlaceBaseChange
