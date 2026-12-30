import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.TwistComparison
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.InducibleLayer
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.GaloisClosure
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.InductionRestriction
set_option autoImplicit false
open NumberField
open DworkFamily.St (Fld Qb)
noncomputable section
namespace ArtinGaloisProofs.WeakInductionGalois

theorem real_or_complex (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    IsTotallyReal K ∨ IsTotallyComplex K := by
  by_cases h : ∃ w : InfinitePlace K, w.IsReal
  · obtain ⟨w, hw⟩ := h
    refine Or.inl ⟨fun v => ?_⟩
    obtain ⟨s, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (K := K) (k := ℚ)
      (w := w) (w' := v) (Subsingleton.elim _ _)
    exact InfinitePlace.isReal_smul_iff.2 hw
  · exact Or.inr ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.1 fun hv => h ⟨v, hv⟩⟩

theorem admissible (K : Type) [Field K] [NumberField K] [IsTotallyReal K] : SolubleTowers.Admissible K := by
  refine ⟨⊤, K, inferInstance, inferInstance, Algebra.id K, inferInstance, ?_, ?_⟩
  · exact IsGalois.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId (⊤ : Subfield K) K)
      ⟨Subtype.val_injective, fun x => ⟨⟨x, Subfield.mem_top x⟩, rfl⟩⟩)
  · have : Subsingleton Gal(K/(⊤ : Subfield K)) := ⟨fun f g => AlgEquiv.ext fun x =>
      (f.commutes ⟨x, Subfield.mem_top x⟩).trans (g.commutes ⟨x, Subfield.mem_top x⟩).symm⟩
    infer_instance

theorem layer_ind (hA : ArtinGalois.E.SingleFormBaseChange) (hB : ArtinGalois.BEnd.TheoremB0_3') (K : Fld) [NumberField K]
    (hK : ArtinGalois.Aut.Layer K) (σ : RamanujanSelberg.Form K) (hs : ArtinGalois.Aut.Sph σ.φ) (ht : ArtinGalois.E.HasTowerBaseChanges σ) :
    ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, ArtinGalois.Aut.WeakInd σ S := by
  have hg := ArtinGaloisProofs.top_w.finGal_closure K
  have := hg.2
  exact hA _ K hg.1 inferInstance K.le_normalClosure (hB _ K hg K.le_normalClosure hK) σ hs ht

end ArtinGaloisProofs.WeakInductionGalois

theorem ArtinGalois.GaloisBaseChangeReductions.galoisInducibilityReduction_holds : ArtinGalois.GaloisBaseChangeReductions.GaloisInducibilityReduction := by
  unfold ArtinGalois.GaloisBaseChangeReductions.GaloisInducibilityReduction ArtinGalois.ConverseMainTheoremsReduction.GaloisInducibilityHypothesis
  intro hb hA hB
  refine ⟨fun K _ hgal σ hs => ?_, fun K _ hK χ hs hn => ?_⟩
  · have := ArtinGaloisProofs.BaseChangeFibres.isGalois_rat_of_galois_over_rat hgal
    have hF : IsTotallyComplex K ∨ SolubleTowers.Admissible K := by
      rcases ArtinGaloisProofs.WeakInductionGalois.real_or_complex K with h | h
      · exact Or.inr (ArtinGaloisProofs.WeakInductionGalois.admissible K)
      · exact Or.inl h
    exact ArtinGaloisProofs.WeakInductionGalois.layer_ind hA hB K (ArtinGalois.Top.kTLayer_holds K inferInstance hgal) σ hs
      ((hb.solC K K hF).2 σ hs)
  · exact ArtinGaloisProofs.WeakInductionGalois.layer_ind hA hB K hK χ hs (hb.towOne K χ hs hn)
