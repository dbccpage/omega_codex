import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.stepEx
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem tower (hG : IsGalois F K) (hp : (Module.finrank F K).Prime) : SolubleTowers.IsTower F K := by
  refine Relation.ReflTransGen.single ⟨bot_le, ?_, ?_⟩
  · rw [IntermediateField.extendScalars_top]
    exact IsGalois.of_algEquiv (IntermediateField.topEquiv (F := (⊥ : IntermediateField F K)) (E := K)).symm
  · rw [IntermediateField.extendScalars_top, IntermediateField.finrank_top']
    have e := Module.finrank_mul_finrank F (⊥ : IntermediateField F K) K
    rw [IntermediateField.finrank_bot, one_mul] at e
    rwa [e]

theorem bc (hF : IsTotallyComplex F) (hG : IsGalois F K) (hp : (Module.finrank F K).Prime)
    (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : ∃ S : RamanujanSelberg.RealIsobaricSum K, IsSum S ∧ EqAtAlmostAllPlaces (isobaricSumDatum S) (res K (cuspFormDatum f)) := by
  have := hF
  obtain ⟨S, hr, hu, hs, -⟩ := ((CyclicBaseChange.baseChangeC F K).1 (tower hG hp)).2 f
  have hW : WeakBC f S := ⟨hf, hu, hr, Eventually.of_forall fun w a ha => hs w a ha⟩
  have hS : IsSum S := ArtinGaloisProofs.WeakTransferDataEquality.isSum_of_weakBaseChange₂ hW
  exact ⟨S, hS, (ArtinGaloisProofs.WeakTransferDataEquality.weakBaseChange_iff_ae f S hf hS).1 hW⟩

def cat {k : ℕ} (S : Fin k → RamanujanSelberg.RealIsobaricSum K) : RamanujanSelberg.RealIsobaricSum K :=
  ⟨∑ i, (S i).r, fun j => (S (finSigmaFinEquiv.symm j).1).f (finSigmaFinEquiv.symm j).2, fun _ => 0⟩

theorem cat_sum {k : ℕ} {S : Fin k → RamanujanSelberg.RealIsobaricSum K} (h : ∀ i, IsSum (S i)) : IsSum (cat S) :=
  ⟨fun _ => rfl, fun _ => (h _).2 _⟩

theorem datum_sum_eq_sum_of_unitary {E : Type} [Field E] [NumberField E] {S : RamanujanSelberg.RealIsobaricSum E} (hU : S.Unitary) (v : RamanujanSelberg.Pl E) (m : ℕ) :
    isobaricSumDatum S v m = ∑ i, cuspFormDatum (S.f i) v m := by
  simp only [isobaricSumDatum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hU i]
  simp

theorem cat_dat {k : ℕ} {S : Fin k → RamanujanSelberg.RealIsobaricSum K} (h : ∀ i, IsSum (S i)) (v : RamanujanSelberg.Pl K) (m : ℕ) :
    isobaricSumDatum (cat S) v m = ∑ i, isobaricSumDatum (S i) v m := by
  rw [datum_sum_eq_sum_of_unitary (cat_sum h).1]
  simp only [datum_sum_eq_sum_of_unitary (h _).1]
  rw [← Fintype.sum_sigma' (fun i j => cuspFormDatum ((S i).f j) v m)]
  exact finSigmaFinEquiv.symm.sum_comp (fun p : Σ i, Fin (S i).r => cuspFormDatum ((S p.1).f p.2) v m)

end ArtinGaloisProofs.stepEx

theorem ArtinGalois.BoundedStepLemmas.stepEx_holds : ArtinGalois.BoundedStepLemmas.StepEx := by
  unfold ArtinGalois.BoundedStepLemmas.StepEx
  intro F K _ _ _ _ _ hF hG hp A hA
  choose S hS hSd using fun j => ArtinGaloisProofs.stepEx.bc hF hG hp (A.f j) (hA.2 j)
  refine ⟨ArtinGaloisProofs.stepEx.cat S, ArtinGaloisProofs.stepEx.cat_sum hS, ?_⟩
  filter_upwards [Filter.eventually_all.2 hSd] with w hw m hm
  rw [ArtinGaloisProofs.stepEx.cat_dat hS]
  simp only [ArtinGalois.Pair.res]
  rw [ArtinGaloisProofs.stepEx.datum_sum_eq_sum_of_unitary hA.1]
  exact Finset.sum_congr rfl fun j _ => hw j m hm
