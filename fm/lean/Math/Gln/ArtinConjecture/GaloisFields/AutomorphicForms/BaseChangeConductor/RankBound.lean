import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.StandardAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.Alternants
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.BaseChangeConductorBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par

theorem isobaric_satake_card {F : Type} [Field F] [NumberField F] (SK : RamanujanSelberg.RealIsobaricSum F) (w : RamanujanSelberg.Pl F) (a : Multiset ℂ)
    (h : SK.HasIsobaricSatakeParameters w a) : a.card = ∑ i, (SK.f i).n := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [Multiset.card_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.card_map]
  exact (hb i).1

theorem rankinSelbergFamily_rank {F : Type} [Field F] [NumberField F] (r : LocalCorrespondence.Rec) (f g : RamanujanSelberg.Form F) (η : Fam F)
    (h : ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r f g η) : η.n = f.n * g.n := by
  obtain ⟨φ, ψ, ψ', ⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, hT, -⟩ := h
  have : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v⟩ := (inferInstance : Nonempty (RamanujanSelberg.Pl F))
  have := (hT v).1
  rw [this, h1, h2, h3]

theorem rank_sum {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (Tw : Tower2 k) (e : ℕ) (t : Tw.toTower.Dat) (ht : IsMemberWithWeakBaseChange hS Tw e t)
    (SK : RamanujanSelberg.RealIsobaricSum K) (hbc : ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK) : ∑ j, (SK.f j).n = Tw.N := by
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  have hA := Filter.eventually_cofinite.1 hbc
  have hB : {w : RamanujanSelberg.Pl K | w.under (𝓞 k) ∈ (Tw.S : Set (RamanujanSelberg.Pl k))}.Finite := by
    refine (Tw.S.finite_toSet.biUnion fun v _ =>
      @Set.toFinite _ {w : RamanujanSelberg.Pl K | w.under (𝓞 k) = v} (ArtinGaloisProofs.e_e51.finite_over v)).subset ?_
    intro w hw
    exact Set.mem_biUnion hw rfl
  have : Infinite (RamanujanSelberg.Pl K) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨w, hw⟩ := (hA.union hB).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hw
  obtain ⟨hw1, hw2⟩ := hw
  have hsat := hw1 ⟨w.under (𝓞 k), hw2⟩ rfl
  rw [← isobaric_satake_card SK w _ hsat, Multiset.card_map]
  obtain ⟨f, hf⟩ := ht.1
  rw [(hf.2.2.1 ⟨w.under (𝓞 k), hw2⟩).1, hf.1.1]

theorem sum_comp_injective_le_sum {K : Type} [Field K] [NumberField K] (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r)
    (hc : Function.Injective c) (g : Fin SK.r → ℕ) : ∑ i, g (c i) ≤ ∑ j, g j := by
  calc ∑ i, g (c i) = ∑ j ∈ Finset.univ.image c, g j := by
        rw [Finset.sum_image fun a _ b _ h => hc h]
    _ ≤ ∑ j, g j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem rank_half {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (Tw : Tower2 k) (e : ℕ) (t : Tw.toTower.Dat) (ht : IsMemberWithWeakBaseChange hS Tw e t)
    (SK : RamanujanSelberg.RealIsobaricSum K) (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (r : LocalCorrespondence.Rec) (Bv : RamanujanSelberg.Form K)
    (hc : Function.Injective c) (hbc : ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK)
    (hη : ∀ i, ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) Bv (η i)) : ∑ i, (η i).n ≤ Tw.N * Bv.n := by
  calc ∑ i, (η i).n = ∑ i, (SK.f (c i)).n * Bv.n := Finset.sum_congr rfl fun i _ => rankinSelbergFamily_rank r _ _ _ (hη i)
    _ ≤ ∑ j, (SK.f j).n * Bv.n := sum_comp_injective_le_sum SK m c hc (fun j => (SK.f j).n * Bv.n)
    _ = Tw.N * Bv.n := by rw [← Finset.sum_mul, rank_sum hS Tw e t ht SK hbc]

end ArtinGaloisProofs.BaseChangeConductorBound
