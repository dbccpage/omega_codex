import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.entLocA
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par

theorem eta_n {F : Type} [Field F] [NumberField F] {r : LocalCorrespondence.Rec} {f g : RamanujanSelberg.Form F} {η : Fam F}
    (h : ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r f g η) (v : RamanujanSelberg.Pl F) : η.n = f.n * g.n := by
  obtain ⟨φ, ψ, ψ', ⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, hT⟩ := h
  have h4 := (hT.1 v).1
  rw [h4, h1, h2, h3]

theorem rank_eq {k k' L K : Fld} [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (Tw : Tower2 k) (e : ℕ) (t : Tw.toTower.Dat) (ht : IsMemberWithWeakBaseChange hS Tw e t)
    (SK : RamanujanSelberg.RealIsobaricSum K) (hBC : ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK) : SK.rank = Tw.N := by
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  obtain ⟨f, hf⟩ := ht.1
  have hfin := over_finite (k := k) (K := K) Tw.S
  have : Infinite (RamanujanSelberg.Pl K) := ArtinGaloisProofs.e_e51.infinite_places₄ K
  obtain ⟨w, hw1, hw2⟩ := (hBC.and hfin.eventually_cofinite_notMem).exists
  have hw3 : w.under (𝓞 k) ∉ Tw.S := hw2
  obtain ⟨b, hb, ha⟩ := hw1 ⟨w.under (𝓞 k), hw3⟩ rfl
  have hc := congrArg Multiset.card ha
  rw [Multiset.card_map, (hf.2.2.1 ⟨w.under (𝓞 k), hw3⟩).1, hf.1.1, Multiset.card_sum] at hc
  rw [hc, RamanujanSelberg.RealIsobaricSum.rank]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.card_map, (hb i).1]

end ArtinGaloisProofs.entLocA
