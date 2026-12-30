import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberConductor.TrivialRestriction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.memCondJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem sk_facts (htemperedMember : ArtinGalois.InducedDatumApproximation.TemperedAtUnramifiedPlaces) {k k' L K : DworkFamily.St.Fld} [NumberField k] [IsCMField k] [NumberField K]
    (hS : ArtinGalois.FieldTowers.Setting k k' L K) (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ) (t : Tw.toTower.Dat) (ht : t ∈ Tw.Floor e)
    (SK : RamanujanSelberg.RealIsobaricSum K) (hBC : ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK) : SK.Unitary ∧ SK.rank = Tw.N := by
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  have hS' : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, w.under (𝓞 k) ∉ Tw.S :=
    ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) (Tw.S.finite_toSet.eventually_cofinite_notMem)
  obtain ⟨w, hw, hwS⟩ := (hBC.and hS').exists
  have hsat := hw ⟨w.under (𝓞 k), hwS⟩ rfl
  have ht' := ht
  obtain ⟨f, hf⟩ := ht'
  have hcard : (t ⟨_, hwS⟩).card = Tw.N := by rw [(hf.2.2.1 ⟨_, hwS⟩).1]; exact hf.1.1
  refine ⟨ArtinGaloisProofs.BaseChangeExactness.unitary_of_sat SK hsat ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, htemperedMember k Tw e t ht _ y hy, one_pow]
  · obtain ⟨b, hb, ha⟩ := hsat
    have h1 := congrArg Multiset.card ha
    rw [Multiset.card_map, hcard, Multiset.card_sum] at h1
    rw [h1]
    unfold RamanujanSelberg.RealIsobaricSum.rank
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Multiset.card_map, (hb i).1]
end ArtinGaloisProofs.memCondJ
