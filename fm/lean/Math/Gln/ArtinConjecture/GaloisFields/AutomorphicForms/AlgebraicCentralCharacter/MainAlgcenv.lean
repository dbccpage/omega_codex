import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.AlgebraicCentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.AlgebraicCentralCharacter.RegularAlgebraicSumAlgcenv
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.AlgebraicCentralCharacter.MemberCharactersAlgcenv
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.SystemAlgebraicCentralCharacter
open ArtinGalois.Fam

theorem main {B : Base} (D : Datum B) (Sb : RamanujanSelberg.RealIsobaricSum D.K) (S : Set (RamanujanSelberg.Pl D.K)) (hSf : S.Finite)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hsys : ArtinGalois.CuspidalCohomologyInputs.IsoSys D Sb S A) (Bi : AutomorphicTensorProduct.Isob D.K)
    (hra : ∀ π ∈ Bi, (π.f.twAbs (((D.N : ℂ) - π.rk) / 2)).IsRegularAlgebraic)
    (hB : ∀ w ∉ S, AutomorphicTensorProduct.SphI Bi w ∧ AutomorphicTensorProduct.satI Bi w = A w) : AlgCen Sb := by
  obtain ⟨-, hsph, hsat⟩ := hsys
  have E : Finset.univ.val.map (ArtinGaloisProofs.RealExponentMultiplicityOne.mem Sb) = Bi.map (fun π : AutomorphicTensorProduct.CF D.K => π.1) := by
    refine RankinSelbergTheory.GammaVerticalStrips.multiset_eq_of_eventually_sum_sm_eq RankinSelbergTheory.Main.part _ _ _ rfl (fun x hx => ?_) ?_
    · rcases Multiset.mem_add.1 hx with hx | hx
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
        exact (Sb.f i).pos
      · obtain ⟨π, -, rfl⟩ := Multiset.mem_map.1 hx
        exact π.2
    · filter_upwards [hSf.eventually_cofinite_notMem, eventually_all.2 (ArtinGaloisProofs.RealExponentMultiplicityOne.eventually_sm_mem_eq_map_satake Sb hsph)] with v hv hb
      obtain ⟨hs, he⟩ := hB v hv
      obtain ⟨b, b1, b2⟩ := hsat v hv
      have l : (Finset.univ.val.map fun i => RankinSelbergTheory.GammaVerticalStrips.sm (ArtinGaloisProofs.RealExponentMultiplicityOne.mem Sb i) v).sum = A v := by
        rw [b2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb i, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq (Sb.f i) (b1 i)]
      rw [Multiset.map_map, Multiset.map_map]
      refine l.trans (he.symm.trans ?_)
      show (Bi.map fun π => AutomorphicTensorProduct.sat (π.f.loc v)).sum = _
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun π hπ => (sm_eq_sat_of_sph π.f π.2 (hs π hπ)).symm)
  intro i
  refine ⟨hsph i, ?_⟩
  have hmem : ArtinGaloisProofs.RealExponentMultiplicityOne.mem Sb i ∈ Bi.map (fun π : AutomorphicTensorProduct.CF D.K => π.1) :=
    E ▸ Multiset.mem_map_of_mem (ArtinGaloisProofs.RealExponentMultiplicityOne.mem Sb) (Finset.mem_univ_val i)
  obtain ⟨π, hπ, e⟩ : ∃ π : AutomorphicTensorProduct.CF D.K, π ∈ Bi ∧ π.1 = ArtinGaloisProofs.RealExponentMultiplicityOne.mem Sb i := Multiset.mem_map.1 hmem
  obtain ⟨m, hm⟩ := two_dvd (n := π.rk) D.N B.hp
  obtain ⟨ρ, hρ, hev⟩ := cen B.iC π.2 π.f (((D.N : ℂ) - π.rk) / 2) m (by linear_combination -hm / 2) (hra π hπ)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hev, hSf.eventually_cofinite_notMem, ArtinGaloisProofs.RealExponentMultiplicityOne.eventually_sm_mem_eq_map_satake Sb hsph i] with w hw hwS hb P f b hP hu hf hsb
  obtain ⟨hs, -⟩ := hB w hwS
  rw [hw (hs π hπ) P f hP hu hf, ← sm_eq_sat_of_sph π.f π.2 (hs π hπ)]
  have e' : (⟨π.rk, π.f⟩ : RankinSelbergTheory.GammaVerticalStrips.CuspAnyRank D.K) = ArtinGaloisProofs.RealExponentMultiplicityOne.mem Sb i := e
  rw [e', hb, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq (Sb.f i) hsb]

end ArtinGaloisProofs.SystemAlgebraicCentralCharacter

theorem ArtinGalois.CuspidalCohomologyInputs.algCenVOf_holds : ArtinGalois.CuspidalCohomologyInputs.AlgCenVOf := by
  unfold ArtinGalois.CuspidalCohomologyInputs.AlgCenVOf ArtinGalois.Fam.AlgCenInV
  intro hP B D wt V _ _ σ hσ U Uw S A i Sb hLev hGE hsys
  have hc : ∀ w ∉ S, (A w).card = D.N := fun w hw => (ArtinGaloisProofs.SystemAlgebraicCentralCharacter.isobaric_satake_card_eq_rank₂ Sb (hsys.2.2 w hw)).trans hsys.1
  obtain ⟨Bi, hra, hB⟩ := ArtinGaloisProofs.SystemAlgebraicCentralCharacter.wit D hP wt σ hσ U Uw S A i hLev hc hGE
  exact ArtinGaloisProofs.SystemAlgebraicCentralCharacter.main D Sb S hLev.2.1 A hsys Bi hra hB
