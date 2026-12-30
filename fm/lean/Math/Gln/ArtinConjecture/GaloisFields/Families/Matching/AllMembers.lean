import Gln.ArtinConjecture.GaloisFields.Statements.Periods.InertDistinction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FamilyMembers.CuspidalLift
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.matchall
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem match_of (hM : MemShape) (np : ArtinGalois.BaseChangeIntermediate.NearPar) (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (hk : BaseField k) (n : ℕ) (Tw : Tower2 k) (hN : Tw.N = 2 * n + 1)
    (i : Fam Tw) (τ : Mem Tw i) : ∃ π : Form k, ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses.Match T gc Tw n i τ π := by
  obtain ⟨f, hm⟩ := ArtinGaloisProofs.FamilyMemberCuspidalLift.member_of Tw i τ
  have hsf := ArtinGaloisProofs.FamilyCount.member_sph hm
  let π : Form k := Quotient.mk _ ⟨f, ArtinGaloisProofs.FamilyCount.member_normalizedAndRankLe tr hm⟩
  have hnear : ArtinGalois.Pair.Near f π.out.1 :=
    Setoid.symm (Quotient.mk_out (s := near) (⟨f, ArtinGaloisProofs.FamilyCount.member_normalizedAndRankLe tr hm⟩ : NormalizedSphericalForm k))
  have hg : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
  obtain ⟨hn, hd⟩ := ArtinGaloisProofs.a12_b41.datF_eq_of_near tr np f π.out.1 hsf hg hnear
  refine ⟨π, ?_, ?_⟩
  · rw [← hn, ArtinGaloisProofs.FamilyCount.member_n hm, hN]; rfl
  · intro p hp
    have hw : wOf p ∉ Tw.S := fun h => hp ((ArtinGaloisProofs.g1true.wOf_mem_iff Tw p).2 h)
    have e1 : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π p = normalizedPowerSumDatum f p := by
      rw [hd]
      exact ArtinGaloisProofs.FamilyMemberCuspidalLift.off_of _ _ p hp
    have e2 : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).tracePowerAtPrime i p ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).ev i τ).2 =
        ((satAt Tw τ.1 (wOf p)).map (· ^ ArtinGalois.AW.Places.deg p)).sum :=
      ArtinGaloisProofs.g1true.trace_eq_satake_power_sum hM hk T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hN i τ p hw
    rw [e1, e2]
    exact ArtinGaloisProofs.FamilyMemberCuspidalLift.dat_eq tr np f hsf Tw τ.1 hm.2.2.1 p hw

end ArtinGaloisProofs.matchall

theorem ArtinGaloisProofs.InertDistinctionMatching.matchAll_holds : ArtinGaloisProofs.InertDistinctionMatching.MatchAll := by
  unfold ArtinGaloisProofs.InertDistinctionMatching.MatchAll ArtinGalois.SliceCentralCharacter.ForallGlobalChoices
  intro hy
  obtain ⟨-, -, -, -, -, -, -, -, hM, -, np, -, tr, -⟩ := hy
  intro k _ _ k' L K _ _ hS T gc hk g n O hn κ Tw hN S hSY i τ
  exact ArtinGaloisProofs.matchall.match_of hM np tr T gc hk n Tw hN i τ
