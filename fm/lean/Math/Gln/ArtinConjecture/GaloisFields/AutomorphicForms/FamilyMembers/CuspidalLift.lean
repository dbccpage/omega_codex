import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FamilyMembers.SatakeRoots
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.Main
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalDataLift
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyMemberCuspidalLift
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem member_of (Tw : Tower2 k) (i : Fam Tw) (τ : Mem Tw i) : ∃ f, Tw.Member i.1 τ.1 f := by
  obtain ⟨t₀, -, hF⟩ := i.2.2
  exact ((Set.ext_iff.1 hF τ.1).1 τ.2.1).1

theorem dat_eq (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (np : ArtinGalois.BaseChangeIntermediate.NearPar) (f : RamanujanSelberg.Form k) (hsf : ArtinGalois.Aut.Sph f.φ)
    (Tw : Tower2 k) (t : Tw.Dat) (hsat : ∀ w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, RamanujanSelberg.Sat w.1 f.φ (t w))
    (p : (places k).P) (hw : wOf p ∉ Tw.S) :
    normalizedPowerSumDatum f p = ((satAt Tw t (wOf p)).map (· ^ ArtinGalois.AW.Places.deg p)).sum /
      (Real.sqrt (ArtinGalois.AW.Places.deg p * ArtinGalois.AW.Places.nm p) : ℂ) := by
  have e3 : roots f (wOf p) = satAt Tw t (wOf p) := by
    rw [satAt, dif_pos hw]
    exact roots_of_sat tr np f hsf _ _ (hsat ⟨wOf p, hw⟩)
  unfold normalizedPowerSumDatum
  rw [e3, ArtinGaloisProofs.g1true.absNorm_wOf p]
  push_cast
  rfl

theorem off_of {B : ArtinGalois.AW.Places} (S : Finset B.V) (a : B.P → ℂ) (p : B.P) (h : ArtinGalois.AW.Places.pl p ∉ S) :
    ArtinGalois.AW.Places.off S a p = a p := by
  simp [ArtinGalois.AW.Places.off, h]

theorem X_eq (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (hN : Tw.N = 2 * n + 1) (i : Fam Tw) :
    (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).X i = ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ (Tw.N * i.1) := by
  show (Tw.T i.1) ^ (2 * n + 1) = _
  rw [← hN, ArtinGalois.FieldTowers.Tower.T, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, mul_comm]

theorem lift_main (hM : MemShape) (np : ArtinGalois.BaseChangeIntermediate.NearPar) (spanLoc : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (ep : ArtinGalois.BaseChangeLemmaOfInputs.EllPar)
    (sphericalCuspFormTranslate_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (tr : ArtinGalois.AutomorphicAnalyticInputs.Tree) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
    (hk : BaseField k) (n : ℕ) (Tw : Tower2 k) (hN : Tw.N = 2 * n + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ i τ, ∃ π : Form k, ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses.Match T gc Tw n i τ π ∧
      ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ≤ C * (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).X i := by
  refine ⟨(∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ Tw.e₀) * ArtinGaloisProofs.FamilyCount.qInf Tw, ?_, ?_⟩
  · have h2 : (1 : ℝ) ≤ ∏ v ∈ Tw.Sf, RamanujanSelberg.q v ^ Tw.e₀ := by
      calc (1 : ℝ) = ∏ _v ∈ Tw.Sf, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun v _ => one_le_pow₀ (ArtinGaloisProofs.FamilyCount.one_le_q v))
    have h3 := ArtinGaloisProofs.FamilyCount.one_le_qInf Tw
    exact mul_pos (by linarith) (by linarith)
  · intro i τ
    obtain ⟨f, hm⟩ := member_of Tw i τ
    have hsf := ArtinGaloisProofs.FamilyCount.member_sph hm
    let π : Form k := Quotient.mk _ ⟨f, ArtinGaloisProofs.FamilyCount.member_normalizedAndRankLe tr hm⟩
    have hnear : ArtinGalois.Pair.Near f π.out.1 :=
      Setoid.symm (Quotient.mk_out (s := near) (⟨f, ArtinGaloisProofs.FamilyCount.member_normalizedAndRankLe tr hm⟩ : NormalizedSphericalForm k))
    have hg : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
    obtain ⟨hn, hd⟩ := ArtinGaloisProofs.a12_b41.datF_eq_of_near tr np f π.out.1 hsf hg hnear
    refine ⟨π, ⟨?_, ?_⟩, ?_⟩
    · rw [← hn, ArtinGaloisProofs.FamilyCount.member_n hm, hN]; rfl
    · intro p hp
      have hw : wOf p ∉ Tw.S := fun h => hp ((ArtinGaloisProofs.g1true.wOf_mem_iff Tw p).2 h)
      have e1 : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).dat π p = normalizedPowerSumDatum f p := by
        rw [hd]
        exact off_of _ _ p hp
      have e2 : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).tracePowerAtPrime i p ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).ev i τ).2 =
          ((satAt Tw τ.1 (wOf p)).map (· ^ ArtinGalois.AW.Places.deg p)).sum :=
        ArtinGaloisProofs.g1true.trace_eq_satake_power_sum hM hk T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hN i τ p hw
      rw [e1, e2]
      exact dat_eq tr np f hsf Tw τ.1 hm.2.2.1 p hw
    · rw [← cond_near tr np f π.out.1 hsf hg hnear, X_eq T Tw n gc hN i]
      have := cond_le tr ep sphericalCuspFormTranslate_holds spanLoc hm
      unfold ArtinGaloisProofs.FamilyCount.conductorBound at this
      calc ArtinGalois.AutomorphicAnalyticInputs.cond f ≤ _ := this
        _ = _ := by ring

end ArtinGaloisProofs.FamilyMemberCuspidalLift

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.yLift_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.LiftOfConductors := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.LiftOfConductors ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.Lift' ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro hM np spanLoc ep sphericalCuspFormTranslate_holds awc cnd hM' hIn tr sat locB ct e2 fc as k _ _ k' L K _ _ hS T gc hk n Tw hn hN
  exact ArtinGaloisProofs.FamilyMemberCuspidalLift.lift_main hM np spanLoc ep sphericalCuspFormTranslate_holds tr T gc hk n Tw hN
