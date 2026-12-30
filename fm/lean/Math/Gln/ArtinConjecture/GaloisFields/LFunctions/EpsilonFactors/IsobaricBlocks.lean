import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.TwistHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricSums.TwistExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.UnitarySumParameters
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonOfTwist
open DworkFamily.St (Fld)

theorem ps_tw (a : Multiset ℂ) (q t : ℝ) (m : ℕ) :
    ArtinGalois.Pair.ps (a.map fun z => (q : ℂ) ^ (((-t : ℝ) : ℂ) * I) * z) m =
      ArtinGalois.Pair.ps a m * (q : ℂ) ^ (-((t : ℂ) * I * (m : ℂ))) := by
  rw [ArtinGaloisProofs.AdmissiblePointExistence.ps_smul, mul_comm, ← Complex.cpow_nat_mul]
  congr 2
  push_cast
  ring

theorem formCoefficient_twist_neg {k : Fld} [NumberField k] (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) (t : ℝ) :
    ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ m : ℕ, ArtinGalois.Pair.cuspFormDatum (ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist f (-t)) v m =
      ArtinGalois.Pair.cuspFormDatum f v m * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-((t : ℂ) * I * (m : ℂ))) := by
  filter_upwards [hf, ArtinGaloisProofs.AdmissiblePointExistence.eventually_satake_twist₂ f (-t)] with v ⟨a0, ha0⟩ htw m
  unfold ArtinGalois.Pair.cuspFormDatum
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ (htw a0 ha0), ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha0, ps_tw]

section blk
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : ArtinGalois.FieldTowers.Setting k k' L K}

theorem blocks {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {r : ℕ} (c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r) (t : Fin c.1 → ℝ)
    (S : RamanujanSelberg.RealIsobaricSum k) (hP : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsPt c t S) :
    ∃ e : Fin S.r ≃ Fin c.1, ∀ i, ArtinGalois.AutomorphicAnalyticInputs.Tw (c.2.1 (e i)).out.1 (S.f i) (t (e i)) := by
  let F : Fin c.1 → RamanujanSelberg.Form k := fun a => (c.2.1 a).out.1
  have hF : ∀ a, ArtinGalois.Aut.Sph (F a).φ := fun a => (c.2.1 a).out.2.1
  have hS : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ := hP.1.2
  let S₀ : RamanujanSelberg.RealIsobaricSum k := ⟨c.1, fun a => ArtinGaloisProofs.AdmissiblePointExistence.unitaryDetTwist (F a) (-(t a)), fun _ => 0⟩
  have hS₀ : ∀ a, ArtinGalois.Aut.Sph (S₀.f a).φ := fun a => ArtinGaloisProofs.AdmissiblePointExistence.spherical_twist₂ _ _ (hF a)
  have hA : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum S) (ArtinGalois.Pair.isobaricSumDatum S₀) := by
    filter_upwards [hP.2.2, eventually_all.2 hS, eventually_all.2 fun a => formCoefficient_twist_neg (F a) (hF a) (t a),
      eventually_all.2 hF] with w ⟨_, b, hb, hps⟩ hSw htw hFw
    intro m hm
    rw [← ArtinGaloisProofs.RealExponentMultiplicityOne.ps_tot, ← (ArtinGaloisProofs.StrongMultiplicityOneUnitarySums.sumSatake_iff_eq_total S hS hSw b).1 hb, hps m hm]
    unfold ArtinGalois.Pair.isobaricSumDatum
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := htw a m
    have h2 : ArtinGalois.Pair.cuspFormDatum (F a) w m = ArtinGalois.Pair.ps (ArtinGalois.PW.roots (F a) w) m := by
      unfold ArtinGalois.Pair.cuspFormDatum
      rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ (ArtinGaloisProofs.AdmissiblePointExistence.roots_sat _ _ (hFw a))]
    simp only [S₀, zero_mul, neg_zero, Real.rpow_zero, Complex.ofReal_one, one_mul]
    rw [h1, h2, mul_comm]
  obtain ⟨e, he⟩ := ArtinGaloisProofs.RealExponentMultiplicityOne.strong_multiplicity_one_isobaric S S₀ hS hS₀ hA
  refine ⟨e, fun i => ?_⟩
  filter_upwards [(he i).2, formCoefficient_twist_neg (F (e i)) (hF (e i)) (t (e i))] with v hN hv m hm
  rw [hN m hm]
  exact hv m

end blk
end ArtinGaloisProofs.EpsilonOfTwist
