import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.CrystallineAboveP
set_option autoImplicit false
set_option maxHeartbeats 800000
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField Classical Topology Matrix
noncomputable section
namespace ArtinGaloisProofs.B3pre2

theorem approx_p {p : ℕ} [Fact p.Prime] (h53 : PropB5_3) {b κ : ℕ} (hb : p = 2 * b + 1) {k : Fld} {P : Ideal Zb}
    {U U' : Rep p p} (hat : IsPadicPlace p k P) (hκ : 0 < κ) (h1 : IsPotentiallyCrystallineAt k P U) (h2 : IsPotentiallyCrystallineAt k P U')
    (s1 : ∀ j, Ind j P → ∀ γ, HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j U) γ (stepWeights b κ))
    (s2 : ∀ j, Ind j P → ∀ γ, HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j U') γ (stepWeights b κ))
    (sb : ArtinGalois.BEnd.SameBreaks k P κ U U') : Approx k P U U' := by
  subst hb
  exact h53 _ b κ k P U U' hat hκ h1 h2 s1 s2 sb

theorem ht_move {n : ℕ} {p : ℕ} [Fact p.Prime] {H H' : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} (X : GL (Fin n) (PadicAlgClosure p))
    (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) (e : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) (hd : IsDeRhamLocalRep H ρ)
    {γ : Γ p} {M : Multiset ℤ} (h : HasHodgeTateWeightMultiset H ρ γ M) : HasHodgeTateWeightMultiset H' ρ' γ M :=
  (((ArtinGaloisProofs.BreakOnComponent.res1 X o le e).2.2.1 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n H ρ hd)).2 γ M).1 h

end ArtinGaloisProofs.B3pre2
