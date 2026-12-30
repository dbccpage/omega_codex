import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.FreeComplement.Main
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.FreeComplement.Saturation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniversalSolutionDeterminant
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem free_lift {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπ : Function.Surjective π) (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a)
    (ψ : D.K.G → U c S) (hψmul : ∀ g h, ψ (g * h) = ψ g * ψ h) (hψres : ∀ g, ψ g - 1 ∈ maximalIdeal (U c S))
    (hψcont : IsCont (U c S) ψ) (hψunr : ∀ g ∈ inertiaOff D.K.G S.set, ψ g = 1) (hψwild : ∀ (v : WildPrime D.K) (g : Dec v.1), ψ ↑g = 1) :
    ∃ Λ : D.K.G → MvPowerSeries (Fin m) L, (∀ g h, Λ (g * h) = Λ g * Λ h) ∧ IsCont (MvPowerSeries (Fin m) L) Λ ∧
      (∀ g, π (Λ g) = ψ g) ∧ (∀ g ∈ inertiaOff D.K.G S.set, Λ g = 1) ∧ ∀ (v : WildPrime D.K) (g : Dec v.1), Λ ↑g = 1 :=
  ArtinAllFieldsProofs.FreeLiftOfSaturation.free_lift_of hSA hl (ArtinAllFieldsProofs.FreeLiftOfSaturation.sat_of hl (ArtinAllFieldsProofs.FreeLiftOfSaturation.isDeep_of_level hSA)) L c π hπ ψ hψmul hψres hψcont hψunr
    hψwild

end ArtinAllFieldsProofs.UniversalSolutionDeterminant
