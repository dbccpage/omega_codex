import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DeterminantLift.WildCharacterExtension
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DeterminantLift.TwistLift
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DeterminantLift.ProductContinuity
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DeterminantLift.ConstantSeriesContinuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem det_lift {D : Setting p} {j : ℕ} {y : Arc p n} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hN : ¬ p ∣ n + 1)
    (hj : 0 < j) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S) (hg : Good S₀.1 S y) (hl : S.L1) (L : Dom E) (c : Cmp D.K n L)
    (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) [ArtinSoluble.CA.IsCNL (U c S)] (f : U c S →+* Kb p) (hf : IsPowerSeriesPoint y (uSol c S) f)
    (hm : ∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) {m : ℕ} (π : MvPowerSeries (Fin m) L →+* U c S)
    (hπ : Function.Surjective π) (hπC : ∀ a, π (MvPowerSeries.C a) = algebraMap L (U c S) a) :
    ∃ χ : D.K.G → MvPowerSeries (Fin m) L, (∀ g h, χ (g * h) = χ g * χ h) ∧ IsCont (MvPowerSeries (Fin m) L) χ ∧
      (∀ g, π (χ g) = ((uSol c S).x g).det) ∧ (∀ g ∈ inertiaOff D.K.G S.set, χ g = 1) ∧
      ∀ (v : WildPrime D.K) (g : Dec v.1), χ ↑g = MvPowerSeries.C ((c v g).det) := by
  obtain ⟨χ₀, h₀mul, h₀cont, h₀unr, h₀wild⟩ := ArtinAllFieldsProofs.DeterminantCharacterLift.wild_ext S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm
  obtain ⟨θ, hθmul, hθcont, hθπ, hθunr, hθwild⟩ :=
    ArtinAllFieldsProofs.DeterminantCharacterLift.twist_lift S₀ hN hj hy hS hSA hg hl L c hc hd f hf hm π hπ hπC χ₀ h₀mul h₀cont h₀unr h₀wild
  refine ⟨fun g => MvPowerSeries.C (χ₀ g) * θ g, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    simp only [h₀mul, hθmul, map_mul]
    ring
  · exact ArtinAllFieldsProofs.DeterminantCharacterLift.cont_mul _ _ (ArtinAllFieldsProofs.DeterminantCharacterLift.cont_C _ h₀cont) hθcont
  · intro g
    rw [map_mul, hπC, mul_comm]
    exact hθπ g
  · intro g hg'
    simp [h₀unr g hg', hθunr g hg']
  · intro v g
    simp [h₀wild v g, hθwild v g]

end ArtinAllFieldsProofs.SquareZeroLiftDefects
