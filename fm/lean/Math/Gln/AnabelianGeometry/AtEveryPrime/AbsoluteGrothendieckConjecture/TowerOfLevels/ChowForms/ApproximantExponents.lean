import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.ApproximantExponents
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem approximantExponent_iota0_eq_zero_atEveryPrime (Φ : ApAtEveryPrime A) (t : ℕ) : ∀ l b, Φ.e t l (Φ.ι0 l b) = 0
  | 0, b => Φ.e0 t b
  | l + 1, b => by
    change Φ.e t (l + 1) ((Φ.s l).ι (Φ.ι0 l b)) = 0
    rw [Φ.eι]
    exact approximantExponent_iota0_eq_zero_atEveryPrime Φ t l b

theorem yy_largeWeight_atEveryPrime (Φ : ApAtEveryPrime A) (t : ℕ) : ∀ l j, j ∉ Set.range (Φ.ι0 l) → t ≤ Φ.e t l j
  | 0, j, h => absurd ⟨j, rfl⟩ h
  | l + 1, j, h => by
    by_cases hj : j ∈ Set.range (Φ.s l).ι
    · obtain ⟨j', rfl⟩ := hj
      rw [Φ.eι]
      refine yy_largeWeight_atEveryPrime Φ t l j' fun ⟨b, hb⟩ => h ⟨b, ?_⟩
      change (Φ.s l).ι (Φ.ι0 l b) = _
      rw [hb]
    · exact Φ.big t l j hj

def baseLevelHyperplane₃AtEveryPrime (Φ : FamAtEveryPrime A) (l : ℕ) (i : Φ.J l) : Φ.C 0 :=
  ∑ b, (Φ.z 0).G.θ b * algebraMap ℂ_[p] (Φ.C 0) ((Pi.single (Φ.ι0 l b) (1 : ℂ_[p]) : Φ.J l → ℂ_[p]) i)

theorem sum_baseLevelHyperplane_mul₃_atEveryPrime (Φ : FamAtEveryPrime A) (l : ℕ) (y : Φ.J l → Φ.C 0) :
    ∑ i, baseLevelHyperplane₃AtEveryPrime Φ l i * y i = ∑ b, (Φ.z 0).G.θ b * y (Φ.ι0 l b) := by
  simp only [baseLevelHyperplane₃AtEveryPrime, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (Φ.ι0 l b)]
  · simp
  · intro i _ hi
    simp [Pi.single_apply, hi]
  · simp

theorem chAt_baseLevelHyperplane_ne_zero₃_atEveryPrime (hI : InAtEveryPrime p) (Φ : FamAtEveryPrime A) (l : ℕ) (δ : ℕ) (Ch : BigradedPolynomial p ((Φ.M l).d + 1)) (hF : SplitsOnHyperplanes p (Φ.C 0) δ Ch)
    (hB : ∀ y : Φ.J l → ℂ_[p], y ≠ 0 → Supp p Ch y → ∃ j, y (Φ.ι0 l j) ≠ 0) :
    polynomialInSecondVariables p Ch (baseLevelHyperplane₃AtEveryPrime Φ l) ≠ 0 := by
  have h := (hI.pts (Φ.C 0) ((Φ.M l).d + 1) δ Ch hF).2.2.1 ((Φ.M 0).d + 1)
    (fun b => (Pi.single (Φ.ι0 l b) (1 : ℂ_[p]) : Φ.J l → ℂ_[p])) (Φ.z 0).G.θ (gaussField_algebraicIndependent_theta (Φ.z 0).G) ?_
  · exact h
  intro y hS h0
  by_contra hne
  obtain ⟨j, hj⟩ := hB y hne hS
  apply hj
  have := h0 j
  simpa [ap, Pi.single_apply] using this

end

end AbsoluteGrothendieck.LevelTower.Yy
