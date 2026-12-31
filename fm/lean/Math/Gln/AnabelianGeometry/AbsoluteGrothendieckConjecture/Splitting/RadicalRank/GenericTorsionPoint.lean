import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.CyclotomicCharacterSurjective

namespace AbsoluteGrothendieck.WeightTowerSplitting.Det2
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lev_finite_and_ncard (h k : ℕ) : (Lev p h k).Finite ∧ (Lev p h k).ncard = p ^ (k * h) := by
  classical
  obtain ⟨z, hz⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_isPrimitiveRoot_prime_pow₃ (p := p) k
  have hp : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  have e : Lev p h k = ↑(Fintype.piFinset fun _ : Fin h => Polynomial.nthRootsFinset (p ^ k) (1 : ℂ_[p])) := by
    ext ζ
    simp only [Lev, Set.mem_setOf_eq, Finset.mem_coe, Fintype.mem_piFinset, Polynomial.mem_nthRootsFinset hp]
  rw [e, Set.ncard_coe_finset, Fintype.card_piFinset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  simp [hz.card_nthRootsFinset, pow_mul]

theorem exists_tor_ne_one_avoiding_sparse_set {h : ℕ} (hh : 1 ≤ h) (Bad : (Fin h → ℂ_[p]) → Prop) (c : ℕ)
    (hc : ∀ k : ℕ, Set.ncard {ζ | ζ ∈ Lev p h k ∧ Bad ζ} * p ^ k ≤ c * p ^ (k * h)) :
    ∃ ζ, Tor p ζ ∧ ζ ≠ 1 ∧ ¬ Bad ζ ∧ ¬ Bad ζ⁻¹ := by
  by_contra hn
  obtain ⟨hf, hcard⟩ := lev_finite_and_ncard (p := p) h (2 * c + 1)
  have hb := hc (2 * c + 1)
  set B := {ζ | ζ ∈ Lev p h (2 * c + 1) ∧ Bad ζ} with hB
  have hBf : B.Finite := hf.subset fun _ hx => hx.1
  have hsub : Lev p h (2 * c + 1) ⊆ insert 1 (B ∪ (fun ζ => ζ⁻¹) '' B) := by
    intro ζ hζ
    by_cases h1 : ζ = 1
    · exact Or.inl h1
    by_cases h2 : Bad ζ
    · exact Or.inr (Or.inl ⟨hζ, h2⟩)
    by_cases h3 : Bad ζ⁻¹
    · refine Or.inr (Or.inr ⟨ζ⁻¹, ⟨fun i => ?_, h3⟩, inv_inv ζ⟩)
      rw [Pi.inv_apply, inv_pow, hζ i, inv_one]
    exact absurd ⟨ζ, ⟨_, hζ⟩, h1, h2, h3⟩ hn
  have h1 := Set.ncard_le_ncard hsub ((hBf.union (hBf.image _)).insert _)
  have h2 := Set.ncard_insert_le (1 : Fin h → ℂ_[p]) (B ∪ (fun ζ => ζ⁻¹) '' B)
  have h3 := Set.ncard_union_le B ((fun ζ => ζ⁻¹) '' B)
  have h4 := Set.ncard_image_le (f := fun ζ : Fin h → ℂ_[p] => ζ⁻¹) hBf
  have hP : 2 * c + 1 < p ^ (2 * c + 1) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hX : p ^ (2 * c + 1) ≤ p ^ ((2 * c + 1) * h) :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_mul_of_pos_right _ hh)
  rw [hcard] at h1
  generalize p ^ ((2 * c + 1) * h) = X at *
  generalize p ^ (2 * c + 1) = Q at *
  generalize B.ncard = b at *
  have h5 : X ≤ 2 * b + 1 := by omega
  have h6 : Q * X ≤ Q * (2 * b + 1) := Nat.mul_le_mul_left _ h5
  have h7 : (2 * c + 2) * X ≤ Q * X := Nat.mul_le_mul_right _ hP
  nlinarith

end
end AbsoluteGrothendieck.WeightTowerSplitting.Det2
