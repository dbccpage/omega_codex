import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.AutomorphismPairs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {n : ℕ} (G : GaussField₂ p n)

theorem eq_zero_of_twisted_fixed_finite_index_atEveryPrime (htw : TowerFormsPoints.TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p) (hp : 2 ≤ p) {U : Subgroup (padicInertiaSubgroup p)} (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (S : Subgroup (RingAut G.CC × padicInertiaSubgroup p)) (hS : S.relIndex (automorphismPairs G U) ≠ 0) (y : G.CC)
    (hy : ∀ γ ∈ S, γ ∈ automorphismPairs G U → G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 y = y) : y = 0 := by
  refine htw hp n G U y (S.relIndex (automorphismPairs G U)) hU fun σ u hσ => ?_
  obtain ⟨i, j, hij, hm⟩ := exists_ne_inv_mul_mem_of_relIndex S (automorphismPairs G U) hS (fun i => (σ i, u i)) hσ
  refine ⟨i, j, hij, ?_⟩
  have hi : (σ i, u i) ∈ automorphismPairs G U := hσ i
  have hj : (σ j, u j) ∈ automorphismPairs G U := hσ j
  have b := congrArg (σ j) (hy _ hm ((automorphismPairs G U).mul_mem ((automorphismPairs G U).inv_mem hj) hi))
  have h1 : σ j (((σ j)⁻¹ * σ i) y) = σ i y := by rw [← RingAut.mul_apply, mul_inv_cancel_left]
  change σ j (G.io (chi p (((u j)⁻¹ * u i : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * ((σ j)⁻¹ * σ i) y) = σ j y at b
  rw [map_mul, h1, (hσ j).2.2.1, smul_chi] at b
  have h2 : u i = u j * ((u j)⁻¹ * u i) := by group
  rw [← b, ← mul_assoc, ← map_mul, ← chi_mul₂, ← Subgroup.coe_mul, ← h2]

end

end

end AbsoluteGrothendieck.W82.Ls
