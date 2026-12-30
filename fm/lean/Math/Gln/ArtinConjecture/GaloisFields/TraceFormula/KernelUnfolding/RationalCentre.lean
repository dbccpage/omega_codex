import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.FundamentalDomainUnion
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

section alg
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (g : GlobalChoices k)

theorem adelicScalar_comm_centre (t : (RamanujanSelberg.Ad k)ˣ) (y : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N t * y = y * RamanujanSelberg.blockScalarDiagonal N t := by
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem act_scalar_mul (t : (RamanujanSelberg.Ad k)ˣ) (a x : RamanujanSelberg.G k N) : g.act (RamanujanSelberg.blockScalarDiagonal N t * a) x = RamanujanSelberg.blockScalarDiagonal N t * g.act a x := by
  simp only [GlobalChoices.act, ← mul_assoc]
  rw [← adelicScalar_comm_centre t x⁻¹]

theorem act_act_one (ρ x : RamanujanSelberg.G k N) : g.act (g.act 1 ρ) x = g.act 1 (ρ * x) := by
  simp only [GlobalChoices.act, GlobalChoices.bar, map_mul, mul_inv_rev, mul_one, mul_assoc]

theorem bar_bar (hcc : ∀ a, g.c (g.c a) = a) (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  ext i j
  simp [GlobalChoices.bar, hcc]

theorem inS_act_one (hcc : ∀ a, g.c (g.c a) = a) (y : RamanujanSelberg.G k N) : g.InAdelicSymmetricSpace (g.act 1 y) := by
  have h := bar_bar g hcc y
  simp only [GlobalChoices.InAdelicSymmetricSpace, GlobalChoices.act, GlobalChoices.bar, map_mul, map_inv, mul_one] at h ⊢
  rw [h]; group

theorem rationalCentre_le_rationalPoints : RationalScalarSubgroup (k := k) N ≤ RationalGeneralLinear k N := by
  rw [RationalScalarSubgroup, Subgroup.closure_le]
  rintro x ⟨z, rfl⟩
  refine ⟨RamanujanSelberg.blockScalarDiagonal N z, ?_⟩
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, apply_ite]
  split_ifs <;> simp_all

instance countable_GQ : Countable (RationalGeneralLinear k N) := by
  haveI : Countable (Matrix (Fin N) (Fin N) k) := inferInstanceAs (Countable (Fin N → Fin N → k))
  have : Countable (GL (Fin N) k) := Function.Injective.countable (f := fun u : GL (Fin N) k => u.val) Units.val_injective
  exact (Set.countable_range _).to_subtype
end alg
end ArtinGaloisProofs.MeanTestUnfolding
