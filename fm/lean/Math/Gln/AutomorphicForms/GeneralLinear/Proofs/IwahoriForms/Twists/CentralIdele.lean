import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ConjugationDuality
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.FixedVectorEndomorphisms
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.RationalField
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeriesConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.TorusEquivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ScalarLocalEmbedding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

theorem map_partialDiagonal {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (n i : ℕ) (a : Rˣ) :
    GeneralLinearGroup.map f (blockScalarDiagonal i a : GL (Fin n) R) = blockScalarDiagonal i (Units.map f.toMonoidHom a) := by
  refine Units.ext (Matrix.ext fun p r => ?_)
  change f ((Matrix.diagonal fun c : Fin n => if c.val < i then (a : R) else 1) p r) = (Matrix.diagonal fun c : Fin n => if c.val < i then f a else 1) p r
  by_cases h : p = r
  · subst h; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]

theorem det_partialDiagonal_fin_one {R : Type} [CommRing R] (a : Rˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 a : GL (Fin 1) R) = a := by
  refine Units.ext ?_
  change (Matrix.diagonal fun c : Fin 1 => if c.val < 1 then (a : R) else 1).det = a
  simp

theorem partialDiagonal_unit_one {R : Type} [CommRing R] (n i : ℕ) : (blockScalarDiagonal i (1 : Rˣ) : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  change (Matrix.diagonal fun c : Fin n => if c.val < i then ((1 : Rˣ) : R) else 1) = 1
  simp

theorem map_det' {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : GL (Fin n) R) :
    Units.map f.toMonoidHom (GeneralLinearGroup.det g) = GeneralLinearGroup.det (GeneralLinearGroup.map f g) := by
  refine Units.ext ?_
  change f g.val.det = (g.val.map f).det
  rw [RingHom.map_det]; rfl

variable {k : Type} [Field k] [NumberField k]

theorem localEmbedding_scalar (hc : St_cmp) (v : Pl k) (n : ℕ) (x : (v.adicCompletion k)ˣ) :
    (finitePlaceEmbedding v (blockScalarDiagonal n x) : G k n) = blockScalarDiagonal n (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 x) : G k 1)) := by
  refine (hc k n).ext _ _ ?_ fun w => ?_
  · rw [((hc k n).jF v _).1]
    unfold glInfiniteComponent
    rw [map_partialDiagonal, map_det']
    have := ((hc k 1).jF v (blockScalarDiagonal 1 x)).1
    unfold glInfiniteComponent at this
    rw [this, map_one, partialDiagonal_unit_one]
  · unfold gv
    rw [map_partialDiagonal, map_det']
    by_cases h : w = v
    · subst h
      have h1 := ((hc k 1).jF w (blockScalarDiagonal 1 x)).2.1
      have h2 := ((hc k n).jF w (blockScalarDiagonal n x)).2.1
      unfold gv at h1 h2
      rw [h1, h2, det_partialDiagonal_fin_one]
    · have h1 := ((hc k 1).jF v (blockScalarDiagonal 1 x)).2.2 w h
      have h2 := ((hc k n).jF v (blockScalarDiagonal n x)).2.2 w h
      unfold gv at h1 h2
      rw [h1, h2, map_one, partialDiagonal_unit_one]

end GeneralLinearForms.Proofs₂.ScalarLocalEmbedding
