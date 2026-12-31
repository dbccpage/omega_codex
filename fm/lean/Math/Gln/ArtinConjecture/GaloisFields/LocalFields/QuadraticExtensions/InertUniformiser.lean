import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodSum
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.InertObjects
set_option autoImplicit false
open NumberField ArtinGalois.EllipticWhittakerLocal

namespace ArtinGaloisProofs.InertUniformizer

theorem inert_unif {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QL G) : RamanujanSelberg.Unif Q.x.v (Units.map (Q.e.f : Q.y.K →* Q.x.K) Q.Dy.ϖ) := by
  have qq : SymplecticTransfer.qv Q.w = SymplecticTransfer.qv Q.v ^ 2 := by
    have := Q.inert
    show ((Ideal.absNorm Q.w.asIdeal : ℕ) : ℝ) = ((Ideal.absNorm Q.v.asIdeal : ℕ) : ℝ) ^ 2
    exact_mod_cast this
  set z : AdelicSymplecticBasics.Fv k Q.w := ArtinGaloisProofs.a5_l5.eF Q (Q.Dy.ϖ : Q.y.K) with hz
  have z0 : z ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  have e : Valued.v z = WithZero.exp (WithZero.log (Valued.v z)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 z0)).symm
  have n1 := SymplecticTransfer.norm_of_val Q.w e
  have ev : Valued.v (Q.Dy.ϖ : Q.y.K) = WithZero.exp (-1 : ℤ) := Q.Dy.unif
  have n2 := SymplecticTransfer.norm_of_val Q.v ev
  rw [hz, ArtinGaloisProofs.a5_l5.norm_f, n2] at n1
  show Valued.v z = WithZero.exp (-1 : ℤ)
  rw [e]
  congr 1
  refine zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ Q.w) (SymplecticTransfer.one_lt_residueCard₇ Q.w).ne' ?_
  show SymplecticTransfer.qv Q.w ^ _ = SymplecticTransfer.qv Q.w ^ _
  rw [← n1, qq]
  simp [zpow_neg, inv_pow]

end ArtinGaloisProofs.InertUniformizer

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.inertUnif_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.InertUnif := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.InertUnif
  intro F k _ _ _ _ _ G Q
  exact ArtinGaloisProofs.InertUniformizer.inert_unif Q
