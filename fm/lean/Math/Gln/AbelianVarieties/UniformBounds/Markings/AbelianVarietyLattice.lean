import Gln.AbelianVarieties.UniformBounds.Markings.EighthPower
import Gln.AbelianVarieties.UniformBounds.VarietiesToLattices

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P
open ThetaUniformization.UniformizationLemmas SiegelEffective

theorem marking₂ (zh : CoherentResidueProperties) : MarkingOfAbelianVariety := by
  rintro K _ A - e g Φ R ⟨F, hj, hρ, -⟩ bg l
  obtain rfl := F.dim_eq
  obtain ⟨ε, hε⟩ := ThetaUniformization.K.exists_ex e
  obtain ⟨_, _, X, π, b⟩ := exists_quotientThetaModel (g := AbelianVarietyPoints.dim (av A)) (cv (av A)) hε rfl
  obtain ⟨W, φ, n, -, -, z, lf, -⟩ := zarhin_trick_subtorus (n := Fin (8 * AbelianVarietyPoints.dim (av A))) b (Fintype.equivOfCardEq (by simp))
  obtain ⟨k, f, d, m, fx⟩ := MarkingMatrices.field (A := cv (av A)) (g := AbelianVarietyPoints.dim (av A)) hε rfl
  refine ⟨k, f, d.trans (Nat.mul_le_mul_right _ (step0 bg (Le.mul (Le.fact (Le.pow Le.num (Le.mul Le.num (Le.atom l))))
    Le.num))), m, fun k' le r hr => ?_⟩
  have x := F.isExp
  refine MarkingMatrices.core (A := cv (av A)) (e := e) (P := F.period) (v := F.exp) (t := F.torsion) zh z (Φ.L.comap r)
    ⟨by have := F.isPeriod.1; rw [← hj] at this; exact this, F.isPeriod.2.1,
    fun z => (F.kernel z).1, F.map_torsion, fun U s u y => ThetaBound.exists_matrix_of_isExp (A := cv (av A)) (v := F.exp) y
      ⟨x.1, x.2, x.3, x.4⟩,
    by simp⟩ (by simp; omega) (fun σ => ⟨(gal (r σ)).1, (gal (r σ)).2⟩) hr (fun σ => lf _ (fx _ fun x m => e.injective
      ((hr σ x).trans (σ.2 ⟨_, le m⟩)))) fun σ N m m' q => ?_
  have := (F.smul_torsion (gal (r σ)) N m m').1 q
  rw [← hρ] at this
  exact this

end AbelianUniformBounds.P
