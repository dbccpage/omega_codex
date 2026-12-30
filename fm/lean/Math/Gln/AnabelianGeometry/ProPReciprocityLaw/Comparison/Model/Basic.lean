import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Expansion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Topology MumfordTateTateForms.LG Family Model

variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime] {J : Type} {Φ : Raw K₀ n g}
  {ι : ℂ →+* ℂ_[p]} {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y y' z : Fin n → ℂ} {Z : LevelRing.Lin n g}

namespace ThetaLaw.IsOver
variable {Q : Type} [CommRing Q] [Algebra ℚ Q] {R R' : Subring Q} {F F' : ThetaLaw Q g}

theorem isTangent_log (H : F.IsOver R) : IsTangent F.log :=
  ⟨fun i => by simpa [quasiLog] using H.constantCoeff_quasiLog (Fin.castAdd g i), H.coeff_log⟩

theorem eq_of_integrals_eq (H : F.IsOver R) (H' : F'.IsOver R') (hlog : F.log = F'.log)
    (hzeta : F.zeta = F'.zeta) : F = F' := by
  have := IsAddTorsionFree.of_module_rat Q
  have hadd : F.add = F'.add := H.isTangent_log.eq_of_subst_eq
    (hasSubst_of_constantCoeff_zero H.constantCoeff_add)
    (hasSubst_of_constantCoeff_zero H'.constantCoeff_add) fun i => by rw [H.log_add, hlog, H'.log_add]
  have hsub : F.sub = F'.sub := H.isTangent_log.eq_of_subst_eq
    (hasSubst_of_constantCoeff_zero H.constantCoeff_sub)
    (hasSubst_of_constantCoeff_zero H'.constantCoeff_sub) fun i => by rw [H.log_sub, hlog, H'.log_sub]
  have htheta : F.logTheta = F'.logTheta :=
    pderiv.ext (fun j => by rw [H.pderiv_logTheta, H'.pderiv_logTheta, hlog, hzeta])
      (by rw [H.constantCoeff_logTheta, H'.constantCoeff_logTheta])
  have e := H'.logTheta_add
  rw [← hadd, ← hsub, ← htheta, H.logTheta_add, add_right_inj] at e
  have := eq_of_logSeries_eq H.constantCoeff_parallelogram H'.constantCoeff_parallelogram e
  cases F
  cases F'
  congr

end ThetaLaw.IsOver

namespace IsModel
variable {F F' : ThetaLaw ℂ_[p] g} {U U' : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]}

theorem isOver_top (M : IsModel Φ ι r y F U) : F.IsOver (integers (p := p) ⊤) :=
  (M.isOver ⊤ fun _ _ => trivial).1

theorem boundedBy (M : IsModel Φ ι r y F U) (i) : BoundedBy 1 (U i) := fun d =>
  ((M.isOver ⊤ fun _ _ => trivial).2 i d).2

theorem isCoordinates (M : IsModel Φ ι r y F U) (G : IsGoodFibre Φ ι r y Z) :
    IsCoordinates Φ ι r y Z U := ⟨G, M.expands_ratio⟩

theorem hasExpansion_ratio (M : IsModel Φ ι r y F U) (G : IsGoodFibre Φ ι r y Z) (i) :
    HasExpansion Φ ι r y (ratio Φ r y i) (U i) := (M.isCoordinates G).hasExpansion i

theorem hasExpansion_log (M : IsModel Φ ι r y F U) (G : IsGoodFibre Φ ι r y Z) (a) :
    HasExpansion Φ ι r y (fun u => u a) (F.log a) := ⟨⟨Z, G⟩, (hasTaylor_apply a).1, M.expands_log a⟩

theorem hasExpansion_zeta (M : IsModel Φ ι r y F U) (G : IsGoodFibre Φ ι r y Z) (a) :
    HasExpansion Φ ι r y (fun u => MumfordTateTateForms.pd a (form Φ r y none) u / form Φ r y none u) (F.zeta a) :=
  ⟨⟨Z, G⟩, G.analyticAt_div_form ((hasTaylor (G.analyticAt_form none 0)).pd a).1, M.expands_zeta a⟩

theorem constantCoeff_ratio (M : IsModel Φ ι r y F U) (G : IsGoodFibre Φ ι r y Z) (i) :
    constantCoeff (U i) = ι (Φ.θ i y 0) := (M.isCoordinates G).constantCoeff_eq i

theorem sum_none (M : IsModel Φ ι r y F U) (G : IsGoodFibre Φ ι r y Z) :
    ∑ i, ι (r none i) • U i = 1 := (M.isCoordinates G).sum_none

theorem sum_some (M : IsModel Φ ι r y F U) (G : IsGoodFibre Φ ι r y Z) (a) :
    ∑ i, ι (r (some a) i) • U i = X a := (M.isCoordinates G).sum_some a

theorem isRegularSeries_X (M : IsModel Φ ι r y F U) (G : IsGoodFibre Φ ι r y Z) (a) :
    IsRegularSeries U (X a) := M.sum_some G a ▸ .sum fun i _ => (isRegularSeries_self i).smul _

theorem solves (M : IsModel Φ ι r y F U) (G : IsGoodFibre Φ ι r y Z) {E} (hE : IsQuadrics Φ r E) :
    E.Solves (C.comp (ι.comp (regularValue Φ y))) X U := (M.isCoordinates G).solves hE

theorem unique (M : IsModel Φ ι r y F U) (M' : IsModel Φ ι r y F' U') (G : IsGoodFibre Φ ι r y Z) :
    F = F' ∧ U = U' :=
  ⟨M.isOver_top.eq_of_integrals_eq M'.isOver_top
    (funext fun a => G.eq_of_expands (M.expands_log a) (M'.expands_log a))
    (funext fun a => G.eq_of_expands (M.expands_zeta a) (M'.expands_zeta a)),
    funext fun i => G.eq_of_expands (M.expands_ratio i) (M'.expands_ratio i)⟩

end IsModel

end MainClauses.AnabelianReciprocity.ProP.Comparison
