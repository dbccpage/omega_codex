import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamCharacters.PadicPowers
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArtinGaloisProofs.p82
noncomputable section
open Filter Topology PadicHodge
open ArtinSoluble.P (padicLogarithm)
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

theorem HasPadicLogarithm.map {K L : Type} [NormedField K] [NormedField L]
    (F : K →+* L) (hF : ∀ x, ‖F x‖ = ‖x‖) {x M : K} (h : HasPadicLogarithm x M) : HasPadicLogarithm (F x) (F M) := by
  obtain ⟨⟨N, hN⟩, t⟩ := h
  have c : Continuous F := (AddMonoidHomClass.isometry_of_norm F hF).continuous
  refine ⟨⟨N, by rw [← map_pow, ← map_one F, ← map_sub, hF]; exact hN⟩, ((c.tendsto M).comp t).congr fun n => ?_⟩
  simp [app, map_div₀]

theorem algebraMap_plog {x : ℚ_[p]} (hx : ‖x‖ = 1) : algebraMap ℚ_[p] (Qp p) (padicLogarithm x) = padicLogarithm (algebraMap ℚ_[p] (Qp p) x) := by
  have hxy : ‖algebraMap ℚ_[p] (Qp p) x‖ = 1 := by rw [norm_algebraMap', hx]
  obtain ⟨N, hN⟩ := unit_small hxy
  rw [← map_pow, ← map_one (algebraMap ℚ_[p] (Qp p)), ← map_sub, norm_algebraMap'] at hN
  obtain ⟨L, t⟩ := cauchySeq_tendsto_of_complete (cauchy p hN)
  have h : HasPadicLogarithm x L := ⟨⟨N, hN⟩, t⟩
  rw [h.eq p]
  exact ((HasPadicLogarithm.map (algebraMap ℚ_[p] (Qp p)) (fun y => norm_algebraMap' _ y) h).eq p).symm

theorem epsL_norm (g : Γ p) : ‖(epsL g : Qp p)‖ = 1 := by
  rw [cyclotomicCharacter_val_eq_algebraMap, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), norm_algebraMap']
  exact PadicInt.isUnit_iff.1 (Units.isUnit _)

theorem logEps_eq (g : Γ p) : algebraMap ℚ_[p] (Qp p) (ArtinSoluble.P.logEps g) = padicLogarithm (epsL g : Qp p) :=
  algebraMap_plog (x := (((cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]))
    (PadicInt.isUnit_iff.1 (Units.isUnit _))

theorem coe_norm (a : Qp p) : ‖((a : Qp p) : ℂ_[p])‖ = ‖a‖ := PadicComplex.norm_extends p a

theorem princ {X : ℂ_[p]} (hX : X ≠ 0) : ∃ a : Qp p, a ≠ 0 ∧ ‖X / (a : ℂ_[p]) - 1‖ < 1 := by
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe) X ‖X‖ (norm_pos_iff.2 hX)
  rw [dist_eq_norm] at ha
  have e : ‖(a : ℂ_[p])‖ = ‖X‖ := by
    rw [show (a : ℂ_[p]) = X + -(X - a) by ring, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg]; exact ha.ne'), norm_neg, max_eq_left ha.le]
  have a0 : (a : ℂ_[p]) ≠ 0 := fun k => hX (norm_eq_zero.1 (by rw [← e, k, norm_zero]))
  refine ⟨a, fun k => a0 (by rw [k]; exact UniformSpace.Completion.coe_zero), ?_⟩
  rw [show X / (a : ℂ_[p]) - 1 = (X - a) / a by field_simp, norm_div, e, div_lt_one (norm_pos_iff.2 hX)]
  exact ha

theorem small_C {y : ℂ_[p]} (hy : ‖y - 1‖ < 1) : ∃ N : ℕ, ‖y ^ (N !) - 1‖ < 1 / 2 := by
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe) y (1 / 2) (by norm_num)
  rw [dist_eq_norm] at ha
  have y1 : ‖y‖ ≤ 1 := by
    rw [show y = (y - 1) + 1 by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy.le (by simp))
  have a1 : ‖a - 1‖ < 1 := by
    rw [← coe_norm, UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_one,
      show (a : ℂ_[p]) - 1 = (y - 1) + -(y - a) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy (by rw [norm_neg]; linarith))
  obtain ⟨N, hN⟩ := unit_small (norm_near a1)
  refine ⟨N, ?_⟩
  have an : ‖(a : ℂ_[p])‖ ≤ 1 := by rw [coe_norm]; exact (norm_near a1).le
  have key : ∀ n : ℕ, ‖y ^ n - (a : ℂ_[p]) ^ n‖ ≤ ‖y - a‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show y ^ (n + 1) - (a : ℂ_[p]) ^ (n + 1) = (y ^ n - (a : ℂ_[p]) ^ n) * y + (a : ℂ_[p]) ^ n * (y - a) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
      · exact (mul_le_of_le_one_right (norm_nonneg _) y1).trans ih
      · exact mul_le_of_le_one_left (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) an)
  rw [show y ^ (N !) - 1 = (y ^ (N !) - (a : ℂ_[p]) ^ (N !)) + ((a : ℂ_[p]) ^ (N !) - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((key _).trans_lt ha) ?_)
  rw [← coe_norm, UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_one] at hN
  rwa [show ((a ^ (N !) : Qp p) : ℂ_[p]) = (a : ℂ_[p]) ^ (N !) from map_pow UniformSpace.Completion.coeRingHom a _] at hN

theorem lgC {y : ℂ_[p]} (hy : ‖y - 1‖ < 1) : ∃ L, HasPadicLogarithm y L := by
  obtain ⟨N, hN⟩ := small_C hy
  obtain ⟨L, t⟩ := cauchySeq_tendsto_of_complete (cauchy p hN)
  exact ⟨L, ⟨N, hN⟩, t⟩

theorem isPadicLog_coe_padicLog {x : Qp p} (hx : ‖x‖ = 1) : HasPadicLogarithm (x : ℂ_[p]) ((padicLogarithm x : Qp p) : ℂ_[p]) :=
  HasPadicLogarithm.map UniformSpace.Completion.coeRingHom (fun a => coe_norm a) (lg hx)

theorem hasWeight_padicLog_of_deRham {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {η : Γ p → (Qp p)ˣ}
    (hn : ∀ g ∈ H, ‖(η g : Qp p)‖ = 1)
    (ρ : LRep p 1) (hρ : ∀ g ∈ H, (ρ g).val 0 0 = η g) {δ : Γ p} {w : ℤ} (h : PhiModuleTheory.T.DBs ρ δ ![w]) :
    ArtinSoluble.P.HasWt (fun g => padicLogarithm (η g : Qp p)) δ (-(w : Qp p)) := by
  obtain ⟨U, M, hU, hM⟩ := h
  set X : ℂ_[p] := thD p (M.val 0 0)
  have hX : X ≠ 0 := by
    have u : IsUnit (M.val 0 0) := by
      have := (Matrix.GeneralLinearGroup.det M).isUnit
      rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one] at this
    exact (u.map (thD p)).ne_zero
  obtain ⟨a, a0, hy⟩ := princ hX
  obtain ⟨L, hL⟩ := lgC hy
  refine ⟨-L, ?_⟩
  have fix : ∀ᶠ g in 𝓝 (1 : Γ p), g a = a := ClassFieldsTheory.LA.ev_fix a
  filter_upwards [hU.mem_nhds U.one_mem, hH.mem_nhds H.one_mem, fix] with g g1 g2 g3
  have e := congrArg (thD p) (congrFun (congrFun (hM g g1) 0) 0)
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.map_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.cons_val_zero, map_mul, if_pos, hρ g g2, G.thetaBdR_algClosureToBdRPlus, G.thetaBdR_galois] at e
  set y : ℂ_[p] := X / (a : ℂ_[p])
  set r : Qp p := δ⁻¹ (η g : Qp p) * ((epsL g ^ w : (Qp p)ˣ) : Qp p)
  have nr : ‖r‖ = 1 := by
    rw [norm_mul, norm_gal, hn g g2, Units.val_zpow_eq_zpow_val, norm_zpow, epsL_norm, one_zpow, one_mul]
  have ey : (r : ℂ_[p]) * σC g y = y := by
    simp only [y, map_div₀, σC_coe, g3, r, UniformSpace.Completion.coe_mul]
    rw [mul_div_assoc']
    congr 1
    linear_combination e
  have hσ : HasPadicLogarithm (σC g y) (σC g L) := HasPadicLogarithm.map (σC g : ℂ_[p] →+* ℂ_[p]) (PadicHodge.norm_σC g) hL
  have key := ((isPadicLog_coe_padicLog nr).mul p hσ)
  rw [ey] at key
  have := tendsto_nhds_unique key.2 hL.2
  have v : padicLogarithm r = δ⁻¹ (padicLogarithm (η g : Qp p)) + (w : Qp p) * padicLogarithm (epsL g : Qp p) := by
    rw [padicLog_mul₄ (by rw [norm_gal, hn g g2]) (by rw [Units.val_zpow_eq_zpow_val, norm_zpow, epsL_norm, one_zpow]),
      padicLog_galois_apply _ (hn g g2), Units.val_zpow_eq_zpow_val, padicLog_zpow₄ (epsL_norm g)]
  rw [v] at this
  have k : δ⁻¹ (padicLogarithm (η g : Qp p) - ArtinSoluble.P.logEps g • (-(w : Qp p))) = δ⁻¹ (padicLogarithm (η g : Qp p)) + (w : Qp p) * padicLogarithm (epsL g : Qp p) := by
    rw [Algebra.smul_def, map_sub, map_mul, map_neg, map_intCast, AlgEquiv.commutes, logEps_eq]
    ring
  rw [k, map_neg]
  linear_combination this

end
end ArtinGaloisProofs.p82
