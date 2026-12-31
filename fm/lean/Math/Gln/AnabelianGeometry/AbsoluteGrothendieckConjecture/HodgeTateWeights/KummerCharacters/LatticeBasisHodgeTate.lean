import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.LatticeBasisForms

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup Topology Filter
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem hodgeTate_cyclotomicAction_latticeBasisForm (d : ℕ) (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p)))
    (w : Fin (d + 1) → Fin (d + 1) → ℤ_[p]) (hw : LinearIndependent ℤ_[p] w) :
    openActionHodgeTateData p d 0 (cyclotomicAction (d + 1 + 0) G hG) (fun j => latticeBasisForm (n := d + 1 + 0) w j) Fin.elim0 := by
  have hal : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
    (AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[p] ℂ_[p]) (norm_algebraMap' ℂ_[p])).continuous
  refine ⟨fun σ a ha i => cyclotomicAction_int hG σ a ha i, fun a => cyclotomicAction_cont hG a, fun j => ?_, fun l => l.elim0,
    fun a ha => ?_, fun σ hσ j a => ?_, fun σ _ l => l.elim0, fun lc lu h => ?_⟩
  · change Continuous fun a : padicRationalSpace p (d + 1 + 0) => algebraMap ℚ_[p] ℂ_[p] (∑ i, a i * (w i j : ℚ_[p]))
    exact hal.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
  · refine eq_zero_of_padicInt_linearIndependent_sum_eq_zero w hw a fun j => (algebraMap ℚ_[p] ℂ_[p]).injective ?_
    have := ha j
    rw [map_zero]
    exact this
  · rw [cyclotomicAction_in hG hσ, AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
    change algebraMap ℚ_[p] ℂ_[p] (∑ i, (cyclotomicValuePadic σ • a) i * (w i j : ℚ_[p])) =
      GaussFieldAbelConverse.zc p (inertiaCyclotomicCharVal p σ) * σ • algebraMap ℚ_[p] ℂ_[p] (∑ i, a i * (w i j : ℚ_[p]))
    have hs : ∀ x : ℚ_[p], σ • algebraMap ℚ_[p] ℂ_[p] x = algebraMap ℚ_[p] ℂ_[p] x := fun x =>
      padicAbsGalois_smul_algebraMap (σ : padicAbsGaloisGroup p) x
    rw [hs]
    simp only [GaussFieldAbelConverse.zc, RingHom.comp_apply, ← map_mul, cyclotomicValuePadic_val, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  · refine ⟨funext fun k => ?_, funext fun l => l.elim0⟩
    obtain ⟨a, ha⟩ := exists_sum_mul_eq_ite_of_padicInt_linearIndependent w hw k
    have := h a
    change ∑ j, lc j * algebraMap ℚ_[p] ℂ_[p] (∑ i, a i * (w i j : ℚ_[p])) + ∑ l : Fin 0, lu l * _ = 0 at this
    simp [ha] at this
    exact this

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
