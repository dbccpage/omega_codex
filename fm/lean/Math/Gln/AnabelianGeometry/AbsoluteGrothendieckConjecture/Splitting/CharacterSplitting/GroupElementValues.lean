import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {h : ℕ}
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas

theorem sh_ev_add {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (a b : Fin h → ℤ_[p]) :
    ev p ζ (th p (a + b)) = ev p ζ (th p a) * ev p ζ (th p b) := by
  rw [ap_th_grp, (DeterminantFactorization.w64_GR p h).2.1, ← torsionEvalHom_apply hζ, map_mul, torsionEvalHom_apply, torsionEvalHom_apply]; rfl
theorem sh_ev_zero {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) : ev p ζ (th p (0 : Fin h → ℤ_[p])) = 1 := by
  rw [ap_th_grp, (DeterminantFactorization.w64_GR p h).1, ← torsionEvalHom_apply hζ, map_one]
theorem sh_ev_th {ζ : Fin h → ℂ_[p]} {n : ℕ} (hζ : ∀ i, ζ i ^ p ^ n = 1) (a : Fin h → ℤ_[p]) :
    ev p ζ (th p a) = ∏ i, ζ i ^ (PadicInt.toZModPow n (a i)).val :=
  ((DeterminantFactorization.w64_EV p h).2.2 n ζ hζ).2.1 a
theorem sh_ev_single {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (i : Fin h) : ev p ζ (th p (Pi.single i 1)) = ζ i := by
  rw [ap_th_grp, (DeterminantFactorization.w64_GR p h).2.2.2.1, ← torsionEvalHom_apply hζ, map_add, map_one, torsionEvalHom_apply, ap_ev_X hζ]; ring
theorem sh_ev_dvd {ζ : Fin h → ℂ_[p]} {n : ℕ} (hζ : ∀ i, ζ i ^ p ^ n = 1) {a : Fin h → ℤ_[p]}
    (ha : ∀ i, (p : ℤ_[p]) ^ n ∣ a i) : ev p ζ (th p a) = 1 := by
  rw [sh_ev_th hζ]
  refine Finset.prod_eq_one fun i _ => ?_
  have : PadicInt.toZModPow n (a i) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact ha i
  rw [this, ZMod.val_zero, pow_zero]
theorem sh_ev_nsmul {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (a : Fin h → ℤ_[p]) (m : ℕ) :
    ev p ζ (th p ((m : ℤ_[p]) • a)) = ev p ζ (th p a) ^ m := by
  induction m with
  | zero => simp [sh_ev_zero hζ]
  | succ m ih => rw [Nat.cast_succ, add_smul, one_smul, sh_ev_add hζ, ih, pow_succ]
theorem sh_ev_smul {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) {a : Fin h → ℤ_[p]} (ha : ev p ζ (th p a) = 1) (c : ℤ_[p]) :
    ev p ζ (th p (c • a)) = 1 := by
  obtain ⟨n, hn⟩ := hζ
  have e : c • a = ((c.appr n : ℕ) : ℤ_[p]) • a + (c - c.appr n) • a := by rw [← add_smul]; congr 1; ring
  rw [e, sh_ev_add ⟨n, hn⟩, sh_ev_nsmul ⟨n, hn⟩, ha, one_pow, one_mul]
  exact sh_ev_dvd hn fun i => (Ideal.mem_span_singleton.1 (PadicInt.appr_spec n c)).mul_right _
theorem sh_ev_one (a : Fin h → ℤ_[p]) : ev p (1 : Fin h → ℂ_[p]) (th p a) = 1 := by
  rw [sh_ev_th (n := 0) (fun _ => by simp)]; simp
theorem sh_ev_inv {ζ : Fin h → ℂ_[p]} (hζ : Tor p ζ) (a : Fin h → ℤ_[p]) :
    ev p ζ⁻¹ (th p a) = (ev p ζ (th p a))⁻¹ := by
  rw [← ap_ev_inv hζ, ap_inv_th]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← sh_ev_add hζ, neg_add_cancel, sh_ev_zero hζ]

theorem boundary_at_point_eq_zero_iff (A : ChainFormData p) (hA : A.Ok) {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) : A.dz ζ = 0 ↔ ζ = 1 := by
  have hd : ∀ r, A.dz ζ r = ev p ζ (th p (A.δ r)) - 1 := fun r => by
    simp only [ChainFormData.dz]
    rw [← torsionEvalHom_apply hζ, map_sub, map_one, torsionEvalHom_apply]
  refine ⟨fun h0 => funext fun i => ?_, fun h1 => funext fun r => ?_⟩
  · obtain ⟨c, hc⟩ := hA.1 (Pi.single i 1)
    rw [← sh_ev_single hζ i, hc, Pi.one_apply]
    refine Finset.sum_induction _ (fun a => ev p ζ (th p a) = 1) (fun a b ha hb => ?_) (sh_ev_zero hζ) fun r _ => ?_
    · rw [sh_ev_add hζ, ha, hb, mul_one]
    · exact sh_ev_smul hζ (sub_eq_zero.1 ((hd r).symm.trans (congrFun h0 r))) _
  · rw [hd, h1, sh_ev_one, sub_self, Pi.zero_apply]

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
