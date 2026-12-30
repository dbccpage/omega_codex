import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.LinearCombinations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.GroupDeterminant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Main

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MeasureValuedCocycles Filter Topology Finset
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} {lg : ℂ_[p] → ℂ_[p]}
theorem norm_eval_eq_one_of_isUnit (c : Continuous ev) {u : padicIntMvPowerSeries p h} (U : IsUnit u) : ‖ev u‖ = 1 := by
  obtain ⟨v, e⟩ := U.exists_right_inv
  have := congrArg (‖ev ·‖) e
  simp only [map_mul, norm_mul, map_one, norm_one] at this
  exact le_antisymm (norm_le_one_of_continuous_ringHom c u) (this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_continuous_ringHom c v)))
theorem exists_log_eval_eq_prime_mul_eval (H : IsPadicLogOnNormOne lg) {u : padicIntMvPowerSeries p h} (U : IsUnit u) (d : (p : padicIntMvPowerSeries p h) ∣ u - 1) : ∃ w, ∀ ev : padicIntMvPowerSeries p h →+* ℂ_[p], Continuous ev → lg (ev u) = p * ev w := by
  have : CompactSpace (padicIntMvPowerSeries p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : FirstCountableTopology (padicIntMvPowerSeries p h) := inferInstanceAs (FirstCountableTopology (_ → ℤ_[p]))
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  choose w e using fun k => dvd_sub_pow_of_dvd_sub d (k + 1)
  obtain ⟨x, φ, m, t⟩ := CompactSpace.tendsto_subseq w
  refine ⟨x, fun ev c => mul_left_cancel₀ p0 ?_⟩
  have e' : ∀ k, (ev u ^ p) ^ p ^ k - 1 = p ^ (k + 2) * ev (w k) := fun k => by simpa [← pow_mul, ← pow_succ'] using congrArg ev (e k)
  rw [← padicLog_pow_of_norm_eq_one₂ H (norm_eval_eq_one_of_isUnit c U)]
  refine tendsto_nhds_unique ((tendsto_padicLogQuotient_padicLog H ?_).comp m.tendsto_atTop) (((((c.tendsto x).comp t).const_mul _).const_mul _).congr fun k => ?_)
  · have := e' 0
    rw [pow_zero, pow_one] at this
    rw [this, norm_mul, norm_pow, norm_p_padicComplex₂]
    exact (mul_le_of_le_one_right (by positivity) (norm_le_one_of_continuous_ringHom c _)).trans (by simp [zpow_neg])
  · simp only [Function.comp_apply, padicLogQuotient, e']; field_simp; ring
theorem lo_fr {φ : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p h} (c : Continuous φ) (e : ∀ a, φ (th p a) = th p a ^ p) (f) : (p : padicIntMvPowerSeries p h) ∣ f ^ p - φ f := by
  have : CharP (MvPowerSeries (Fin h) (ZMod p)) p := charP_of_injective_algebraMap (C_injective (R := ZMod p)) p
  have k : Continuous (MvPowerSeries.map (σ := Fin h) (PadicInt.toZMod (p := p))) := continuous_pi fun d => (AbsoluteGrothendieck.SurfaceGroupFreeCover.continuous_padicInt_toZMod p).comp (continuous_apply d)
  have := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := (frobenius _ p).comp (MvPowerSeries.map PadicInt.toZMod)) (e' := (MvPowerSeries.map PadicInt.toZMod).comp φ.toRingHom) (k.pow p) (k.comp c) fun i => by
    have := congrArg (MvPowerSeries.map (PadicInt.toZMod (p := p))) (e (Pi.single i 1))
    simpa [groupElement_single_eq_one_add_X, add_pow_char, frobenius_def] using this.symm) f
  refine map_natCast (C (σ := Fin h) (R := ℤ_[p])) p ▸ AbsoluteGrothendieck.SurfaceGroupFreeCover.ci_dvd p _ _ fun d => (AbsoluteGrothendieck.SurfaceGroupFreeCover.up_dvd_iff p _).2 ?_
  rw [← coeff_map, map_sub, map_pow, show _ ^ p = _ from this]; simp
theorem lo_holds : LogarithmMeanOnOrbits := by
  intro p hp h ι g σ Q c lg P U H
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have it : ∀ j : ℕ, σ^[j] = ⇑(σ ^ j) := fun j => j.rec rfl fun j i => by rw [Function.iterate_succ, i, pow_succ]; rfl
  have fx : ∀ {ev n}, IsPointOfLevel ev n → ∀ f, ev (σ^[p ^ n] f) = ev f := fun l f => it _ ▸ DFunLike.congr_fun (eval_comp_pow_prime_pow_eq_self P l) f
  have un : ∀ N, IsUnit (∏ i ∈ range N, σ^[i] c) := fun N => IsUnit.prod_iff.2 fun i _ => it i ▸ U.map _
  have sm : ∀ {ev : padicIntMvPowerSeries p h →+* ℂ_[p]}, Continuous ev → ∀ N, lg (ev (∏ i ∈ range N, σ^[i] c)) = ∑ i ∈ range N, lg (ev (σ^[i] c)) := fun k N => N.rec (by simpa using padicLog_pow_of_norm_eq_one₂ H norm_one 0) fun N i => by
    rw [prod_range_succ, sum_range_succ, map_mul, H.1 _ _ (norm_eval_eq_one_of_isUnit k (un N)) (norm_eval_eq_one_of_isUnit k (it N ▸ U.map _)), i]
  have up : ∀ {ev n}, IsPointOfLevel ev n → lg (cb ev σ c (n + 1)) = p * lg (cb ev σ c n) := fun {ev n} l => by
    rw [cb, cb, sm l.1, sm l.1, pow_succ]
    exact (fun m : ℕ => m.rec (motive := fun m => ∑ i ∈ range (p ^ n * m), lg (ev (σ^[i] c)) = (m : ℂ_[p]) * ∑ i ∈ range (p ^ n), lg (ev (σ^[i] c))) (by simp) fun m i => by
      rw [Nat.mul_succ, add_comm, sum_range_add]; simp only [Function.iterate_add_apply, fx l, i, Nat.cast_succ]; ring) p
  have up' : ∀ {ev n}, IsPointOfLevel ev n → ∀ k, lg (cb ev σ c (n + k)) = p ^ k * lg (cb ev σ c n) := fun l k => k.rec (by simp) fun k i => by rw [Nat.add_succ, pow_succ, up (level_mono_of_le l (Nat.le_add_right _ _)), i]; ring
  obtain ⟨κ, hκ⟩ : ∃ κ : _ → ℂ_[p], ∀ ev n, IsPointOfLevel ev n → p ^ n * κ ev = lg (cb ev σ c n) := ⟨fun ev => if t : ∃ n, IsPointOfLevel ev n then lg (cb ev σ c t.choose) / p ^ t.choose else 0, fun ev n l => by
    beta_reduce
    rw [dif_pos ⟨n, l⟩, ← mul_div_assoc, ← up' (Exists.choose_spec (⟨n, l⟩ : ∃ n, IsPointOfLevel ev n)), add_comm, up' l, mul_div_cancel_left₀ _ (pow_ne_zero _ p0)]⟩
  refine ⟨κ, ⟨0, fun n => ?_⟩, fun ev n l => ⟨hκ ev n l, mul_left_cancel₀ (pow_ne_zero n p0) ?_, norm_eval_eq_one_of_isUnit l.1 (un _), fx l⟩⟩
  swap
  · have l' : IsPointOfLevel (ev.comp (σ : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h)) n := by simpa using lv_comp_pow P 1 l
    have := (sum_range_succ (fun i => lg (ev (σ^[i] c))) (p ^ n)).symm.trans (sum_range_succ' _ _)
    rw [hκ _ _ l, hκ _ _ l', cb, cb, sm l.1, sm l'.1]
    simpa [fx l, -Function.iterate_succ, Function.iterate_succ'] using this.symm
  obtain ⟨φ, cφ, e⟩ := exists_continuous_algHom_th (p := p) (h := h) (p • .id)
  replace e : ∀ a, φ (th p a) = th p a ^ p := fun a => (e a).trans (groupElement_nsmul a p)
  obtain ⟨v, hv⟩ := (U.map φ).exists_right_inv
  obtain ⟨w, hw⟩ := exists_log_eval_eq_prime_mul_eval H ((U.pow p).mul (.of_mul_eq_one_right _ hv)) (by rw [← hv, ← sub_mul]; exact (lo_fr cφ e c).mul_right v)
  replace hw : ∀ ev : padicIntMvPowerSeries p h →+* ℂ_[p], Continuous ev → p * lg (ev c) = p * ev w + lg (ev (φ c)) := fun ev k => by
    rw [← hw ev k, ← H.1 _ _ (norm_eval_eq_one_of_isUnit k ((U.pow p).mul (.of_mul_eq_one_right _ hv))) (norm_eval_eq_one_of_isUnit k (U.map φ)), ← map_mul, mul_assoc, mul_comm v, hv, mul_one, map_pow, padicLog_pow_of_norm_eq_one₂ H (norm_eval_eq_one_of_isUnit k U)]
  have cm : ∀ (j : ℕ) f, (σ ^ j) (φ f) = φ ((σ ^ j) f) := fun j => DFunLike.congr_fun (AbsoluteGrothendieck.SurfaceGroupFreeCover.up_ext p ((σ ^ j).toRingHom.comp φ) (φ.toRingHom.comp (σ ^ j).toRingHom) ((continuous_pow_and_pow_th P j).1.comp cφ) (cφ.comp (continuous_pow_and_pow_th P j).1) fun a => show (σ ^ j) (φ _) = φ ((σ ^ j) _) by
    rw [e, map_pow, (continuous_pow_and_pow_th P j).2, e])
  suffices ∃ f, ∀ ev, IsPointOfLevel ev n → ev f = lg (cb ev σ c n) from this.imp fun f z ev l => (z ev l).trans (hκ ev n l).symm
  induction n with
  | zero =>
    obtain ⟨r, hr⟩ := (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (p : ℤ_[p]) PadicInt.p_nonunit).exists_left_inv
    refine ⟨-(r • (p * w)), fun ev l => ?_⟩
    have q := hw ev l.1
    rw [show ev (φ c) = ev c from DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := ev.comp φ.toRingHom) (l.1.comp cφ) l.1 fun i => by
      have a := l.2 (Pi.single i 1)
      have b := congrArg ev (e (Pi.single i 1))
      rw [pow_zero, pow_one] at a
      rw [map_pow, a, one_pow, ← a] at b
      simpa [groupElement_single_eq_one_add_X] using b) c] at q
    have := congrArg (zC p) hr
    simp only [map_mul, map_sub, map_one, map_natCast] at this
    simp only [map_neg, continuous_eval_smul l.1, map_mul, map_natCast, cb, pow_zero, prod_range_one, Function.iterate_zero_apply]
    linear_combination zC p r * q + lg (ev c) * this
  | succ n i =>
    obtain ⟨f, i⟩ := i
    refine ⟨∑ j ∈ range (p ^ (n + 1)), (σ ^ j) w + φ f, fun ev l => mul_left_cancel₀ p0 ?_⟩
    have l' : IsPointOfLevel (ev.comp φ.toRingHom) n := ⟨l.1.comp cφ, fun a => by simpa [e, ← pow_mul, ← pow_succ'] using l.2 a⟩
    rw [map_add, show ev (φ f) = _ from i _ l', mul_add, ← up l', cb, cb, sm l.1, sm l'.1, map_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [it]; exact ((hw _ (lv_comp_pow P j l).1).trans (congrArg (fun x => _ + lg (ev x)) (cm j c))).symm
end ProPGrothendieck.CharacterVariety
