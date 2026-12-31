import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ResidueCardinalityPowers
import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductFinitelyManyPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.Proofs₂.ResidueCardinalityPowerLemmas

section
variable {k : Type} [Field k] [NumberField k]

def SinglePlaceLogTerm (f : PlaceExponentPair k → ℂ) (v : Pl k) (p : PlaceExponentPair k) : ℂ :=
  if p.1 = v then f p * ((Real.log (q p.1) : ℝ) : ℂ) else 0

lemma summable_singlePlaceLogTerm (h1 : NumberFieldPlaces.St_q1) (f : PlaceExponentPair k → ℂ) (v : Pl k) {C t x : ℝ}
    (hb : ∀ j, ‖f (v, j)‖ ≤ C * Qp (v, j) ^ t) (hx : t < x) :
    Summable fun p => ‖SinglePlaceLogTerm f v p‖ * Qp p ^ (-x) := by
  have hinj : Function.Injective fun j : ℕ+ => ((v, j) : PlaceExponentPair k) := fun a b h => by
    simpa using congrArg Prod.snd h
  refine (Function.Injective.summable_iff hinj ?_).1 ?_
  · intro p hp
    have hpv : p.1 ≠ v := fun h => hp ⟨p.2, by ext <;> simp [h]⟩
    simp [SinglePlaceLogTerm, hpv]
  have hq := one_lt_q h1 v
  have hq0 := q_pos h1 v
  have hlog := log_q_pos h1 v
  have hr0 : 0 ≤ q v ^ (t - x) := Real.rpow_nonneg hq0.le _
  have hr1 : q v ^ (t - x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hg : Summable fun j : ℕ+ => C * Real.log (q v) * (q v ^ (t - x)) ^ (j : ℕ) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * Real.log (q v))).comp_injective
      PNat.coe_injective
  refine hg.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (residueCardPow_pos h1 _).le _))
    (fun j => ?_)
  have hQt : Qp ((v, j) : PlaceExponentPair k) ^ t = (q v ^ t) ^ (j : ℕ) := residueCardPow_rpow h1 _ t
  have hQx : Qp ((v, j) : PlaceExponentPair k) ^ (-x) = (q v ^ (-x)) ^ (j : ℕ) := residueCardPow_rpow h1 _ (-x)
  have hqq : q v ^ (t - x) = q v ^ t * q v ^ (-x) := by
    rw [← Real.rpow_add hq0]; ring_nf
  have hn : ‖SinglePlaceLogTerm f v ((v, j) : PlaceExponentPair k)‖ = ‖f (v, j)‖ * Real.log (q v) := by
    simp [SinglePlaceLogTerm, Complex.norm_real, abs_of_pos hlog]
  show ‖SinglePlaceLogTerm f v ((v, j) : PlaceExponentPair k)‖ * Qp ((v, j) : PlaceExponentPair k) ^ (-x) ≤ C * Real.log (q v) * (q v ^ (t - x)) ^ (j : ℕ)
  rw [hn, hQx, hqq, mul_pow]
  have hb' := hb j
  rw [hQt] at hb'
  have hpx : 0 ≤ (q v ^ (-x)) ^ (j : ℕ) := pow_nonneg (Real.rpow_nonneg hq0.le _) _
  calc ‖f (v, j)‖ * Real.log (q v) * (q v ^ (-x)) ^ (j : ℕ)
      ≤ C * (q v ^ t) ^ (j : ℕ) * Real.log (q v) * (q v ^ (-x)) ^ (j : ℕ) := by
        gcongr
    _ = C * Real.log (q v) * ((q v ^ t) ^ (j : ℕ) * (q v ^ (-x)) ^ (j : ℕ)) := by ring

lemma lw_eq_lw_add_sum_sdiff (S S' : Finset (Pl k)) (hSS : S ⊆ S') (f : PlaceExponentPair k → ℂ) (p : PlaceExponentPair k) :
    lw S f p = lw S' f p + ∑ v ∈ S' \ S, SinglePlaceLogTerm f v p := by
  classical
  simp only [SinglePlaceLogTerm, Finset.sum_ite_eq', Finset.mem_sdiff, lw]
  by_cases h : p.1 ∈ S
  · simp [h, hSS h]
  · by_cases h' : p.1 ∈ S' <;> simp [h, h']

end

theorem main : DirichletAnalysis.St_pole → NumberFieldPlaces.St_q1 → GeneralLinearForms.EulerProductPoles.St_fin := by
  intro hpole h1 k _ _ S S' f J a hSS hb
  have Pa : DirichletSeriesPoleRules (Qp (k := k)) := hpole (PlaceExponentPair k) Qp (one_lt_primePowerNorm h1)
  have hD : PoleOn Qp J (fun p => ((S' \ S).val.map fun v => SinglePlaceLogTerm f v p).sum)
      (((S' \ S).val.map fun _ => (0 : ℂ)).sum) := by
    refine Pa.sum (Pl k) (S' \ S).val J (fun v => SinglePlaceLogTerm f v) (fun _ => 0) fun v hv => ?_
    have hv' := Finset.mem_sdiff.1 hv
    obtain ⟨C, t, hJ, hbv⟩ := hb v hv'.1 hv'.2
    exact Pa.mono (Ioi t) J _ 0 (fun x hx => hJ x hx)
      (Pa.conv _ t fun x hx => summable_singlePlaceLogTerm h1 f v hbv hx)
  have h0 : ((S' \ S).val.map fun _ => (0 : ℂ)).sum = 0 := by simp
  rw [h0] at hD
  have hsplit : ∀ p, lw S f p = lw S' f p + ((S' \ S).val.map fun v => SinglePlaceLogTerm f v p).sum :=
    fun p => lw_eq_lw_add_sum_sdiff S S' hSS f p
  unfold HasSimplePoleOnLogDerivSeries
  constructor
  · intro h
    have h2 := Pa.add J _ _ a _ h (Pa.smul J _ 0 (-1) hD)
    have e : (fun p => lw S f p + -1 * ((S' \ S).val.map fun v => SinglePlaceLogTerm f v p).sum) = lw S' f := by
      funext p; rw [hsplit p]; ring
    rw [e] at h2
    simpa using h2
  · intro h
    have h2 := Pa.add J _ _ a 0 h hD
    have e : (fun p => lw S' f p + ((S' \ S).val.map fun v => SinglePlaceLogTerm f v p).sum) = lw S f := by
      funext p; rw [hsplit p]
    rw [e, add_zero] at h2
    exact h2

end GeneralLinearForms.Proofs₂.EulerProductFinitelyManyPlaces
