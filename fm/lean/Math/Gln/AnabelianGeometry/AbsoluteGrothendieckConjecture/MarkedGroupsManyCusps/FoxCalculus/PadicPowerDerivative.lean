import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.Defs
namespace AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {d : ℕ}

theorem eq_padicInt_of_eq_on_nat_of_locallyConstant (f f' : ℤ_[p] → padicIntMvPowerSeries p d)
    (hf : ∀ k, IsLocallyConstant fun t => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (f t))
    (hf' : ∀ k, IsLocallyConstant fun t => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (f' t))
    (h : ∀ n : ℕ, f n = f' n) (t : ℤ_[p]) : f t = f' t := by
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  rw [← Ideal.Quotient.eq]
  set U : Set ℤ_[p] := {s | Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (f s) =
      Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (f t) ∧ Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (f' s) =
      Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (f' t)} with hU
  have hUo : IsOpen U := ((hf k).isOpen_fiber _).inter ((hf' k).isOpen_fiber _)
  obtain ⟨n, hn⟩ := PadicInt.denseRange_natCast.exists_mem_open hUo ⟨t, rfl, rfl⟩
  rw [← hn.1, ← hn.2, h n]

variable {W : Type} [Group W] [TopologicalSpace W]

theorem ofAdd_natCast_eq_ofAdd_one_pow (n : ℕ) :
    Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
  rw [← ofAdd_nsmul, nsmul_one]

theorem map_padicPow_eq_one_of_map_eq_one (θ : W →* padicIntMvPowerSeries p d)
    (hθlc : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (θ v))
    (e : Multiplicative ℤ_[p] →* W) (he : Continuous e) (hx : θ (e (Multiplicative.ofAdd 1)) = 1)
    (t : ℤ_[p]) : θ (e (Multiplicative.ofAdd t)) = 1 := by
  refine eq_padicInt_of_eq_on_nat_of_locallyConstant p (fun s => θ (e (Multiplicative.ofAdd s))) (fun _ => 1)
    (fun k => (hθlc k).comp_continuous (he.comp continuous_ofAdd))
    (fun k => IsLocallyConstant.const _) (fun n => ?_) t
  simp only [ofAdd_natCast_eq_ofAdd_one_pow, map_pow, hx, one_pow]

theorem isLocallyConstant_mk_smul_padicInt (c : padicIntMvPowerSeries p d) (k : ℕ) :
    IsLocallyConstant fun t : ℤ_[p] => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (t • c) := by
  refine isLocallyConstant_of_factors_through (isLocallyConstant_toZModPow₃ k) fun s t hst => ?_
  rw [Ideal.Quotient.eq, ← sub_smul, mem_maximalIdeal_pow_iff_dvd_coeff₂]
  intro M
  rw [coeff_smul]
  have h1 : (p : ℤ_[p]) ^ k ∣ s - t := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hst,
      sub_self]
  exact ((pow_dvd_pow _ (Nat.sub_le k _)).trans h1).mul_right _

theorem derivation_padicPow_eq_smul (D : W → padicIntMvPowerSeries p d) (θ : W →* padicIntMvPowerSeries p d)
    (hD : ∀ v w, D (v * w) = D v + θ v * D w)
    (hDlc : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (D v))
    (e : Multiplicative ℤ_[p] →* W) (he : Continuous e) (hx : θ (e (Multiplicative.ofAdd 1)) = 1)
    (t : ℤ_[p]) : D (e (Multiplicative.ofAdd t)) = t • D (e (Multiplicative.ofAdd 1)) := by
  have hpow : ∀ n : ℕ, D (e (Multiplicative.ofAdd 1) ^ n) = (n : ℤ_[p]) • D (e (Multiplicative.ofAdd 1)) := by
    intro n
    induction n with
    | zero =>
      have h := hD 1 1
      rw [mul_one, map_one, one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_smul]
      exact add_eq_left.mp h.symm
    | succ n ih =>
      rw [pow_succ, hD, ih, map_pow, hx, one_pow, one_mul, Nat.cast_succ, add_smul, one_smul]
  refine eq_padicInt_of_eq_on_nat_of_locallyConstant p (fun s => D (e (Multiplicative.ofAdd s)))
    (fun s => s • D (e (Multiplicative.ofAdd 1)))
    (fun k => (hDlc k).comp_continuous (he.comp continuous_ofAdd))
    (fun k => isLocallyConstant_mk_smul_padicInt p _ k) (fun n => ?_) t
  simp only [ofAdd_natCast_eq_ofAdd_one_pow, map_pow, hpow]

end
end AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
