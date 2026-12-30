import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Operator.Linearity

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem sharpRadiusElement_norm_pos_and_lt_one {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (vb : Cb) (n : ℕ) (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) :
    0 < ‖sharpRadiusElement p TD vb n‖ ∧ ‖sharpRadiusElement p TD vb n‖ < 1 := by
  unfold sharpRadiusElement
  rw [TD.sharp_norm]
  set y := (iterateFrobeniusEquiv Cb p (n + 2)).symm vb with hy
  have hyp : y ^ (p ^ (n + 2)) = vb := by
    have := (iterateFrobeniusEquiv Cb p (n + 2)).apply_symm_apply vb
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
    exact this
  have hN : p ^ (n + 2) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hn : ‖y‖ ^ (p ^ (n + 2)) = ‖vb‖ := by rw [← norm_pow, hyp]
  constructor
  · rcases (norm_nonneg y).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hN] at hn; linarith
  · by_contra hc
    push Not at hc
    have := one_le_pow₀ (n := p ^ (n + 2)) hc
    linarith

theorem op_fin1 (m : Fin 1 →₀ ℕ) : m = Finsupp.single 0 (m 0) := by
  refine Finsupp.ext fun a => ?_
  fin_cases a
  simp

variable {R : ℕ}

def seriesMonomial (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℂ_[p]) : (rankOneBaseCp p).PS :=
  (MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) k) a : MvPowerSeries (Fin 1) ℂ_[p])

theorem seqToPowerSeries_single (c : ℂ_[p]) (j : Fin R) (k : ℕ) :
    seqToPowerSeries p c (Pi.single (j, k) (1 : ℂ_[p])) = Pi.single j (seriesMonomial p k (c ^ k)⁻¹) := by
  funext i
  refine MvPowerSeries.ext fun (m : Fin 1 →₀ ℕ) => ?_
  show (Pi.single (j, k) (1 : ℂ_[p]) : Fin R × ℕ → ℂ_[p]) (i, m 0) * (c ^ m 0)⁻¹ =
    MvPowerSeries.coeff m ((Pi.single j (seriesMonomial p k (c ^ k)⁻¹) : Fin R → (rankOneBaseCp p).PS) i :
      MvPowerSeries (Fin 1) ℂ_[p])
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same]
    show _ = MvPowerSeries.coeff m
      (MvPowerSeries.monomial (Finsupp.single (0 : Fin 1) k) (c ^ k)⁻¹ : MvPowerSeries (Fin 1) ℂ_[p])
    rw [MvPowerSeries.coeff_monomial]
    by_cases hm : m 0 = k
    · have : m = Finsupp.single 0 k := by rw [op_fin1 m, hm]
      rw [if_pos this, ← hm, Pi.single_eq_same, one_mul]
    · have : m ≠ Finsupp.single 0 k := fun h => hm (by rw [h]; simp)
      rw [if_neg this, Pi.single_eq_of_ne (by simp [hm]), zero_mul]
  · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (by simp [hij]), zero_mul]
    rfl

theorem op_mulVec_mul (T : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS) (g : (rankOneBaseCp p).PS)
    (f : Fin R → (rankOneBaseCp p).PS) : T.mulVec (fun i => g * f i) = fun i => g * T.mulVec f i := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  congr 1
  funext k
  ring

theorem op_zero_of_small {r : ℝ} (hr : 0 < r) {f : Fin R → (rankOneBaseCp p).PS}
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) (h : ∀ ε : ℝ, 0 < ε → vectorGaussNorm r f ≤ ε) :
    f = 0 := by
  funext i
  refine MvPowerSeries.ext fun t => ?_
  have hg : polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) (f i) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.polyradiusGaussNorm_le_vectorGaussNorm r (f ·) i).trans (h ε hε)
  have h1 := (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm (hf i) t).trans hg
  have hpos : 0 < t.prod fun (x : Fin (rankOneBaseCp p).g) (y : ℕ) => (fun _ => r) x ^ y :=
    Finset.prod_pos fun _ _ => pow_pos hr _
  have : ‖MvPowerSeries.coeff t (f i)‖ ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos hc hpos
    linarith
  rw [Pi.zero_apply, map_zero]
  exact norm_le_zero_iff.1 this

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
