import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitSums.FourierExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.BinomialEstimate

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.D
noncomputable section

def VanishingSumUnitInvariance (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (e : ℚ_[p] → ℂ_[p]), IsAddCharWithIntegerKernel p e → ∀ (N : ℕ) (T : Type) (s : Finset T) (z : T → ℚ_[p])
    (n : T → ℤ),
    ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) * e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) = 0 →
    ∀ w : ℤ_[p], ‖w‖ = 1 →
      ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) *
        e ((w : ℚ_[p]) * (n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) = 0

def BoundedCharacterExpansion (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (e : ℚ_[p] → ℂ_[p]), IsAddCharWithIntegerKernel p e → ∀ (N : ℕ) (T : Type) (s : Finset T) (z : T → ℚ_[p])
    (n : T → ℤ), ∃ a : ℕ → ℚ_[p],
    ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) * e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) =
      ∑ j ∈ Finset.range (p ^ N), algebraMap ℚ_[p] ℂ_[p] (a j) *
        e ((j : ℚ_[p]) / (p : ℚ_[p]) ^ N) ∧
    ∀ j, ‖a j‖ ≤ p * ‖∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) *
      e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ N)‖

def CharacterOrbitBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (e : ℚ_[p] → ℂ_[p]), IsAddCharWithIntegerKernel p e → ∀ k N : ℕ, 2 ≤ k → k ≤ N → ∀ w : ℤ_[p],
    ‖w - 1‖ = (p : ℝ) ^ (-(k : ℤ)) → ∀ j : ℤ,
    ‖∑ β ∈ Finset.range (p ^ (N - k)),
        e (((w ^ β : ℤ_[p]) : ℚ_[p]) * (j : ℚ_[p]) / (p : ℚ_[p]) ^ N)‖ ≤
      (p : ℝ) ^ (-((N - k : ℕ) : ℤ))

variable {p : ℕ} [Fact p.Prime]

theorem sum_range_mul_of_periodic {M : Type} [AddCommMonoid M] (g : ℕ → M) (P : ℕ)
    (hg : ∀ β, g (β + P) = g β) (r : ℕ) :
    ∑ β ∈ Finset.range (P * r), g β = r • ∑ β ∈ Finset.range P, g β := by
  have hg' : ∀ q β, g (P * q + β) = g β := by
    intro q
    induction q with
    | zero => intro β; simp
    | succ q ih => intro β; rw [show P * (q + 1) + β = (P * q + β) + P by ring, hg, ih]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show P * (r + 1) = P * r + P by ring, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl (fun β _ => hg' r β)

theorem scalarOrbitSumBound_of_expansion_of_orbit_bound (hwd : VanishingSumUnitInvariance p) (hint : BoundedCharacterExpansion p) (horb : CharacterOrbitBound p) : ScalarOrbitSumBound p := by
  classical
  intro ι _ μ k m b f S hμ hk hb hf hper F hF
  obtain ⟨e, he⟩ := d_exists_e (p := p)
  obtain ⟨n₀, hn₀⟩ := locallyConstantHasLevel_holds (p := p) ι ℂ_[p] f
  set N := n₀ + k + m with hN
  have hfN : Lev p f N := d_lev_mono hn₀ (by omega)
  have hq : ∀ x, ∃ q : ℚ_[p], f x = algebraMap ℚ_[p] ℂ_[p] q := by
    intro x
    by_cases hx : x ∈ S
    · exact ⟨1, by rw [(hf x).1 hx, map_one]⟩
    · exact ⟨0, by rw [(hf x).2 hx, map_zero]⟩
  obtain ⟨T, s, z, n, hG⟩ := fourier_mass_comp_smul_eq_sum_character he μ hμ N f hfN hq
  have hμf : μ f = ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) *
      e ((n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) := by
    rw [hG 1 1 (mul_one 1) f (fun x => by rw [one_smul])]
    apply Finset.sum_congr rfl
    intro t _
    rw [PadicInt.coe_one, one_mul]
  obtain ⟨a, hya, ha⟩ := hint e he N T s z n
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb1' : ‖b - 1‖ < ‖(1 : ℤ_[p])‖ := by
    rw [hb, norm_one]; exact zpow_lt_one_of_neg₀ hp1 (by omega)
  have hb1 : ‖b‖ = 1 := by rw [AbsoluteGrothendieck.SecondMomentModules.Pure.padicInt_norm_eq_of_norm_sub_lt p hb1', norm_one]
  set w : ℤ_[p] := b.inv with hwdef
  have hbw : b * w = 1 := PadicInt.mul_inv hb1
  have hw1 : ‖w‖ = 1 := by
    have h := congrArg norm hbw
    rw [norm_mul, hb1, one_mul, norm_one] at h
    exact h
  have hwk : ‖w - 1‖ = (p : ℝ) ^ (-(k : ℤ)) := by
    have : w - 1 = w * (1 - b) := by
      rw [mul_sub, mul_one, mul_comm, hbw]
    rw [this, norm_mul, hw1, one_mul, norm_sub_rev, hb]
  have hcomb : ∀ w' : ℤ_[p], ‖w'‖ = 1 →
      ∑ t ∈ s, algebraMap ℚ_[p] ℂ_[p] (z t) *
          e ((w' : ℚ_[p]) * (n t : ℚ_[p]) / (p : ℚ_[p]) ^ N) =
        ∑ j ∈ Finset.range (p ^ N), algebraMap ℚ_[p] ℂ_[p] (a j) *
          e ((w' : ℚ_[p]) * ((j : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ N) := by
    intro w' hw'
    have h0 : ∑ t ∈ s.disjSum (Finset.range (p ^ N)),
        algebraMap ℚ_[p] ℂ_[p] (Sum.elim z (fun j => -a j) t) *
          e (((Sum.elim n (fun j : ℕ => (j : ℤ)) t : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ N) = 0 := by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr, map_neg, neg_mul, Finset.sum_neg_distrib,
        Int.cast_natCast]
      rw [add_neg_eq_zero]
      exact hya
    have h1 := hwd e he N (T ⊕ ℕ) _ _ _ h0 w' hw'
    rw [Finset.sum_disjSum] at h1
    simp only [Sum.elim_inl, Sum.elim_inr, map_neg, neg_mul, Finset.sum_neg_distrib] at h1
    exact add_neg_eq_zero.mp h1
  have hsum : ∀ β, μ (F β) = ∑ j ∈ Finset.range (p ^ N), algebraMap ℚ_[p] ℂ_[p] (a j) *
      e (((w ^ β : ℤ_[p]) : ℚ_[p]) * ((j : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ N) := by
    intro β
    rw [hG (b ^ β) (w ^ β) (by rw [← mul_pow, hbw, one_pow]) (F β) (hF β)]
    exact hcomb (w ^ β) (by rw [norm_pow, hw1, one_pow])
  have hper' : ∀ β, μ (F (β + p ^ m)) = μ (F β) := by
    intro β
    congr 1
    ext x
    rw [hF, hF, add_comm β, pow_add, mul_smul, hper]
  obtain ⟨r, hr⟩ : ∃ r, N - k = m + r := ⟨N - k - m, by omega⟩
  have norms_le_uniformBound : ∑ β ∈ Finset.range (p ^ (N - k)), μ (F β) =
      (p ^ r : ℕ) • ∑ β ∈ Finset.range (p ^ m), μ (F β) := by
    rw [hr, pow_add]
    exact sum_range_mul_of_periodic (fun β => μ (F β)) (p ^ m) hper' _
  have hbound : ‖∑ β ∈ Finset.range (p ^ (N - k)), μ (F β)‖ ≤
      p * ‖μ f‖ * (p : ℝ) ^ (-((N - k : ℕ) : ℤ)) := by
    simp only [hsum]
    rw [Finset.sum_comm]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro j _
    rw [← Finset.mul_sum, norm_mul, norm_algebraMap', hμf]
    exact mul_le_mul (ha j) (horb e he k N hk (by omega) w hwk j) (norm_nonneg _)
      (by positivity)
  rw [norms_le_uniformBound, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, d_norm_p_C, hr] at hbound
  set X : ℝ := ((p : ℝ)⁻¹) ^ r with hX
  have hX0 : 0 < X := by positivity
  have e1 : (p : ℝ) ^ (-((m + r : ℕ) : ℤ)) = (p : ℝ) ^ (-(m : ℤ)) * X := by
    rw [hX, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hpR.ne']
    congr 1
    push_cast
    ring
  rw [e1] at hbound
  have key : ‖∑ β ∈ Finset.range (p ^ m), μ (F β)‖ * X ≤
      ((p : ℝ) * (p : ℝ) ^ (-(m : ℤ)) * ‖μ f‖) * X := by
    calc ‖∑ β ∈ Finset.range (p ^ m), μ (F β)‖ * X =
        X * ‖∑ β ∈ Finset.range (p ^ m), μ (F β)‖ := mul_comm _ _
      _ ≤ p * ‖μ f‖ * ((p : ℝ) ^ (-(m : ℤ)) * X) := hbound
      _ = ((p : ℝ) * (p : ℝ) ^ (-(m : ℤ)) * ‖μ f‖) * X := by ring
  exact le_of_mul_le_mul_right key hX0

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
