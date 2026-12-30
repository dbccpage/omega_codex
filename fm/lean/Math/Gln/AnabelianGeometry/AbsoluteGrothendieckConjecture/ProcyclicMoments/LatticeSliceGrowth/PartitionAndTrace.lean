import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.OrbitPreservesSlices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.FourierExpansion

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] {μ : Dist p (Lat p ι)} {Ψ : Module.End ℤ_[p] (Lat p ι)}
  {s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]} {k C₀ : ℕ}

theorem pc1_inj (hP : NormOneAddPowPowSubOne p) (hD : LatticePassData p μ Ψ s s'' k C₀) {y : Lat p ι} (hy : y ∈ FormCongruentOneSet p s k)
    (m β β' τ τ' : ℕ)
    (h1 : ‖s ((1 + (p : ℤ_[p]) ^ k) ^ β • (Ψ ^ τ) y) - s ((1 + (p : ℤ_[p]) ^ k) ^ β' • (Ψ ^ τ') y)‖ ≤
      (p : ℝ) ^ (-(k : ℤ)) * (p : ℝ) ^ (-(m : ℤ)))
    (h2 : ‖s'' ((1 + (p : ℤ_[p]) ^ k) ^ β • (Ψ ^ τ) y) - s'' ((1 + (p : ℤ_[p]) ^ k) ^ β' • (Ψ ^ τ') y)‖ ≤
      (p : ℝ) ^ (-(C₀ : ℤ)) * (p : ℝ) ^ (-(m : ℤ))) :
    ‖(β : ℤ_[p]) - β'‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ∧ ‖(τ : ℤ_[p]) - τ'‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  have hk : 2 ≤ k := by obtain ⟨-, -, -, h, h', -⟩ := hD; omega
  have hCk : C₀ ≤ k := by obtain ⟨-, -, -, -, h', -⟩ := hD; omega
  obtain ⟨hs1, hs2⟩ := pc1_sig hD hy τ τ'
  set b : ℤ_[p] := 1 + (p : ℤ_[p]) ^ k
  set A := ‖(β : ℤ_[p]) - β'‖
  set T := ‖(τ : ℤ_[p]) - τ'‖
  have hA0 : 0 ≤ A := norm_nonneg _
  have hT0 : 0 ≤ T := norm_nonneg _
  have hbA : ‖b ^ β - b ^ β'‖ = A * (p : ℝ) ^ (-(k : ℤ)) := pc1_pow_sub hP hk β β'
  have hb' : ‖b ^ β'‖ = 1 := by rw [norm_pow, pc1_b_norm k (by omega), one_pow]
  have hvU := pow_apply_mem_formCongruentOneSet hD hy τ
  have hσ : ‖s ((Ψ ^ τ) y)‖ = 1 := pc1_norm_one (lt_of_le_of_lt hvU (zpow_lt_one_of_neg₀ pc1_hp1 (by omega)))
  have pk := prime_zpow_pos (p := p) (-(k : ℤ))
  have pm := prime_zpow_pos (p := p) (-(m : ℤ))
  have pC := prime_zpow_pos (p := p) (-(C₀ : ℤ))
  have hk1 : (p : ℝ) ^ (-((k : ℤ) + 1)) < (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_lt_zpow_right₀ pc1_hp1 (by omega)
  have hkC : (p : ℝ) ^ (-(k : ℤ)) ≤ (p : ℝ) ^ (-(C₀ : ℤ)) := zpow_le (by omega)
  by_cases hTA : T ≤ A
  · rcases eq_or_lt_of_le hA0 with hA | hA
    · have hT : T = 0 := le_antisymm (hA ▸ hTA) hT0
      rw [← hA, hT]; exact ⟨pm.le, pm.le⟩
    · have e : s (b ^ β • (Ψ ^ τ) y) - s (b ^ β' • (Ψ ^ τ') y) =
          (b ^ β - b ^ β') * s ((Ψ ^ τ) y) + b ^ β' * (s ((Ψ ^ τ) y) - s ((Ψ ^ τ') y)) := by
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hX : ‖(b ^ β - b ^ β') * s ((Ψ ^ τ) y)‖ = A * (p : ℝ) ^ (-(k : ℤ)) := by
        rw [norm_mul, hbA, hσ, mul_one]
      have hY : ‖b ^ β' * (s ((Ψ ^ τ) y) - s ((Ψ ^ τ') y))‖ < A * (p : ℝ) ^ (-(k : ℤ)) := by
        rw [norm_mul, hb', one_mul]
        calc _ ≤ T * (p : ℝ) ^ (-((k : ℤ) + 1)) := hs1
          _ ≤ A * (p : ℝ) ^ (-((k : ℤ) + 1)) := mul_le_mul_of_nonneg_right hTA (prime_zpow_pos _).le
          _ < A * (p : ℝ) ^ (-(k : ℤ)) := mul_lt_mul_of_pos_left hk1 hA
      have hd := pc1_dom (hX ▸ hY)
      rw [← e, hX] at hd
      have hAm : A ≤ (p : ℝ) ^ (-(m : ℤ)) := by
        have := hd.trans h1
        rw [mul_comm ((p : ℝ) ^ (-(k : ℤ)))] at this
        exact le_of_mul_le_mul_right this pk
      exact ⟨hAm, hTA.trans hAm⟩
  · rw [not_le] at hTA
    have e : s'' (b ^ β • (Ψ ^ τ) y) - s'' (b ^ β' • (Ψ ^ τ') y) =
        b ^ β' * (s'' ((Ψ ^ τ) y) - s'' ((Ψ ^ τ') y)) + (b ^ β - b ^ β') * s'' ((Ψ ^ τ) y) := by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hX : ‖b ^ β' * (s'' ((Ψ ^ τ) y) - s'' ((Ψ ^ τ') y))‖ = T * (p : ℝ) ^ (-(C₀ : ℤ)) := by
      rw [norm_mul, hb', one_mul, hs2]
    have hY : ‖(b ^ β - b ^ β') * s'' ((Ψ ^ τ) y)‖ < T * (p : ℝ) ^ (-(C₀ : ℤ)) := by
      rw [norm_mul, hbA]
      calc A * (p : ℝ) ^ (-(k : ℤ)) * ‖s'' ((Ψ ^ τ) y)‖ ≤ A * (p : ℝ) ^ (-(k : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (mul_nonneg hA0 pk.le)
        _ = A * (p : ℝ) ^ (-(k : ℤ)) := mul_one _
        _ < T * (p : ℝ) ^ (-(k : ℤ)) := mul_lt_mul_of_pos_right hTA pk
        _ ≤ T * (p : ℝ) ^ (-(C₀ : ℤ)) := mul_le_mul_of_nonneg_left hkC hT0
    have hd := pc1_dom (hX ▸ hY)
    rw [← e, hX] at hd
    have hTm : T ≤ (p : ℝ) ^ (-(m : ℤ)) := by
      have := hd.trans h2
      rw [mul_comm ((p : ℝ) ^ (-(C₀ : ℤ)))] at this
      exact le_of_mul_le_mul_right this pC
    exact ⟨hTA.le.trans hTm, hTm⟩

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
