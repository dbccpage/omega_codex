import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.WeightVectors
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
  Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R N : ℕ}
variable {V : Type} [Group V] [TopologicalSpace V] {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem log_l1_comb (hμ : IsMagnusSeries₂ p b μ) (hN : N ≤ 3) (z : V) :
    log_l1 p (mu0 p μ N z - truncOne) = (1 / 6 : ℂ_[p]) • ((-11 : ℂ_[p]) • mu0 p μ N (z ^ 0)
      + (18 : ℂ_[p]) • mu0 p μ N (z ^ 1) + (-9 : ℂ_[p]) • mu0 p μ N (z ^ 2)
      + (2 : ℂ_[p]) • mu0 p μ N (z ^ 3)) := by
  have h := log_P_comb p (mu0 p μ N z - truncOne) 1
  rw [one_smul, mul_one, mul_one] at h
  rw [← h]
  simp only [log_pow p hμ hN]
  push_cast
  rfl

theorem log_l1_fix (hμ : IsMagnusSeries₂ p b μ) (hN : N ≤ 3) (z : V) (σ : padicInertiaSubgroup p) (j : W0 R N) :
    σ • log_l1 p (mu0 p μ N z - truncOne) j = log_l1 p (mu0 p μ N z - truncOne) j := by
  rw [log_l1_comb p hμ hN]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mu0]
  set φ := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ with hφ
  have hio : ∀ y : ℤ_[p], φ (padicIntToComplexPadic p y) = padicIntToComplexPadic p y := fun y => inertia_smul_padicIntToComplexPadic p σ y
  show φ _ = _
  simp only [map_mul, map_add, map_neg, map_div₀, map_one, map_ofNat, hio]

theorem log_app_mu {H : Subgroup (padicInertiaSubgroup p)} (ρ : H →* MulAut V) (f f' : H → V)
    (B : padicInertiaSubgroup p → Matrix (W0 R N) (W0 R N) ℤ_[p]) (σ : H)
    (h : ∀ (v : V) (w : W0 R N), μ (f σ * ρ σ v * (f' σ)⁻¹) w.1 = ∑ w', B σ w w' * μ v w'.1) (v : V) :
    infiniteMatrixMulVec p (repMatrixComplexPadic p B σ) (mu0 p μ N v) = mu0 p μ N (f σ * ρ σ v * (f' σ)⁻¹) := by
  funext w
  simp only [app_eq, mu0, repMatrixComplexPadic, h, map_sum, map_mul]

theorem log_log : LogarithmProperties p := by
  intro H V _ _ _ _ _ _ ρ R b μ _ hμ f z ⟨e, he, he1, H2, hH2o, _, hAt⟩ Θ
    ⟨H1, B, hH1o, hyp172, hact, _, hD⟩
  have hx0 : (mu0 p μ 3 z - truncOne : W0 R 3 → ℂ_[p]) emptyWord = 0 := by simp [magnusTruncation_emptyWord p hμ, truncOne]
  refine ⟨log_l1 p (mu0 p μ 3 z - truncOne), ?_, fun i => ?_, ?_⟩
  · simp [log_l1, truncMul_emptyWord, hx0]
  · simp [log_l1, truncMul_apply_one_letter, truncMul_emptyWord, hx0, mu0, truncOne]
  · have h := log_eig p H1 (H1 ⊓ H2) B Θ hD (hH1o.inter hH2o) inf_le_left
      (log_l1 p (mu0 p μ 3 z - truncOne)) (log_l1_fix p hμ le_rfl z) 1 ?_
    · simpa using h
    · intro σ hσ
      have hσH : σ ∈ H := hyp172 hσ.1
      have hz := hAt ⟨σ, hσH⟩ hσ.2
      have hn : ∀ n : ℕ, infiniteMatrixMulVec p (repMatrixComplexPadic p B σ) (mu0 p μ 3 (z ^ n)) =
          log_P p (mu0 p μ 3 z - truncOne) ((n : ℂ_[p]) * padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)) := by
        intro n
        rw [log_app_mu p ρ f f B ⟨σ, hσH⟩ (hact ⟨σ, hσH⟩ hσ.1), map_pow, ← conj_pow, hz, ← map_pow,
          ← ofAdd_nsmul, log_exp p hμ le_rfl e he, he1, nsmul_eq_mul,
          show padicIntToComplexPadic p ((n : ℤ_[p]) * inertiaCyclotomicCharVal p σ) = padicIntToComplexPadic p (n : ℤ_[p]) * padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)
            from map_mul _ _ _,
          show padicIntToComplexPadic p (n : ℤ_[p]) = (n : ℂ_[p]) from map_natCast _ n]
      rw [pow_one, ← log_P_comb p (mu0 p μ 3 z - truncOne) (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)),
        log_l1_comb p hμ le_rfl]
      simp only [app_smul, app_add, hn]
      push_cast
      rw [zero_mul, one_mul]

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
