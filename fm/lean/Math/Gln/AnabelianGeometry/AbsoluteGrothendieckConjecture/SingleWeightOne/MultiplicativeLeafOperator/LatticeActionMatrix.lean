import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.VariableRenaming

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem norm_single_one_le_one (i : Fin h) : ∀ k, ‖(Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) k‖ ≤ 1 := by
  intro k
  by_cases hk : k = i
  · subst hk; simp
  · rw [Pi.single_eq_of_ne hk, norm_zero]; exact zero_le_one

theorem coe_latticeActionMatrix (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (σ : padicInertiaSubgroup p) (i j : Fin h) :
    (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (latticeActionMatrixEntry p act σ i j) = act σ (Pi.single i 1) j := by
  have hx := hint σ _ (norm_single_one_le_one i) j
  have e : latticeActionMatrixEntry p act σ i j = ⟨act σ (Pi.single i 1) j, hx⟩ := dif_pos hx
  rw [e]
  rfl

theorem latticeActionMatrix_mul (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (σ τ : padicInertiaSubgroup p) : Matrix.of (latticeActionMatrixEntry p act (σ * τ)) =
      Matrix.of (latticeActionMatrixEntry p act τ) * Matrix.of (latticeActionMatrixEntry p act σ) := by
  refine Matrix.ext fun i k => ?_
  have key : (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (latticeActionMatrixEntry p act (σ * τ) i k) =
      (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) ((Matrix.of (latticeActionMatrixEntry p act τ) *
        Matrix.of (latticeActionMatrixEntry p act σ)) i k) := by
    rw [coe_latticeActionMatrix act hint, Matrix.mul_apply, map_sum]
    simp only [map_mul, Matrix.of_apply, coe_latticeActionMatrix act hint]
    change act σ (act τ (Pi.single i 1)) k = _
    conv_lhs => rw [pi_eq_sum_univ (act τ (Pi.single i 1))]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hs : (fun j1 => if j = j1 then (1 : ℚ_[p]) else 0) = Pi.single j 1 := by
      funext j1; rw [Pi.single_apply]; exact if_congr eq_comm rfl rfl
    rw [hs]
  exact Subtype.ext key

theorem mat_mul_unused : True := by
  trivial

theorem latticeActionMatrix_eventually_congr_one (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hc : ∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ i j,
      (p : ℤ_[p]) ^ k ∣ latticeActionMatrixEntry p act σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hev : ∀ i j : Fin h, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p),
      ‖act σ (Pi.single i 1) j - act 1 (Pi.single i 1) j‖ < (p : ℝ) ^ (-(k : ℤ)) := by
    intro i j
    have hcj : Continuous fun σ : padicInertiaSubgroup p => act σ (Pi.single i 1) j :=
      (continuous_apply j).comp (hc _)
    have := (Metric.tendsto_nhds.1 (hcj.tendsto 1)) _ hpos
    filter_upwards [this] with σ hσ
    rwa [dist_eq_norm] at hσ
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
  filter_upwards [hev i j] with σ hσ
  rw [map_one] at hσ
  change ‖act σ (Pi.single i 1) j - (Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) j‖ < _ at hσ
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  have e : (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])
      (latticeActionMatrixEntry p act σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j) =
      act σ (Pi.single i 1) j - (Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) j := by
    rw [map_sub, coe_latticeActionMatrix act hint]
    congr 1
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij, Pi.single_eq_of_ne (Ne.symm hij)]; simp
  rw [PadicInt.norm_def]
  change ‖(PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (latticeActionMatrixEntry p act σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)‖ ≤ _
  rw [e]
  exact hσ.le

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
