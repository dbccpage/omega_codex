import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Truncations

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)}

theorem truncateDegree_twistedAct_eq_twistedActOnTruncation (k : ℕ) (B : Matrix (Fin R) (Fin R) S.PS) (σ : padicInertiaSubgroup p)
    (x : Fin R → S.PS) :
    truncateDegree k (fun j => ∑ l, B j l * S.semilinearActPowerSeries σ (x l)) =
      twistedActOnTruncation 0 B (S.ι (S.chi σ : ℤ_[p])) k (fun jK => σ • truncateDegree k x jK) := by
  funext jK
  rw [truncateDegree_apply, map_sum]
  show _ = ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1,
    coeff q.1 (B jK.1 l) * S.ι (S.chi σ : ℤ_[p]) ^ (q.2 0) *
      extendByZeroMultiIndex (fun jK => σ • truncateDegree k x jK) l q.2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq2 := snd_mem_multiIndicesDegreeLe_of_mem_antidiagonal jK.2.2 hq
  have e : extendByZeroMultiIndex (fun jK => σ • truncateDegree k x jK) l q.2 = σ • coeff q.2 (x l) := by
    unfold extendByZeroMultiIndex; rw [dif_pos hq2]; rfl
  rw [e, coeff_semilinearActPowerSeries, mul_assoc]

theorem emb_coeff (F : padicIntMvPowerSeries p S.g) (I : Fin S.g →₀ ℕ) :
    coeff I (padicSeriesToLeafSeries rfl F : S.PS) = S.ι (coeff I F) := by
  show S.ι (coeff (Finsupp.equivMapDomain (finCongr rfl) I) F) = _
  rw [finCongr_refl, Finsupp.equivMapDomain_refl]

theorem taylorCoeffAt_emb (hι : ∀ a, S.ι a = (rankOneBaseCp p).ι a) (z : Fin S.g → ℂ_[p])
    (F : padicIntMvPowerSeries p S.g) (I : Fin S.g →₀ ℕ) :
    taylorCoeffAt z (padicSeriesToLeafSeries rfl F) I = padicSeriesTaylorCoeff p z F I := by
  unfold taylorCoeffAt padicSeriesTaylorCoeff
  congr 1
  funext J
  rw [emb_coeff, hι]

theorem norm_act_sub_self_apply_le {h : ℕ} (hh : S.h = h)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (hlat : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (hB : ∀ σ a, S.act σ (a ∘ Fin.cast hh) = act σ a ∘ Fin.cast hh)
    {N : ℕ} (σ : padicInertiaSubgroup p)
    (hσ : ∀ i j, (p : ℤ_[p]) ^ N ∣ latticeActionMatrixEntry p act σ i j - if i = j then 1 else 0)
    {n : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) (j : Fin S.h) :
    ‖(S.act σ a - a) j‖ ≤ (p : ℝ) ^ n * ((p : ℝ)⁻¹) ^ N := by
  classical
  set a' : padicRationalSpace p h := a ∘ Fin.cast hh.symm with ha'
  have haa : a = a' ∘ Fin.cast hh := by funext k; simp [ha']
  have hsingle : ∀ i, ∀ l, ‖(Pi.single i 1 : padicRationalSpace p h) l‖ ≤ 1 := by
    intro i l
    rcases eq_or_ne l i with rfl | hl
    · simp
    · simp [hl]
  have hmat : ∀ i l, act σ (Pi.single i 1) l = (latticeActionMatrixEntry p act σ i l : ℚ_[p]) := by
    intro i l
    unfold latticeActionMatrixEntry
    simp [hlat σ _ (hsingle i) l]
  have hsum : act σ a' = ∑ i, a' i • act σ (Pi.single i 1) := by
    conv_lhs => rw [show a' = ∑ i, a' i • (Pi.single i 1 : padicRationalSpace p h) from by
      funext l; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul]
  rw [haa, hB, Pi.sub_apply, Function.comp_apply, Function.comp_apply, hsum]
  set l := Fin.cast hh j with hl
  have e : (∑ i, a' i • act σ (Pi.single i 1)) l - a' l =
      ∑ i, a' i * ((latticeActionMatrixEntry p act σ i l : ℚ_[p]) - if i = l then 1 else 0) := by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hmat, mul_sub, Finset.sum_sub_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb0 : 0 ≤ (p : ℝ) ^ n * ((p : ℝ)⁻¹) ^ N := by positivity
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb0 fun i _ => ?_
  rw [norm_mul]
  have h1 : ‖a' i‖ ≤ (p : ℝ) ^ n := ha (Fin.cast hh.symm i)
  have h2 : ‖((latticeActionMatrixEntry p act σ i l : ℚ_[p]) - if i = l then 1 else 0)‖ ≤ ((p : ℝ)⁻¹) ^ N := by
    have hd := hσ i l
    have hcast : ((latticeActionMatrixEntry p act σ i l : ℚ_[p]) - if i = l then 1 else 0) =
        ((latticeActionMatrixEntry p act σ i l - if i = l then 1 else 0 : ℤ_[p]) : ℚ_[p]) := by
      split_ifs <;> simp
    rw [hcast, PadicInt.padic_norm_e_of_padicInt]
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hd
    calc ‖latticeActionMatrixEntry p act σ i l - if i = l then 1 else 0‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := hd
      _ = ((p : ℝ)⁻¹) ^ N := by rw [zpow_neg, zpow_natCast, inv_pow]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
