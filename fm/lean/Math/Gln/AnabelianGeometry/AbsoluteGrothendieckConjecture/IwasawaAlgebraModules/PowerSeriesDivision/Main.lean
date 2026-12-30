import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.PowerSeriesDivision.MonomialDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.PowerSeriesDivision.AdicSeparation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesDivision₂
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt IsLocalRing
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev DivisionCoeffIndex (h N : ℕ) : Type := (Fin h → Fin N) ⊕ (Fin h × (Fin h →₀ ℕ))

def divQc {h N : ℕ} (c : DivisionCoeffIndex h N → ℤ_[p]) (i : Fin h) : padicIntMvPowerSeries p h :=
  divMk p fun K => c (Sum.inr (i, K))

theorem div_Qc_add {h N : ℕ} (c d : DivisionCoeffIndex h N → ℤ_[p]) (i : Fin h) :
    divQc p (c + d) i = divQc p c i + divQc p d i :=
  rfl

theorem div_Qc_smul {h N : ℕ} (a : ℤ_[p]) (c : DivisionCoeffIndex h N → ℤ_[p]) (i : Fin h) :
    divQc p (a • c) i = a • divQc p c i :=
  rfl

def divPhi (h N : ℕ) (g : Fin h → padicIntMvPowerSeries p h) : (DivisionCoeffIndex h N → ℤ_[p]) →ₗ[ℤ_[p]] padicIntMvPowerSeries p h where
  toFun c := ∑ M, c (Sum.inl M) • ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ) + ∑ i, divQc p c i * g i
  map_add' c d := by
    simp only [div_Qc_add, Pi.add_apply, add_smul, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' a c := by
    simp only [div_Qc_smul, Pi.smul_apply, smul_eq_mul, mul_smul, smul_mul_assoc, RingHom.id_apply,
      smul_add, Finset.smul_sum]

theorem div_modp (h N : ℕ) (g u : Fin h → padicIntMvPowerSeries p h)
    (hg : ∀ i, g i = X i ^ N + (C (p : ℤ_[p]) : padicIntMvPowerSeries p h) * u i) :
    Function.Surjective ((maximalIdeal ℤ_[p] • (⊤ : Submodule ℤ_[p] (padicIntMvPowerSeries p h))).mkQ ∘ₗ
      divPhi p h N g) := by
  intro y
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨Sum.elim (fun M => coeff (boundedExponentFinsupp M) f) (fun iK => coeff iK.2 (firstLargeExponentQuotient p N f iK.1)), ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have hs := div_split p N f
  have e : divPhi p h N g (Sum.elim (fun M => coeff (boundedExponentFinsupp M) f)
        (fun iK => coeff iK.2 (firstLargeExponentQuotient p N f iK.1))) - f =
      (C (p : ℤ_[p]) : padicIntMvPowerSeries p h) * ∑ i, firstLargeExponentQuotient p N f i * u i := by
    calc _ = (∑ M : Fin h → Fin N, coeff (boundedExponentFinsupp M) f • ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ) +
            ∑ i, firstLargeExponentQuotient p N f i * g i) -
          (∑ M : Fin h → Fin N, coeff (boundedExponentFinsupp M) f • ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ) +
            ∑ i, (X i : padicIntMvPowerSeries p h) ^ N * firstLargeExponentQuotient p N f i) := by
          rw [← hs]
          rfl
      _ = _ := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg i]
          ring
  rw [e, ← pow_one (maximalIdeal ℤ_[p]), div_mem_ps]
  intro K
  rw [coeff_C_mul, pow_one]
  exact Dvd.intro _ rfl

theorem div_main : PowerSeriesDivisionStep p := by
  intro h N g hg f
  choose u hu using hg
  have := div_haus p h
  obtain ⟨d, hd⟩ := surjective_of_mkQ_comp_surjective (I := maximalIdeal ℤ_[p])
    (div_modp p h N g u hu) f
  refine ⟨fun M => d (Sum.inl M), ?_⟩
  have e : f - ∑ M, d (Sum.inl M) • ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ) =
      ∑ i, divQc p d i * g i := by
    rw [← hd]
    exact add_sub_cancel_left _ _
  rw [e]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesDivision₂
