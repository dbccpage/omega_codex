import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.CocycleLemma

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h g : ℕ}

def renameVarsAlgHom (e : Fin h ≃ Fin g) : padicIntMvPowerSeries p h →ₐ[ℤ_[p]] padicIntMvPowerSeries p g := rename e

theorem renameVarsAlgHom_eq_subst (e : Fin h ≃ Fin g) (f : padicIntMvPowerSeries p h) :
    renameVarsAlgHom e f = subst (X ∘ e) f := rename_eq_subst _ _

theorem hasSubst_X_comp_equiv (e : Fin h ≃ Fin g) :
    HasSubst (X ∘ e : Fin h → padicIntMvPowerSeries p g) := HasSubst.X_comp _

def reindexedMatrixFun (e : Fin h ≃ Fin g) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) :
    padicInertiaSubgroup p → Matrix (Fin g) (Fin g) ℤ_[p] :=
  fun σ i j => a σ (e.symm i) (e.symm j)

theorem renameVarsAlgHom_padicBinomialPow (e : Fin h ≃ Fin g) (j : Fin h) (b : ℤ_[p]) :
    renameVarsAlgHom e (onePlusXPadicPow p j b) = onePlusXPadicPow p (e j) b := by
  rw [renameVarsAlgHom_eq_subst]
  unfold onePlusXPadicPow
  rw [subst_comp_subst_apply (hasSubst_one_of (by simp)) (hasSubst_X_comp_equiv e)]
  congr 1
  funext _
  rw [subst_X (hasSubst_X_comp_equiv e)]
  rfl

theorem renameVarsAlgHom_galoisSubstSeries (e : Fin h ≃ Fin g) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (σ : padicInertiaSubgroup p) (i : Fin h) :
    renameVarsAlgHom e (galoisSubstSeries p a σ i) = galoisSubstSeries p (reindexedMatrixFun e a) σ (e i) := by
  unfold galoisSubstSeries reindexedMatrixFun
  rw [map_sub, map_one, map_prod]
  simp only [renameVarsAlgHom_padicBinomialPow, Equiv.symm_apply_apply]
  congr 1
  exact Fintype.prod_equiv e _ _ (fun j => by simp)

theorem renameVarsAlgHom_sub (e : Fin h ≃ Fin g) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    renameVarsAlgHom e (galoisSubst p a σ f) = galoisSubst p (reindexedMatrixFun e a) σ (renameVarsAlgHom e f) := by
  unfold galoisSubst
  rw [renameVarsAlgHom_eq_subst, renameVarsAlgHom_eq_subst,
    subst_comp_subst_apply (galoisSubstSeries_hasSubst a σ) (hasSubst_X_comp_equiv e),
    subst_comp_subst_apply (hasSubst_X_comp_equiv e) (galoisSubstSeries_hasSubst _ σ)]
  congr 1
  funext i
  rw [← renameVarsAlgHom_eq_subst, renameVarsAlgHom_galoisSubstSeries, Function.comp_apply, subst_X (galoisSubstSeries_hasSubst _ σ)]

theorem reindexedMatrixFun_mul (e : Fin h ≃ Fin g) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    {σ τ : padicInertiaSubgroup p} (ha : a (σ * τ) = a τ * a σ) :
    reindexedMatrixFun e a (σ * τ) = reindexedMatrixFun e a τ * reindexedMatrixFun e a σ := by
  ext i j
  show a (σ * τ) (e.symm i) (e.symm j) = (reindexedMatrixFun e a τ * reindexedMatrixFun e a σ) i j
  rw [ha, Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ (fun k => rfl)).symm

theorem reindexedMatrixFun_one (e : Fin h ≃ Fin g) (i j : Fin g) :
    (1 : Matrix (Fin h) (Fin h) ℤ_[p]) (e.symm i) (e.symm j) = (1 : Matrix (Fin g) (Fin g) ℤ_[p]) i j := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (fun hh => hij (e.symm.injective hh))]

theorem renameVarsAlgHom_mem_maxIdeal_pow (e : Fin h ≃ Fin g) (k : ℕ) {f : padicIntMvPowerSeries p h} (hf : f ∈ padicSeriesMaximalIdeal p h ^ k) :
    renameVarsAlgHom e f ∈ padicSeriesMaximalIdeal p g ^ k := by
  have hle : Ideal.map (renameVarsAlgHom (p := p) e : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p g) (padicSeriesMaximalIdeal p h) ≤ padicSeriesMaximalIdeal p g := by
    unfold padicSeriesMaximalIdeal
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    rcases hq with rfl | ⟨i, rfl⟩
    · apply Ideal.subset_span
      left
      show renameVarsAlgHom e (C (p : ℤ_[p])) = C (p : ℤ_[p])
      exact rename_C _ _
    · apply Ideal.subset_span
      right
      exact ⟨e i, (rename_X _ _).symm⟩
  have h1 : (renameVarsAlgHom (p := p) e : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p g) f ∈
      Ideal.map (renameVarsAlgHom (p := p) e : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p g) (padicSeriesMaximalIdeal p h ^ k) :=
    Ideal.mem_map_of_mem _ hf
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono hle k h1

def renamedCocycle (e : Fin h ≃ Fin g) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) :
    padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g) :=
  fun σ => (U σ).map (renameVarsAlgHom e)

theorem renamedCocycle_mul (e : Fin h ≃ Fin g) {R : ℕ} (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) {σ τ : padicInertiaSubgroup p}
    (hU : U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ)) :
    renamedCocycle e U (σ * τ) = renamedCocycle e U σ * (renamedCocycle e U τ).map (galoisSubst p (reindexedMatrixFun e a) σ) := by
  unfold renamedCocycle
  rw [hU]
  ext i j : 2
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, renameVarsAlgHom_sub]

theorem renamedCocycle_cont (e : Fin h ≃ Fin g) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (H : Subgroup (padicInertiaSubgroup p))
    (hUC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k) :
    ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, renamedCocycle e U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p g)) i j ∈ padicSeriesMaximalIdeal p g ^ k := by
  intro k
  filter_upwards [hUC k] with σ hσ hH i j
  have := renameVarsAlgHom_mem_maxIdeal_pow e k (hσ hH i j)
  rw [map_sub] at this
  unfold renamedCocycle
  rw [Matrix.map_apply]
  convert this using 2
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]

theorem reindexedMatrixFun_cont (e : Fin h ≃ Fin g) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (H : Subgroup (padicInertiaSubgroup p))
    (haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j) :
    ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ reindexedMatrixFun e a σ i j - (1 : Matrix (Fin g) (Fin g) ℤ_[p]) i j := by
  intro k
  filter_upwards [haC k] with σ hσ hH i j
  have := hσ hH (e.symm i) (e.symm j)
  rwa [reindexedMatrixFun_one] at this

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
