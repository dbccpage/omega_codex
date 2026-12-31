import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.SeveralVariables.OneVariableStatement

namespace AbsoluteGrothendieck.LeafBundles.RadiusChange

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem coeff_equivMapDomain_renameEquiv (σ : Fin g ≃ Fin g) (p : MvPowerSeries (Fin g) C') (x : Fin g →₀ ℕ) :
    coeff (Finsupp.equivMapDomain σ x) (renameEquiv C' σ p) = coeff x p := by
  have := coeff_embDomain_rename (R := C') σ.toEmbedding p x
  rw [Finsupp.embDomain_eq_mapDomain] at this
  simp only [Equiv.coe_toEmbedding] at this
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  exact this

theorem prod_pow_equivMapDomain (σ : Fin g ≃ Fin g) {ρ τ : Fin g → ℝ} (h : ∀ i, τ (σ i) = ρ i) (x : Fin g →₀ ℕ) :
    (Finsupp.equivMapDomain σ x).prod (τ · ^ ·) = x.prod (ρ · ^ ·) := by
  rw [Finsupp.prod_equivMapDomain]
  simp only [h]

theorem norm_coeff_renameEquiv_mul_prod_eq_comp (σ : Fin g ≃ Fin g) {ρ τ : Fin g → ℝ} (h : ∀ i, τ (σ i) = ρ i)
    (p : MvPowerSeries (Fin g) C') :
    (fun t : Fin g →₀ ℕ => ‖coeff t (renameEquiv C' σ p)‖ * t.prod (τ · ^ ·)) =
      (fun t : Fin g →₀ ℕ => ‖coeff t p‖ * t.prod (ρ · ^ ·)) ∘ (Finsupp.domCongr σ).symm := by
  funext y
  have hy : y = Finsupp.equivMapDomain σ ((Finsupp.domCongr σ).symm y) :=
    ((Finsupp.domCongr σ).apply_symm_apply y).symm
  simp only [Function.comp_apply]
  conv_lhs => rw [hy]
  rw [coeff_equivMapDomain_renameEquiv, prod_pow_equivMapDomain σ h]

theorem renameEquiv_mem_tateAlgebra (σ : Fin g ≃ Fin g) {ρ τ : Fin g → ℝ} (h : ∀ i, τ (σ i) = ρ i)
    {p : MvPowerSeries (Fin g) C'} (hp : p ∈ polyradiusTateAlgebra C' g ρ) : renameEquiv C' σ p ∈ polyradiusTateAlgebra C' g τ := by
  change MvPowerSeries.IsRestricted τ (renameEquiv C' σ p)
  have hp' : MvPowerSeries.IsRestricted ρ p := hp
  unfold MvPowerSeries.IsRestricted at hp' ⊢
  rw [norm_coeff_renameEquiv_mul_prod_eq_comp σ h]
  exact hp'.comp (Finsupp.domCongr σ).symm.injective.tendsto_cofinite

theorem polyradiusGaussNorm_renameEquiv (σ : Fin g ≃ Fin g) {ρ τ : Fin g → ℝ} (h : ∀ i, τ (σ i) = ρ i)
    (p : MvPowerSeries (Fin g) C') : polyradiusGaussNorm τ (renameEquiv C' σ p) = polyradiusGaussNorm ρ p := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  have := norm_coeff_renameEquiv_mul_prod_eq_comp σ h p
  rw [funext_iff] at this
  simp only [this, Function.comp_apply]
  exact (Finsupp.domCongr σ).symm.toEquiv.iSup_comp (g := fun t => ‖coeff t p‖ * t.prod (ρ · ^ ·))

theorem inv_rad (σ : Fin g ≃ Fin g) {ρ τ : Fin g → ℝ} (h : ∀ i, τ (σ i) = ρ i) :
    ∀ j, ρ (σ.symm j) = τ j := fun j => by rw [← h, Equiv.apply_symm_apply]

def tateRenameEquiv (σ : Fin g ≃ Fin g) (ρ τ : Fin g → ℝ) (h : ∀ i, τ (σ i) = ρ i) :
    polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g τ where
  toFun a := ⟨renameEquiv C' σ a, renameEquiv_mem_tateAlgebra σ h a.2⟩
  invFun b := ⟨renameEquiv C' σ.symm b, renameEquiv_mem_tateAlgebra σ.symm (inv_rad σ h) b.2⟩
  left_inv a := Subtype.ext ((renameEquiv C' σ).symm_apply_apply (a : MvPowerSeries (Fin g) C'))
  right_inv b := Subtype.ext ((renameEquiv C' σ).apply_symm_apply (b : MvPowerSeries (Fin g) C'))
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem tateRenameEquiv_val (σ : Fin g ≃ Fin g) (ρ τ : Fin g → ℝ) (h : ∀ i, τ (σ i) = ρ i)
    (a : polyradiusTateAlgebra C' g ρ) : (tateRenameEquiv σ ρ τ h a : MvPowerSeries (Fin g) C') = renameEquiv C' σ a := rfl

theorem tateRenameEquiv_gauss (σ : Fin g ≃ Fin g) (ρ τ : Fin g → ℝ) (h : ∀ i, τ (σ i) = ρ i)
    (a : polyradiusTateAlgebra C' g ρ) :
    polyradiusGaussNorm τ (tateRenameEquiv σ ρ τ h a : MvPowerSeries (Fin g) C') = polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C') :=
  polyradiusGaussNorm_renameEquiv σ h _

variable (σ : Fin g ≃ Fin g) (ρ τ : Fin g → ℝ) (h : ∀ i, τ (σ i) = ρ i) [Fact (∀ i, 0 < ρ i)]
  [Fact (∀ i, 0 < τ i)]

def gaussFieldRenameEquiv : tateGaussField C' g ρ ≃+* tateGaussField C' g τ :=
  IsFractionRing.ringEquivOfRingEquiv (tateRenameEquiv (C' := C') σ ρ τ h)

theorem gaussFieldRenameEquiv_alg (a : polyradiusTateAlgebra C' g ρ) :
    gaussFieldRenameEquiv (C' := C') σ ρ τ h (algebraMap _ _ a) = algebraMap _ _ (tateRenameEquiv σ ρ τ h a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a

theorem gaussFieldRenameEquiv_norm (x : tateGaussField C' g ρ) : ‖gaussFieldRenameEquiv (C' := C') σ ρ τ h x‖ = ‖x‖ := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g ρ) x
  rw [map_div₀, gaussFieldRenameEquiv_alg, gaussFieldRenameEquiv_alg, norm_div, norm_div, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm,
    norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm, tateRenameEquiv_gauss, tateRenameEquiv_gauss]

end

end AbsoluteGrothendieck.LeafBundles.RadiusChange
