import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.CayleyHamilton

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)]

def gaussFieldAut (τ : polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g ρ) : tateGaussField C' g ρ ≃+* tateGaussField C' g ρ :=
  IsFractionRing.ringEquivOfRingEquiv τ

theorem gaussFieldAut_alg (τ : polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g ρ) (f : polyradiusTateAlgebra C' g ρ) :
    gaussFieldAut τ (algebraMap _ (tateGaussField C' g ρ) f) = algebraMap _ _ (τ f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap τ f

def coordinatewiseRingEquivMap {R : Type*} [Ring R] {n : ℕ} (φ : R ≃+* R) : (Fin n → R) →+ (Fin n → R) :=
  AddMonoidHom.mk' (fun w i => φ (w i)) (fun v w => by funext i; simp)

theorem coordinatewiseRingEquivMap_apply {R : Type*} [Ring R] {n : ℕ} (φ : R ≃+* R) (w : Fin n → R) (i : Fin n) :
    coordinatewiseRingEquivMap φ w i = φ (w i) := rfl

theorem map_ringEquiv_mulVec_apply {R : Type*} [CommRing R] {n : ℕ} (φ : R ≃+* R) (M : Matrix (Fin n) (Fin n) R)
    (v : Fin n → R) : (M.map φ).mulVec (fun i => φ (v i)) = fun i => φ ((M.mulVec v) i) := by
  funext i
  exact (RingHom.map_mulVec (φ : R →+* R) M v i).symm

section iso

variable (τ : polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g ρ)
  (hτ : ∀ f, polyradiusGaussNorm ρ (τ f : MvPowerSeries (Fin g) C') = polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C'))
include hτ

theorem τsymm_gauss (f : polyradiusTateAlgebra C' g ρ) :
    polyradiusGaussNorm ρ (τ.symm f : MvPowerSeries (Fin g) C') = polyradiusGaussNorm ρ (f : MvPowerSeries (Fin g) C') := by
  have := hτ (τ.symm f)
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

theorem gaussFieldAut_norm (x : tateGaussField C' g ρ) : ‖gaussFieldAut τ x‖ = ‖x‖ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g ρ) x
  rw [map_div₀, gaussFieldAut_alg, gaussFieldAut_alg, norm_div, norm_div, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm,
    norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm, hτ, hτ]

variable {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)

def transportOperatorData : gaussPointOperatorData (C' := C') ρ n m where
  e := X.e.map τ
  e_idem := by
    have := congrArg (fun M => M.map (τ : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra C' g ρ)) X.e_idem
    simp only [Matrix.map_mul] at this
    exact this
  e_tr := by
    have := AddMonoidHom.map_trace (τ : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra C' g ρ).toAddMonoidHom X.e
    rw [X.e_tr] at this
    simpa using this.symm
  D := (τ : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra C' g ρ).toAddMonoidHom.comp
    (X.D.comp (τ.symm : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra C' g ρ).toAddMonoidHom)
  D_leib a b := by
    show τ (X.D (τ.symm (a * b))) = τ (X.D (τ.symm a)) * b + a * τ (X.D (τ.symm b))
    rw [map_mul, X.D_leib, map_add, map_mul, map_mul, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply]
  ε0 := X.ε0
  ε0_nn := X.ε0_nn
  ε0_le := X.ε0_le
  D_le a := by
    show polyradiusGaussNorm ρ (τ (X.D (τ.symm a)) : MvPowerSeries (Fin g) C') ≤ _
    rw [hτ, ← τsymm_gauss τ hτ a]
    exact X.D_le _
  U := (coordinatewiseRingEquivMap τ).comp (X.U.comp (coordinatewiseRingEquivMap τ.symm))
  U_mem w hw := by
    have hv : X.e.mulVec (coordinatewiseRingEquivMap τ.symm w) = coordinatewiseRingEquivMap τ.symm w := by
      have h1 := map_ringEquiv_mulVec_apply τ.symm (X.e.map τ) w
      have h2 : (X.e.map τ).map τ.symm = X.e := by ext i j; simp
      rw [h2] at h1
      change X.e.mulVec (fun i => τ.symm (w i)) = fun i => τ.symm (w i)
      rw [h1, hw]
    have h3 := X.U_mem _ hv
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    have := map_ringEquiv_mulVec_apply τ X.e (X.U (coordinatewiseRingEquivMap τ.symm w))
    change (X.e.map τ).mulVec (fun i => τ (X.U (coordinatewiseRingEquivMap τ.symm w) i)) = fun i => τ (X.U (coordinatewiseRingEquivMap τ.symm w) i)
    rw [this, h3]
  U_leib f w hw := by
    have hv : X.e.mulVec (coordinatewiseRingEquivMap τ.symm w) = coordinatewiseRingEquivMap τ.symm w := by
      have h1 := map_ringEquiv_mulVec_apply τ.symm (X.e.map τ) w
      have h2 : (X.e.map τ).map τ.symm = X.e := by ext i j; simp
      rw [h2] at h1
      change X.e.mulVec (fun i => τ.symm (w i)) = fun i => τ.symm (w i)
      rw [h1, hw]
    have hsm : coordinatewiseRingEquivMap τ.symm (f • w) = τ.symm f • coordinatewiseRingEquivMap τ.symm w := by
      funext i; simp [coordinatewiseRingEquivMap_apply]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [hsm, X.U_leib _ _ hv]
    funext i
    simp [coordinatewiseRingEquivMap_apply, RingHom.toAddMonoidHom_eq_coe]
  n0 := X.n0
  decay j i := by
    have hit : ∀ k, ((coordinatewiseRingEquivMap τ).comp (X.U.comp (coordinatewiseRingEquivMap τ.symm)))^[k] (fun l => X.e.map τ l j) =
        coordinatewiseRingEquivMap τ (X.U^[k] (fun l => X.e l j)) := by
      intro k
      induction k with
      | zero => funext l; simp [coordinatewiseRingEquivMap_apply]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        simp only [AddMonoidHom.coe_comp, Function.comp_apply]
        congr 2
        funext l; simp [coordinatewiseRingEquivMap_apply]
    rw [hit, coordinatewiseRingEquivMap_apply, hτ]
    exact X.decay j i

end iso

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
