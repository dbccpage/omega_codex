import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateChange.OneVariableSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.CyclotomicCharacter

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter Topology
noncomputable section

section Twist
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem twist_symm_twist (γ : CC ≃+* CC) (c : Fin (m + 1) → CC) (hc : ∀ i, c i ≠ 0) (f : PS m CC) :
    tw (γ.symm : CC →+* CC) (fun i => γ.symm (c i)⁻¹) (tw (γ : CC →+* CC) c f) = f := by
  ext I
  simp only [coeff_seriesTwist, RingHom.coe_coe, map_mul, map_prod, map_pow, RingEquiv.symm_apply_apply]
  rw [← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [← mul_pow, ← map_mul, inv_mul_cancel₀ (hc i), map_one, one_pow]

def twistRingEquiv (γ : CC ≃+* CC) (c : Fin (m + 1) → CC) (hc : ∀ i, c i ≠ 0) : PS m CC ≃+* PS m CC where
  toFun := tw (γ : CC →+* CC) c
  invFun := tw (γ.symm : CC →+* CC) fun i => γ.symm (c i)⁻¹
  left_inv := twist_symm_twist γ c hc
  right_inv f := by
    have h := twist_symm_twist γ.symm (fun i => γ.symm (c i)⁻¹) (fun i => by simpa using hc i) f
    simpa using h
  map_mul' := seriesTwist_mul _ _
  map_add' := seriesTwist_add _ _

def fractionFieldAut (Φ : PS m CC ≃+* PS m CC) : LeafSeriesFractionField m CC ≃+* LeafSeriesFractionField m CC := IsFractionRing.ringEquivOfRingEquiv Φ

theorem fractionFieldAut_ik (Φ : PS m CC ≃+* PS m CC) (f : PS m CC) : fractionFieldAut Φ (ik f) = ik (Φ f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f

theorem fractionFieldAut_symm_ik (Φ : PS m CC ≃+* PS m CC) (f : PS m CC) : (fractionFieldAut Φ).symm (ik (Φ f)) = ik f := by
  rw [← fractionFieldAut_ik, RingEquiv.symm_apply_apply]

theorem smul_eq_ik_C_mul (c : CC) (x : LeafSeriesFractionField m CC) : c • x = ik (C c) * x := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply CC (PS m CC) (LeafSeriesFractionField m CC)]
  rfl

def eulerDerivationNewCoords (Φ : PS m CC ≃+* PS m CC) (hC : ∀ c, Φ (C c) = C c) (w : Fin (m + 1) → ℤ) :
    Derivation CC (LeafSeriesFractionField m CC) (LeafSeriesFractionField m CC) :=
  Derivation.mk'
    { toFun := fun x => fractionFieldAut Φ ((sK m CC)⁻¹ * EulerDerivationFractionField w ((fractionFieldAut Φ).symm x))
      map_add' := fun x y => by rw [map_add, fractionEuler_add, mul_add, map_add]
      map_smul' := fun c x => by
        have e : (fractionFieldAut Φ).symm (ik (C c)) = ik (C c) := by
          conv_lhs => rw [← hC]
          exact fractionFieldAut_symm_ik Φ _
        rw [RingHom.id_apply, smul_eq_ik_C_mul, smul_eq_ik_C_mul, map_mul (fractionFieldAut Φ).symm, e, fractionEuler_C_mul, mul_left_comm, map_mul, fractionFieldAut_ik, hC] }
    fun x y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, fractionEuler_mul, map_add, RingEquiv.apply_symm_apply,
        smul_eq_mul]
      ring

theorem eulerDerivationNewCoords_fractionFieldAut (Φ : PS m CC ≃+* PS m CC) (hC : ∀ c, Φ (C c) = C c) (w : Fin (m + 1) → ℤ) (x : LeafSeriesFractionField m CC) :
    eulerDerivationNewCoords Φ hC w (fractionFieldAut Φ x) = fractionFieldAut Φ ((sK m CC)⁻¹ * EulerDerivationFractionField w x) := by
  change fractionFieldAut Φ ((sK m CC)⁻¹ * EulerDerivationFractionField w ((fractionFieldAut Φ).symm (fractionFieldAut Φ x))) = _
  rw [RingEquiv.symm_apply_apply]
end Twist

variable {p : ℕ} [Fact p.Prime] {g : ℕ} {G : GaussField₂ p g} {H0 : Subgroup (padicInertiaSubgroup p)} (Y : Gal G H0)

theorem norm_ch_eq_one (σ : Y.Γ) (w : ℤ) : ‖Y.ch σ w‖ = 1 := by
  rw [Gal.ch, norm_zpow, G.io_norm, PuncturedLineInertia.HodgeTateDescent.padicComplex_norm_chi, one_zpow]

theorem ch_ne_zero₂ (σ : Y.Γ) (w : ℤ) : Y.ch σ w ≠ 0 := fun h => by
  have := norm_ch_eq_one Y σ w
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem ch_mul_left (σ τ : Y.Γ) (w : ℤ) : Y.ch (σ * τ) w = Y.ch σ w * Y.ch τ w := by
  simp only [Gal.ch, map_mul, Subgroup.coe_mul, PuncturedLineInertia.HodgeTateDescent.padicComplex_chi_mul, mul_zpow]

theorem ch_one_left (w : ℤ) : Y.ch 1 w = 1 := by
  simp only [Gal.ch, map_one, Subgroup.coe_one, PuncturedLineInertia.HodgeTateDescent.padicComplex_chi_one, one_zpow]

theorem ch_inv_left (σ : Y.Γ) (w : ℤ) : Y.ch σ⁻¹ w = (Y.ch σ w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ch_mul_left, inv_mul_cancel, ch_one_left])

theorem smul_ch_eq_ch (σ τ : Y.Γ) (w : ℤ) : τ • Y.ch σ w = Y.ch σ w := by
  have e : τ • G.io (chi p ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) = G.io (chi p ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) := by
    rw [Y.galoisEmbeddingEquivariant]
    congr 1
    exact padicAbsGalois_smul_algebraMap _ _
  change MulSemiringAction.toRingHom Y.Γ G.CC τ (_ ^ w) = _
  rw [map_zpow₀, MulSemiringAction.toRingHom_apply, e, Gal.ch]

theorem continuous_ch₂ (w : ℤ) : Continuous fun σ : Y.Γ => Y.ch σ w := by
  have h : Continuous fun σ : Y.Γ => G.io (chi p ((Y.res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) :=
    G.zp_cont.comp ((inertiaCyclotomicChar_cont (p := p)).comp Y.res_cont)
  refine h.zpow₀ w fun σ => Or.inl ?_
  simpa [Gal.ch] using ch_ne_zero₂ Y σ 1

theorem exists_open_subgroup_norm_ch_mul_smul_sub_le (w : ℤ) (x : G.CC) (η : ℝ) (hη : 0 < η) : ∃ U : Subgroup Y.Γ, IsOpen (U : Set Y.Γ) ∧
    ∀ σ ∈ U, ‖Y.ch σ w * σ • x - x‖ ≤ η := by
  have hmul : ∀ σ τ : Y.Γ, Y.ch (σ * τ) w * (σ * τ) • x - x =
      Y.ch σ w * σ • (Y.ch τ w * τ • x - x) + (Y.ch σ w * σ • x - x) := fun σ τ => by
    rw [ch_mul_left, mul_smul, smul_sub, smul_mul', smul_ch_eq_ch]
    ring
  let U : Subgroup Y.Γ :=
    { carrier := {σ | ‖Y.ch σ w * σ • x - x‖ < η}
      one_mem' := by simpa [ch_one_left] using hη
      mul_mem' := fun {σ τ} hσ hτ => by
        change ‖_‖ < η
        rw [hmul]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hσ)
        rw [norm_mul, norm_ch_eq_one, one_mul, Y.isom]
        exact hτ
      inv_mem' := fun {σ} hσ => by
        have h := hmul σ σ⁻¹
        rw [mul_inv_cancel, ch_one_left, one_smul, one_mul, sub_self, eq_comm, add_eq_zero_iff_eq_neg] at h
        have h2 := congrArg norm h
        rw [norm_mul, norm_ch_eq_one, one_mul, Y.isom, norm_neg] at h2
        change ‖_‖ < η
        rw [h2]
        exact hσ }
  refine ⟨U, ?_, fun σ hσ => le_of_lt hσ⟩
  exact isOpen_lt (((continuous_ch₂ Y w).mul (Y.orbit x)).sub continuous_const).norm continuous_const

def galoisOnConstants (σ : Y.Γ) : G.CC ≃+* G.CC := MulSemiringAction.toRingEquiv Y.Γ G.CC σ

def galoisOnSeries {m : ℕ} (w : Fin (m + 1) → ℤ) (σ : Y.Γ) : PS m G.CC ≃+* PS m G.CC :=
  twistRingEquiv (galoisOnConstants Y σ) (fun i => Y.ch σ (w i)) fun i => ch_ne_zero₂ Y σ (w i)

theorem galoisOnSeries_apply {m : ℕ} (w : Fin (m + 1) → ℤ) (σ : Y.Γ) (f : PS m G.CC) : galoisOnSeries Y w σ f = Y.act w σ f := rfl

theorem galois_act_inv_act {m : ℕ} (w : Fin (m + 1) → ℤ) (σ : Y.Γ) (f : PS m G.CC) : Y.act w σ⁻¹ (Y.act w σ f) = f := by
  have h := twist_symm_twist (galoisOnConstants Y σ) (fun i => Y.ch σ (w i)) (fun i => ch_ne_zero₂ Y σ (w i)) f
  have e : (fun i => (galoisOnConstants Y σ).symm (Y.ch σ (w i))⁻¹) = fun i => Y.ch σ⁻¹ (w i) := by
    funext i
    rw [← ch_inv_left]
    exact smul_ch_eq_ch Y σ⁻¹ σ⁻¹ (w i)
  rw [e] at h
  exact h

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateChange₂
