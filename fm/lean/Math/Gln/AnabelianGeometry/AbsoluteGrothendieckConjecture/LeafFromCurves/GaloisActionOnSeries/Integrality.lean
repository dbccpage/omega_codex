import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.GaloisActionOnSeries.CoordinateIdentities
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} (D : FormalLogarithmData S)

theorem at_act_lat (σ : G) (a : padicRationalSpace p S.h) (ha : a ∈ S.lat 0) : S.act σ a ∈ S.lat 0 := by
  intro j
  have := S.act_lat σ a (fun i => by simpa using ha i) j
  simpa using this

theorem powerSeriesCoeffAction_inv_apply (σ : G) (f : S.PS) : powerSeriesCoeffAction S σ⁻¹ (powerSeriesCoeffAction S σ f) = f := by
  rw [← powerSeriesCoeffAction_mul, inv_mul_cancel, powerSeriesCoeffAction_one]

theorem powerSeriesCoeffAction_apply_inv (σ : G) (f : S.PS) : powerSeriesCoeffAction S σ (powerSeriesCoeffAction S σ⁻¹ f) = f := by
  rw [← powerSeriesCoeffAction_mul, mul_inv_cancel, powerSeriesCoeffAction_one]

theorem at_z_const (σ : G) (i : Fin S.g) :
    constantCoeff (powerSeriesCoeffAction S σ⁻¹ (galoisImageCoordinate D σ i)) = 0 := by
  rw [powerSeriesCoeffAction, constantCoeff_map, constantCoeff_galoisImageCoordinate, map_zero]

theorem at_hasSubst_z (σ : G) : HasSubst (fun i => powerSeriesCoeffAction S σ⁻¹ (galoisImageCoordinate D σ i)) :=
  hasSubst_of_constantCoeff_zero (at_z_const D σ)

theorem at_subst_z (σ : G) (g : S.PS) :
    subst (fun i => powerSeriesCoeffAction S σ⁻¹ (galoisImageCoordinate D σ i)) g = powerSeriesCoeffAction S σ⁻¹ (D.act σ g) := by
  rw [at_act_subst]
  conv_rhs => rw [powerSeriesCoeffAction, map_subst (hasSubst_galoisImageCoordinate D σ)]
  change _ = subst (fun i => powerSeriesCoeffAction S σ⁻¹ (galoisImageCoordinate D σ i)) (powerSeriesCoeffAction S σ⁻¹ (powerSeriesCoeffAction S σ g))
  rw [powerSeriesCoeffAction_inv_apply]

theorem galoisImageCoordinate_mem_integralPowerSeries (hua : D.Pua) (σ : G) (i : Fin S.g) : galoisImageCoordinate D σ i ∈ S.integralPowerSeries := by
  have hcl := D.cl (Fin S.g) (fun i => powerSeriesCoeffAction S σ⁻¹ (galoisImageCoordinate D σ i)) (at_z_const D σ)
    (fun a ha => by
      have e : subst (fun j : Fin S.g => subst (fun i => powerSeriesCoeffAction S σ⁻¹ (galoisImageCoordinate D σ i)) (D.l j))
          (S.expLin (S.lin a)) = powerSeriesCoeffAction S σ⁻¹ (D.ua (S.act σ a)) := by
        rw [← subst_comp_subst_apply (hasSubst_curveLog D) (at_hasSubst_z D σ), at_subst_z]
        show powerSeriesCoeffAction S σ⁻¹ (D.act σ (D.ua a)) = _
        rw [formalLogarithm_act_ua]
      rw [e]
      exact fun I => powerSeriesCoeffAction_int S σ⁻¹ _ (hua.2.2.2.2.1 _ (at_act_lat σ a ha)) I) i
  have := powerSeriesCoeffAction_int S σ _ (fun I => hcl I)
  rwa [powerSeriesCoeffAction_apply_inv] at this

theorem at_act_int (hua : D.Pua) (σ : G) (f : S.PS) (hf : f ∈ S.integralPowerSeries) :
    D.act σ f ∈ S.integralPowerSeries := by
  intro I
  rw [at_act_subst]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.coeff_subst_le S (galoisImageCoordinate_mem_integralPowerSeries D hua σ) (constantCoeff_galoisImageCoordinate D σ) _ 1
    (powerSeriesCoeffAction_int S σ f hf) I

def integralSeriesActRingHom (hua : D.Pua) (σ : G) : S.integralPowerSeries →+* S.integralPowerSeries :=
  ((at_actHom D σ).comp S.integralPowerSeries.subtype).codRestrict S.integralPowerSeries fun f => by
    simp only [RingHom.comp_apply, Subring.coe_subtype]
    rw [at_actHom_apply]
    exact at_act_int D hua σ f f.2

theorem coe_integralSeriesActRingHom (hua : D.Pua) (σ : G) (f : S.integralPowerSeries) :
    ((integralSeriesActRingHom D hua σ f : S.integralPowerSeries) : S.PS) = D.act σ f := by
  simp [integralSeriesActRingHom, at_actHom_apply]

def integralSeriesAction (hua : D.Pua) : G →* (S.integralPowerSeries ≃+* S.integralPowerSeries) where
  toFun σ := RingEquiv.ofRingHom (integralSeriesActRingHom D hua σ) (integralSeriesActRingHom D hua σ⁻¹)
    (by
      ext f : 1
      apply Subtype.ext
      simp only [RingHom.comp_apply, coe_integralSeriesActRingHom, RingHom.id_apply]
      rw [at_act_mul, mul_inv_cancel, at_act_one])
    (by
      ext f : 1
      apply Subtype.ext
      simp only [RingHom.comp_apply, coe_integralSeriesActRingHom, RingHom.id_apply]
      rw [at_act_mul, inv_mul_cancel, at_act_one])
  map_one' := by
    ext f : 1
    apply Subtype.ext
    show ((integralSeriesActRingHom D hua 1 f : S.integralPowerSeries) : S.PS) = (f : S.PS)
    rw [coe_integralSeriesActRingHom, at_act_one]
  map_mul' := by
    intro σ τ
    ext f : 1
    apply Subtype.ext
    show ((integralSeriesActRingHom D hua (σ * τ) f : S.integralPowerSeries) : S.PS) =
      ((integralSeriesActRingHom D hua σ (integralSeriesActRingHom D hua τ f) : S.integralPowerSeries) : S.PS)
    rw [coe_integralSeriesActRingHom, coe_integralSeriesActRingHom, coe_integralSeriesActRingHom, at_act_mul]

theorem coe_integralSeriesAction (hua : D.Pua) (σ : G) (f : S.integralPowerSeries) :
    ((integralSeriesAction D hua σ f : S.integralPowerSeries) : S.PS) = D.act σ f :=
  coe_integralSeriesActRingHom D hua σ f

theorem at_actLaws (hua : D.Pua) : semilinearActionLaws S (integralSeriesAction D hua) where
  hsemi σ c f g _ hg := by
    rw [coe_integralSeriesAction, coe_integralSeriesAction, hg, ← at_actHom_apply, map_mul, at_actHom_apply, at_act_C,
      at_actHom_apply]
  hX σ f hf := by
    rw [coe_integralSeriesAction, at_cc_act, hf, smul_zero]
  hka σ κ f g _ hf := by
    by_cases hκ : κ = 0
    · refine ⟨0, ?_⟩
      rw [coe_integralSeriesAction, hf, hκ, map_zero, zero_mul, ← at_actHom_apply, map_zero]
      simp
    · refine ⟨⟨C ((σ • κ) * κ⁻¹) * D.act σ g, ?_⟩, ?_⟩
      · intro I
        rw [coeff_C_mul, norm_mul, norm_mul, norm_inv, S.isom,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hκ), one_mul]
        exact at_act_int D hua σ g g.2 I
      · rw [coe_integralSeriesAction, hf, ← at_actHom_apply, map_mul, at_actHom_apply, at_act_C,
          at_actHom_apply]
        simp only
        rw [← mul_assoc, ← map_mul]
        congr 2
        field_simp

end

end AbsoluteGrothendieck.TiltCurvesLeaf
