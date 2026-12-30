import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Evaluation

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def powerSeriesCoeffAction (S : W4Base p Cp G) (σ : G) : MvPowerSeries (Fin S.g) Cp →+* MvPowerSeries (Fin S.g) Cp :=
  MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ)

theorem powerSeriesCoeffAction_coeff (S : W4Base p Cp G) (σ : G) (f : MvPowerSeries (Fin S.g) Cp)
    (I : Fin S.g →₀ ℕ) : coeff I (powerSeriesCoeffAction S σ f) = σ • coeff I f := by
  simp [powerSeriesCoeffAction, coeff_map]

theorem powerSeriesCoeffAction_int (S : W4Base p Cp G) (σ : G) (f : MvPowerSeries (Fin S.g) Cp)
    (hf : f ∈ S.integralPowerSeries) : powerSeriesCoeffAction S σ f ∈ S.integralPowerSeries := by
  intro I
  rw [powerSeriesCoeffAction_coeff, S.isom]
  exact hf I

theorem powerSeriesCoeffAction_mul (S : W4Base p Cp G) (σ τ : G) (f : MvPowerSeries (Fin S.g) Cp) :
    powerSeriesCoeffAction S (σ * τ) f = powerSeriesCoeffAction S σ (powerSeriesCoeffAction S τ f) := by
  ext I
  simp [powerSeriesCoeffAction_coeff, mul_smul]

theorem powerSeriesCoeffAction_one (S : W4Base p Cp G) (f : MvPowerSeries (Fin S.g) Cp) :
    powerSeriesCoeffAction S 1 f = f := by
  ext I
  simp [powerSeriesCoeffAction_coeff]

def intPowerSeriesActionHom (S : W4Base p Cp G) (σ : G) : S.integralPowerSeries →+* S.integralPowerSeries :=
  ((powerSeriesCoeffAction S σ).comp S.integralPowerSeries.subtype).codRestrict S.integralPowerSeries
    fun f => powerSeriesCoeffAction_int S σ f f.2

theorem intPowerSeriesActionHom_coe (S : W4Base p Cp G) (σ : G) (f : S.integralPowerSeries) :
    ((intPowerSeriesActionHom S σ f : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) = powerSeriesCoeffAction S σ f := rfl

def intPowerSeriesAction (S : W4Base p Cp G) : G →* (S.integralPowerSeries ≃+* S.integralPowerSeries) where
  toFun σ := RingEquiv.ofRingHom (intPowerSeriesActionHom S σ) (intPowerSeriesActionHom S σ⁻¹)
    (by
      ext f : 1
      apply Subtype.ext
      simp only [RingHom.comp_apply, intPowerSeriesActionHom_coe, RingHom.id_apply]
      rw [← powerSeriesCoeffAction_mul, mul_inv_cancel, powerSeriesCoeffAction_one])
    (by
      ext f : 1
      apply Subtype.ext
      simp only [RingHom.comp_apply, intPowerSeriesActionHom_coe, RingHom.id_apply]
      rw [← powerSeriesCoeffAction_mul, inv_mul_cancel, powerSeriesCoeffAction_one])
  map_one' := by
    ext f : 1
    apply Subtype.ext
    exact powerSeriesCoeffAction_one S f
  map_mul' := by
    intro σ τ
    ext f : 1
    apply Subtype.ext
    exact powerSeriesCoeffAction_mul S σ τ f

theorem intPowerSeriesAction_coe (S : W4Base p Cp G) (σ : G) (f : S.integralPowerSeries) :
    ((intPowerSeriesAction S σ f : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) = powerSeriesCoeffAction S σ f := rfl

theorem intPowerSeriesAction_semi (S : W4Base p Cp G) (σ : G) (c : Cp) (f g : S.integralPowerSeries) (_ : ‖c‖ ≤ 1)
    (hg : (g : MvPowerSeries (Fin S.g) Cp) = C c * (f : MvPowerSeries (Fin S.g) Cp)) :
    (intPowerSeriesAction S σ g : MvPowerSeries (Fin S.g) Cp) =
      C (σ • c) * (intPowerSeriesAction S σ f : MvPowerSeries (Fin S.g) Cp) := by
  rw [intPowerSeriesAction_coe, intPowerSeriesAction_coe, hg, map_mul]
  simp [powerSeriesCoeffAction, map_C]

theorem intPowerSeriesAction_X (S : W4Base p Cp G) (σ : G) (f : S.integralPowerSeries)
    (hf : constantCoeff (f : MvPowerSeries (Fin S.g) Cp) = 0) :
    constantCoeff (intPowerSeriesAction S σ f : MvPowerSeries (Fin S.g) Cp) = 0 := by
  rw [intPowerSeriesAction_coe, powerSeriesCoeffAction, constantCoeff_map, hf]
  simp

theorem exists_intPowerSeriesAction_eq_C_mul (S : W4Base p Cp G) (σ : G) (κ : Cp) (f g : S.integralPowerSeries) (_ : ‖κ‖ ≤ 1)
    (hf : (f : MvPowerSeries (Fin S.g) Cp) = C κ * (g : MvPowerSeries (Fin S.g) Cp)) :
    ∃ g' : S.integralPowerSeries, (intPowerSeriesAction S σ f : MvPowerSeries (Fin S.g) Cp) =
      C κ * (g' : MvPowerSeries (Fin S.g) Cp) := by
  by_cases hκ : κ = 0
  · refine ⟨0, ?_⟩
    rw [intPowerSeriesAction_coe, hf, hκ]
    simp
  · refine ⟨⟨C ((σ • κ) * κ⁻¹) * powerSeriesCoeffAction S σ g, ?_⟩, ?_⟩
    · intro I
      rw [coeff_C_mul, norm_mul, norm_mul, norm_inv, S.isom, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hκ),
        one_mul, powerSeriesCoeffAction_coeff, S.isom]
      exact g.2 I
    · rw [intPowerSeriesAction_coe, hf, map_mul]
      simp only [powerSeriesCoeffAction, map_C, MulSemiringAction.toRingHom_apply]
      rw [← mul_assoc, ← map_mul]
      congr 2
      field_simp

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
