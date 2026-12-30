import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnSeries.PowerSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.Substitution

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries Filter Topology Finsupp

noncomputable section

section General

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

theorem hasGaussNorm_of_mem_tateAlgebraEqualRadius (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    HasGaussNorm (fun a : Cp => ‖a‖) (fun _ : Fin 1 => r) f :=
  (show IsRestricted (fun _ : Fin 1 => r) f from hf).bddAbove_range_of_cofinite

theorem discGaussNorm_mul_le (r : ℝ) (hr0 : 0 ≤ r) (f g : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) (hg : g ∈ tateAlgebraEqualRadius Cp 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (f * g) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) f * polyradiusGaussNorm (fun _ : Fin 1 => r) g :=
  gaussNorm_mul_le _ _ f g (fun _ => hr0) (fun a => norm_nonneg a) (fun a b => norm_mul_le a b)
    IsUltrametricDist.isNonarchimedean_norm norm_zero (hasGaussNorm_of_mem_tateAlgebraEqualRadius r f hf)
    (hasGaussNorm_of_mem_tateAlgebraEqualRadius r g hg)

theorem map_isom (φ : Cp →+* Cp) (hφ : ∀ a, ‖φ a‖ = ‖a‖) (r : ℝ)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    map φ f ∈ tateAlgebraEqualRadius Cp 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (map φ f) = polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  have hc : ∀ n, ‖oneVarMvSeriesCoeff (map φ f) n‖ = ‖oneVarMvSeriesCoeff f n‖ := fun n => by
    rw [oneVarMvSeriesCoeff, coeff_map, hφ]
  refine ⟨?_, ?_⟩
  · rw [mem_tateAlgebraEqualRadius_iff_tendsto]
    simpa only [hc] using (mem_tateAlgebraEqualRadius_iff_tendsto r f).1 hf
  · rw [discGaussNorm_eq_iSup, discGaussNorm_eq_iSup]
    simp only [hc]

end General

section Action

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem constantCoeff_binomialSeries_sub_one (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) :
    constantCoeff (padicBinomialSeries₂ (rankOneBase P).ι c - 1) = 0 := by
  rw [map_sub, map_one, constantCoeff_padicBinomialSeries, sub_self]

theorem norm_coeff_binomialSeries_sub_one_le (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) (n : ℕ) :
    ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ (rankOneBase P).ι c - 1) n‖ ≤ 1 := by
  rw [bin_sub_c]
  split_ifs
  · simp
  · exact bin_c_le _ (rankOneBase_norm_iota_le_one P) c n

theorem gaussNorm_formalActionOnSeries_le (P : discreteValuedGaloisData p Cp G) (σ : G) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    formalActionOnSeries P σ f ∈ tateAlgebraEqualRadius Cp 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (formalActionOnSeries P σ f) ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  obtain ⟨hm1, hm2⟩ := map_isom (MulSemiringAction.toRingHom G Cp σ)
    (fun a => P.isom σ a) r f hf
  obtain ⟨hs1, hs2⟩ := subst_integral_mem_tateAlgebra_and_gaussNorm_le r hr0 hr1 _ (constantCoeff_binomialSeries_sub_one P (P.chi σ : ℤ_[p]))
    (norm_coeff_binomialSeries_sub_one_le P _) _ hm1
  rw [formalActionOnSeries_apply]
  exact ⟨hs1, hs2.trans hm2.le⟩

theorem formalActionOnSeries_inv_apply (P : discreteValuedGaloisData p Cp G) (σ : G) (f : MvPowerSeries (Fin 1) Cp) :
    formalActionOnSeries P σ⁻¹ (formalActionOnSeries P σ f) = f := by
  rw [← RingHom.comp_apply, ← formalActionOnSeries_mul, inv_mul_cancel, formalActionOnSeries_one,
    RingHom.id_apply]

theorem act_isom (P : discreteValuedGaloisData p Cp G) (σ : G) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    formalActionOnSeries P σ f ∈ tateAlgebraEqualRadius Cp 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (formalActionOnSeries P σ f) = polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  obtain ⟨h1, h2⟩ := gaussNorm_formalActionOnSeries_le P σ r hr0 hr1 f hf
  refine ⟨h1, le_antisymm h2 ?_⟩
  have h3 := (gaussNorm_formalActionOnSeries_le P σ⁻¹ r hr0 hr1 _ h1).2
  rwa [formalActionOnSeries_inv_apply] at h3

theorem tate_binomial_mul_formalAction_mem_and_gaussNorm_le (P : discreteValuedGaloisData p Cp G) (σ : G) (c : ℤ_[p]) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    padicBinomialSeries₂ (rankOneBase P).ι c * formalActionOnSeries P σ f ∈ tateAlgebraEqualRadius Cp 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ (rankOneBase P).ι c * formalActionOnSeries P σ f) ≤
        polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  obtain ⟨h1, h2⟩ := act_isom P σ r hr0 hr1 f hf
  have hb := binomialSeries_mem_tateAlgebra _ (rankOneBase_norm_iota_le_one P) c r hr0 hr1
  refine ⟨Subring.mul_mem _ hb h1, ?_⟩
  refine (discGaussNorm_mul_le r hr0 _ _ hb h1).trans ?_
  rw [gauss_bin _ (rankOneBase_norm_iota_le_one P) c r hr0 hr1, one_mul, h2]

end Action

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
