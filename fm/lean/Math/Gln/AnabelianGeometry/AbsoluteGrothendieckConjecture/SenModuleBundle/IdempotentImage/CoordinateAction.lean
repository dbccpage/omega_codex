import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.ConnectionSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction

namespace AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem mono_mul_mono₂ (S : W4Base p Cp G) (a b : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a f * S.mono b g = S.mono (a + b) (f * g) := by
  simp only [W4Base.mono, ← map_mul, AddMonoidAlgebra.single_mul_single]

theorem semilinearActPowerSeries_C_mul_X (S : W4Base p Cp G) (σ : G) (c : Cp) (hc : σ • c = c) :
    S.semilinearActPowerSeries σ (C c * X 0) = C (S.ι (S.chi σ : ℤ_[p])) * (C c * X 0) := by
  ext I
  change S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I (C c * X 0) =
    coeff I (C (S.ι (S.chi σ : ℤ_[p])) * (C c * X 0))
  simp only [coeff_C_mul, coeff_X]
  by_cases hI : I = Finsupp.single 0 1
  · subst hI
    simp [hc]
  · simp [hI]

theorem actionScalesByCharacter_holds {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : actionScalesByCharacter Y := by
  intro σ
  set n := L.n0
  have hn : L.n0 ≤ n := le_rfl
  have hr := Y.rho_mem n
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
  have hs := Y.leafCoord_mem _ hr
  have hact := (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.act_tate_le Y σ hr0 hr1 hs).1
  have hCs : C (S.ι (S.chi σ : ℤ_[p])) * Y.sF ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
    (tateAlgebraEqualRadius Cp S.g (Y.rho n)).mul_mem (MvPowerSeries.isRestricted_C _ _) hs
  have hfix : σ • ((p : Cp) ^ n)⁻¹ = ((p : Cp) ^ n)⁻¹ := by
    have h := map_inv₀ (MulSemiringAction.toRingHom G Cp σ) ((p : Cp) ^ n)
    rw [map_pow, map_natCast] at h
    exact h
  have hj : Y.jt n (Y.act σ Y.sF) = Y.jt n (C (S.ι (S.chi σ : ℤ_[p])) * Y.sF) := by
    rw [← Y.jt_act n hn σ _ hs, Y.levelRestriction_leafCoord n hn, L.actA_mono, map_zero, semilinearActPowerSeries_C_mul_X S σ _ hfix,
      Y.jt_mul n hn _ (MvPowerSeries.isRestricted_C _ _) _ hs, Y.jt_C n hn, Y.levelRestriction_leafCoord n hn,
      mono_mul_mono₂, zero_add]
  have h1 := Y.k_levelRestriction n hn _ hact
  have h2 := Y.k_levelRestriction n hn _ hCs
  rw [← h1, hj, h2]

end

end AbsoluteGrothendieck.SenModuleBundle.IdempotentImage
