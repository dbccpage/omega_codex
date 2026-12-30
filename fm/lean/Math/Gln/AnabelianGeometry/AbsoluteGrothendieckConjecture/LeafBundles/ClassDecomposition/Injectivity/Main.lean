import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.VanishingOnLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.RestrictionKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ExponentialIndependence.Main

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem TwoInj_thm (N : leafBundle S L Y) : fibreInjective N := by
  intro hW hD XX E mx hS _
  obtain ⟨n0, hn0⟩ := hW.T_sub
  refine ⟨max n0 L.n0, le_max_right _ _, fun n hn x hx y _ φ hφ hC h0 v hv hna hφv => ?_⟩
  have hnL : L.n0 ≤ n := le_trans (le_max_right _ _) hn
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun t ht =>
    S.lat_mono (le_trans (le_max_left _ _) hn) (hn0 ht)
  obtain ⟨ψ, hψφ, hψ⟩ := exists_pointCharacter₂ φ hφ hC h0 hT
  have hρ := Y.rho_mem n
  obtain ⟨-, -, -, hblk, -, -⟩ := hS
  obtain ⟨hEmem, hEE, heE, -, -, -, -⟩ := hblk _ hρ x hx
  have h0' : ∀ i, PowerSeries.constantCoeff (twistedRestriction S ψ hψ (v i)) = 0 := fun i => by
    rw [← point_eq_constantCoeff_twistedRestriction φ hφ hC h0 ψ hψ hψφ (hv.1 i)]
    exact hφv i
  have hV := twistedRestriction_eq_zero_of_constantCoeff_eq_zero N n hnL ψ hψ (E x (Y.rho n)) hEmem heE y hv hna h0'
  choose w hw hwe using fun i => exists_eq_sum_X_mul_of_twistedRestriction_eq_zero hW hD (ExpInd_thm Cp p) ψ hψ (hv.1 i) (hV i)
  set M := (E x (Y.rho n)).map (Y.jt n) with hM
  have hMM : M * M = M := by
    rw [hM, map_jt_mul_map_jt N n hnL _ _ hEmem hEmem, hEE]
  refine ⟨fun l => M.mulVec (fun i => w i l), fun l => ⟨fun i => ?_, ?_⟩, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, hM, Matrix.map_apply]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (Y.levelRestriction_mem₂ n hnL _ (hEmem i j)) (hw j l)
  · rw [Matrix.mulVec_mulVec, hMM]
  · have hvsum : v = ∑ l, S.mono 0 (MvPowerSeries.X l.succ) • (fun i => w i l) := by
      funext i
      rw [hwe i]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [← hv.2, hvsum]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul]

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
