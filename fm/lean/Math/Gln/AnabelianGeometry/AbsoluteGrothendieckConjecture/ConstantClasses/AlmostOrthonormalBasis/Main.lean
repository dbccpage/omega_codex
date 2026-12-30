import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthonormalBasis.BasisScaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthonormalBasis.TateAlgebraRescaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.Lattice

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
open Matrix AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion
noncomputable section

theorem tateModuleAlmostOrthonormalBasis_holds : TateAlgebraModuleAlmostOrthonormalBasisLattice := by
  intro p m hp
  obtain ⟨C, hC, hS⟩ := exists_scaled_almost_orthogonal_basis p m hp
  refine ⟨C, hC, ?_⟩
  intro F _ _ _ _ c ρ N hpF hc hcρ hN1 hN2 hN3
  subst hcρ
  have hιs : ∀ a, laι c hc ((laθ c hc).symm a) =
      algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (tateGaussField F 1 (fun _ => (1 : ℝ))) a := by
    intro a; simp [laι]
  have H : NormedLatticeData (laι c hc) (fun f : TT F ‖c‖ => g1 ‖c‖ (f : PowerSeries F)) N :=
    { inj := laι_inj c hc
      frac := by
        intro x
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) x
        refine ⟨(laθ c hc).symm a, (laθ c hc).symm b, ?_, by rw [hιs, hιs]⟩
        rw [hιs]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      nrm := laι_norm c hc
      smul := hN1
      ultra := hN2
      low := hN3 }
  have hπ : ‖(p : tateGaussField F 1 (fun _ => (1 : ℝ)))‖ = (p : ℝ)⁻¹ := by
    have h1 : tateConst (fun _ : Fin 1 => (1 : ℝ)) (p : F) = (p : polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) :=
      Subtype.ext (by simp [tateConst])
    rw [← map_natCast (algebraMap (polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (tateGaussField F 1 (fun _ => (1 : ℝ)))) p,
      ← h1, norm_algebraMap_tateConst, hpF]
  obtain ⟨g, hg, hup, hlo⟩ := hS (tateGaussField F 1 (fun _ => (1 : ℝ))) _ hπ (extendedNorm_smul H) (extendedNorm_add_le_max H) (exists_mul_norm_le_extendedNorm H)
  obtain ⟨E, P, hE, hP, hd⟩ := latticeFactorizationGaussField_thm F (unitGaussFieldCompletion F) tateToGaussCompletion tateToGaussCompletion_norm dense_polynomial_fractions_gaussCompletion m g hg
  have hh : ∀ i j, ‖P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F 1 (fun _ => (1 : ℝ)))).subtype i j‖ ≤ 1 :=
    fun i j => (P i j).2
  generalize P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F 1 (fun _ => (1 : ℝ)))).subtype = h at hP hd hh
  have hu : IsUnit h.det := isUnit_iff_ne_zero.2 (norm_pos_iff.mp (by rw [hd]; exact one_pos))
  refine ⟨E.map (laθ c hc).symm, ?_, fun f => ?_⟩
  · have := hE.map (laθ c hc).symm.toRingHom
    rw [RingHom.map_det] at this
    exact this
  have key : N (E.map (laθ c hc).symm *ᵥ f) = laN (laι c hc) (fun f : TT F ‖c‖ => g1 ‖c‖ (f : PowerSeries F)) N
      (g *ᵥ (h *ᵥ fun j => laι c hc (f j))) := by
    rw [← la_ι H, mulVec_mulVec, hP]
    congr 1
    funext i
    simp only [mulVec, dotProduct, map_sum, map_mul, map_apply, hιs]
  rw [key]
  refine ⟨fun b hb hf => hup _ b hb (norm_mulVec_apply_le_of_entries_le_one h hh _ hb fun j => by rw [laι_norm]; exact hf j), fun i => ?_⟩
  have h0 : (fun j => laι c hc (f j)) = h⁻¹ *ᵥ (h *ᵥ fun j => laι c hc (f j)) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  rw [← laι_norm c hc, congrFun h0 i]
  exact norm_mulVec_apply_le_of_entries_le_one _ (norm_inv_le_one_of_norm_det_eq_one h hh hd) _ ((norm_nonneg _).trans (hlo _ i)) (hlo _) i

end
end AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice
