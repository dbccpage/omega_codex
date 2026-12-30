import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.IntegralNonnegative
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.UnipotentQuotientIntegralNonneg

theorem ev_eq {x : LocalCorrespondence.LF} {n : ℕ} (f : x.G n → ℂ) (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K) (g : x.G n) :
    LocalCorrespondence.ev f (ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.unitriangularOfEntries b * g.val) = f (ArtinGalois.LocalZetaUnfolding.unipotentGL₂ (n := n) b * g) := by
  have hd : (ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.unitriangularOfEntries b * g.val).det ≠ 0 := by
    rw [Matrix.det_mul, show ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.unitriangularOfEntries b = ArtinGalois.LocalZetaUnfolding.unip b from rfl, ArtinGalois.LocalZetaUnfolding.det_unip, one_mul]
    exact (Matrix.isUnits_det_units g).ne_zero
  unfold LocalCorrespondence.ev
  rw [dif_pos hd]
  exact congrArg f (Units.ext rfl)

theorem key {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (μ : Measure (x.G n)) (hμ : μ.IsHaarMeasure) : ∃ c : ℂ,
    ∀ f : x.G n → ℂ, Integrable f μ → ∫ g, f g ∂μ = c * LocalCorrespondence.iwasawaIntegral₂ D fun a : x.G n =>
      ∫ b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K, LocalCorrespondence.ev f (ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.unitriangularOfEntries b * a.val) ∂Measure.pi fun _ => D.dx := by
  obtain ⟨c, hc⟩ := ArtinGalois.LocalZetaUnfolding.haarMeasureIwasawaFormula_holds x n μ D hμ
  refine ⟨c, fun f hf => ?_⟩
  rw [hc f hf]
  simp only [ev_eq]

theorem lc_int {x : LocalCorrespondence.LF} {n : ℕ} (μ : Measure (x.G n)) (hμ : μ.IsHaarMeasure) (f : x.G n → ℂ)
    (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) : Integrable f μ := by
  have := hμ
  exact h1.continuous.integrable_of_hasCompactSupport h2

theorem ind_lc {x : LocalCorrespondence.LF} {n : ℕ} :
    IsLocallyConstant ((SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)).indicator fun _ => (1 : ℂ)) := by
  have ho : IsOpen (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := SymplecticTransfer.integralGLSubgroup_open
  have hc : IsClosed (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := Subgroup.isClosed_of_isOpen _ ho
  refine (IsLocallyConstant.iff_exists_open _).2 fun g => ?_
  by_cases hg : g ∈ (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n))
  · exact ⟨_, ho, hg, fun g' hg' => by simp [Set.indicator_of_mem hg', Set.indicator_of_mem hg]⟩
  · exact ⟨_, hc.isOpen_compl, hg, fun g' hg' => by
      rw [Set.indicator_of_notMem hg', Set.indicator_of_notMem hg]⟩

theorem ind_cs {x : LocalCorrespondence.LF} {n : ℕ} :
    HasCompactSupport ((SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)).indicator fun _ => (1 : ℂ)) :=
  HasCompactSupport.intro (SymplecticTransfer.integralGLSubgroup_compact (F := x.F) (v := x.v)) fun _ hg => Set.indicator_of_notMem hg _

theorem ind_nonneg {x : LocalCorrespondence.LF} {n : ℕ} (D : LocalCorrespondence.Ms x) (a : x.G n) :
    0 ≤ ∫ b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → x.K, LocalCorrespondence.ev ((SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)).indicator fun _ => (1 : ℂ))
      (ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.unitriangularOfEntries b * a.val) ∂Measure.pi fun _ => D.dx := by
  refine int_nonneg _ _ fun b => ?_
  rw [ev_eq]
  by_cases h : ArtinGalois.LocalZetaUnfolding.unipotentGL₂ (n := n) b * a ∈ (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n))
  · rw [Set.indicator_of_mem h]; exact zero_le_one
  · rw [Set.indicator_of_notMem h]

end ArtinGaloisProofs.UnipotentQuotientIntegralNonneg

theorem ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.intG_holds : ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.HaarMeasureUnipotentDisintegration := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.RightEquivariantAveraging.HaarMeasureUnipotentDisintegration
  intro x D n μ hμ
  have := hμ
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.key D μ hμ
  have hK0 : 0 < μ.real (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := ENNReal.toReal_pos
    (SymplecticTransfer.integralGLSubgroup_open.measure_pos μ ⟨1, Subgroup.one_mem _⟩).ne' SymplecticTransfer.integralGLSubgroup_compact.measure_lt_top.ne
  have e := hc _ (ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.lc_int μ hμ _ ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.ind_lc ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.ind_cs)
  rw [integral_indicator_const _ SymplecticTransfer.integralGLSubgroup_open.measurableSet, Complex.real_smul, mul_one] at e
  have hL := ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.unipotentQuotientIntegral_nonneg (m := n) D _ (ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.ind_nonneg (n := n) D)
  obtain ⟨L, hLe, hL0⟩ : ∃ L : ℂ, (μ.real (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) : ℂ) = c * L ∧ 0 ≤ L := ⟨_, e, hL⟩
  have him : L.im = 0 := by simpa using ((Complex.le_def.1 hL0).2).symm
  have hLr : 0 ≤ L.re := by simpa using (Complex.le_def.1 hL0).1
  have hre := congrArg Complex.re hLe
  have hi := congrArg Complex.im hLe
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, him, mul_zero, sub_zero,
    zero_add] at hre hi
  have hLp : 0 < L.re := lt_of_le_of_ne hLr fun h0 => by rw [← h0, mul_zero] at hre; linarith
  have hcim : c.im = 0 := by
    rcases mul_eq_zero.1 hi.symm with h | h
    · exact h
    · linarith
  have hcre : 0 < c.re := by nlinarith
  refine ⟨c.re, hcre, fun f h1 h2 => ?_⟩
  rw [show ((c.re : ℂ)) = c from Complex.ext (by simp) (by simp [hcim])]
  exact hc f (ArtinGaloisProofs.UnipotentQuotientIntegralNonneg.lc_int μ hμ f h1 h2)
