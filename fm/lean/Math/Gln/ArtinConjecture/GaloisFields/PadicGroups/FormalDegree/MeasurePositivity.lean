import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.MatrixCoefficientIntegral
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SchurOrthogonalityConstant
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.ContragredientWhittakerVector ArtinGaloisProofs.a5_e1b
open ArtinGaloisProofs.SupercuspidalFixedPlace (InCentralPeriodShell hG Z)

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem vol_pos (x : LocalCorrespondence.LF) (n : ℕ) : 0 < (hG x n).real (Kg x n : Set (x.G n)) :=
  ENNReal.toReal_pos (SymplecticTransfer.integralGLSubgroup_open.measure_pos _ ⟨1, one_mem _⟩).ne' SymplecticTransfer.integralGLSubgroup_compact.measure_lt_top.ne

theorem const_pos (D : LocalCorrespondence.Ms x) (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ F : x.G n → ℂ, Continuous F → HasCompactSupport F →
    Z D F = (C : ℂ) * ∫ g, F g ∂hG x n := by
  obtain ⟨C, C0, hC⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.unipotent_integral_eq_const_mul_haar D n
  set S : Set (x.G n) := (Kg x n : Set (x.G n)) with hS
  have hcl : IsClopen S := ⟨Subgroup.isClosed_of_isOpen _ SymplecticTransfer.integralGLSubgroup_open, SymplecticTransfer.integralGLSubgroup_open⟩
  have hF : Continuous (S.indicator fun _ => (1 : ℂ)) :=
    continuous_const.indicator fun a ha => by simp [hcl.frontier_eq] at ha
  have hK : HasCompactSupport (S.indicator fun _ => (1 : ℂ)) :=
    HasCompactSupport.intro SymplecticTransfer.integralGLSubgroup_compact fun g hg => Set.indicator_of_notMem hg _
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ Z D (S.indicator fun _ => (1 : ℂ)) = r := by
    refine ArtinGaloisProofs.SupercuspidalFixedPlace.unipotentQuotientIntegral_nonneg₂ D fun g => ?_
    refine ⟨∫ b, S.indicator (fun _ => (1 : ℝ)) (ArtinGaloisProofs.SupercuspidalFixedPlace.uM b * g)
      ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => D.dx), integral_nonneg fun b => Set.indicator_nonneg (fun _ _ => zero_le_one) _, ?_⟩
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [Set.indicator]; split_ifs <;> simp
  have h := hC _ hF hK
  rw [hr, integral_indicator_const _ SymplecticTransfer.integralGLSubgroup_open.measurableSet, Complex.real_smul, mul_one] at h
  have hv : 0 < (hG x n).real S := vol_pos x n
  have hCr : C = ((r / (hG x n).real S : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hv.ne')]
    exact h.symm
  refine ⟨r / (hG x n).real S, lt_of_le_of_ne (div_nonneg r0 hv.le) fun e => C0 ?_, fun F h1 h2 => ?_⟩
  · rw [hCr, ← e, Complex.ofReal_zero]
  · exact (hC F h1 h2).trans (congrArg (fun z : ℂ => z * ∫ g, F g ∂hG x n) hCr)

variable {σ σ₂ : LocalCorrespondence.Irr x n} {L : Lam x n}

theorem hasCompactSupport_matrixCoeff_integrand (hn : 0 < n) (M : CompactInductionModel σ L) (N : DualInducedModel σ₂ L) {t : x.G n} {a : L.V} (P : Module.Dual ℂ L.V)
    (B : σ.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ) (hinv : ∀ g v b, B (σ.π g v) (σ₂.π g b) = B v b)
    (hB2 : ∀ v, B v (N.vec t P) = P (M.T v t⁻¹))
    (a1 : σ.V) (b1 : σ₂.V) {u u' : x.G n} (hu : IsUpperUnitriangularLocal u) (hu' : IsUpperUnitriangularLocal u') :
    HasCompactSupport (CoefficientIntegrand B a1 b1 (σ.π u (σ.π t (M.iota a))) (σ₂.π u' (N.vec t P))) := by
  have hcont : Continuous fun k : x.G n => u * (t * k * t⁻¹) * u'⁻¹ :=
    (continuous_mul_const u'⁻¹).comp ((continuous_const_mul u).comp
      ((continuous_mul_const t⁻¹).comp (continuous_const_mul t)))
  have hcpt : IsCompact (Kg x n : Set (x.G n)) := SymplecticTransfer.integralGLSubgroup_compact
  refine HasCompactSupport.intro (hcpt.image hcont) fun g hg => ?_
  by_contra hne
  unfold CoefficientIntegrand at hne
  split_ifs at hne with hs
  · have e1 : B (σ.π u (σ.π t (M.iota a))) (σ₂.π g (σ₂.π u' (N.vec t P))) =
        P (CosetSupportedFunction L a ((t⁻¹ * u⁻¹ * g * u' * t)⁻¹)) := by
      rw [← hinv (g * u')⁻¹, ← Module.End.mul_apply (σ₂.π g), ← map_mul, ← Module.End.mul_apply (σ₂.π (g * u')⁻¹),
        ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, hB2, M.tr, M.tr, M.tr, M.T_iota]
      congr 2
      group
    obtain ⟨k, hk⟩ : ∃ k, k = t⁻¹ * u⁻¹ * g * u' * t := ⟨_, rfl⟩
    rw [← hk] at e1
    have hz : k⁻¹ ∈ CenterMulIntegralPoints x n := mem_ZK_of_Fa_ne_zero fun h => hne (by rw [e1, h, map_zero, map_zero, mul_zero])
    have hsk : InCentralPeriodShell k := by
      have : ‖k.val.det‖ = ‖g.val.det‖ := by
        rw [hk]
        simp only [Units.val_mul, Matrix.det_mul, norm_mul]
        rw [uni_norm (inv_mem (s := Uni x n) hu : IsUpperUnitriangularLocal u⁻¹), uni_norm hu', mul_one, mul_one,
          mul_comm ‖(t⁻¹).val.det‖, mul_assoc, mul_comm ‖(t⁻¹).val.det‖, norm_inv_det, mul_one]
      simpa only [InCentralPeriodShell, this] using hs
    exact hg ⟨k, mem_maximalCompact_of_mem_centreCompact hn (by simpa using centreCompact_inv_mem hz) hsk, by rw [hk]; group⟩
  · exact hne rfl

theorem d1_row {m : ℕ} (h : x.G m) (u : x.G (m + 1)) (hu : IsUpperUnitriangularLocal u) (j : Fin (m + 1)) :
    (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h * u).val (Fin.last m) j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j := by
  have e : ∀ i, (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val) (Fin.last m) i = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) i :=
    fun i => by simp [ArtinGalois.EllipticWhittakerLocal.QL.d1, Matrix.one_apply]
  rw [Units.val_mul, ArtinGaloisProofs.SupercuspidalFixedPlace.blockEmbedding_val₃, Matrix.mul_apply, Finset.sum_congr rfl fun i _ => by rw [e i]]
  rw [← Matrix.mul_apply, Matrix.one_mul]
  rcases eq_or_ne (Fin.last m) j with rfl | hj
  · rw [hu.2, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hj]
    exact hu.1 (show j < Fin.last m from lt_of_le_of_ne (Fin.le_last j) hj.symm)

end ArtinGaloisProofs.SchurOrthogonalityConstant
