import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.WhittakerFunctionalUnfolding
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox
variable {x : LF}

def dgH (n : ℕ) : x.Kˣ →* x.G n where
  toFun := dgG n
  map_one' := by
    ext i j; simp only [dgG, Units.val_one, diagonal, of_apply, one_apply]; split_ifs <;> simp_all
  map_mul' u w := by
    ext : 1
    simp only [dgG, Units.val_mul, diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp

theorem firstDiagonalHom_apply (n : ℕ) (u : x.Kˣ) : dgH n u = dgG n u := rfl

def iota (n : ℕ) : GL (Fin 1) x.K →* x.G n := (dgH n).comp GeneralLinearGroup.det

theorem iota_cont (n : ℕ) : Continuous (iota (x := x) n) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun h : GL (Fin 1) x.K => diagonal fun i : Fin n => if i.val = 0 then h.val.det else 1
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    split_ifs
    · exact (Units.continuous_val.matrix_det)
    · exact continuous_const
  · show Continuous fun h : GL (Fin 1) x.K => diagonal fun i : Fin n =>
      if i.val = 0 then (((GeneralLinearGroup.det h)⁻¹ : x.Kˣ) : x.K) else 1
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    split_ifs
    · have : (fun h : GL (Fin 1) x.K => (((GeneralLinearGroup.det h)⁻¹ : x.Kˣ) : x.K)) =
          fun h => (h⁻¹).val.det := by
        funext h; rw [← map_inv]; rfl
      rw [this]; exact (Units.continuous_coe_inv.matrix_det)
    · exact continuous_const

theorem isCompact_integralGL_one : IsCompact ((RamanujanSelberg.KO x.v 1 : Subgroup (GL (Fin 1) x.K)) : Set (GL (Fin 1) x.K)) := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact


theorem blk_eq (n : ℕ) (h : x.G 1) (u : Fin 0 × Fin 1 → x.K) :
    blk n h u = diagonal fun i : Fin n => if i.val = 0 then h.val 0 0 else 1 := by
  ext a b
  unfold blk
  simp only [of_apply, diagonal_apply]
  by_cases hb : b.val < 1
  · have hb0 : b.val = 0 := by omega
    by_cases ha : a.val < 1
    · have : a = b := Fin.ext (by omega)
      subst this
      simp only [if_true, hb0]
      congr
    · rw [dif_pos hb, dif_neg ha, dif_neg (by omega), if_neg (fun e : a = b => ha (by rw [e]; exact hb))]
  · rw [dif_neg hb]
    by_cases e : a = b
    · subst e; simp [show a.val ≠ 0 by omega]
    · simp [e]

theorem ev_firstDiagonal (n : ℕ) (W : x.G n → ℂ) (c : x.Kˣ) (M : Matrix (Fin n) (Fin n) x.K)
    (hM : M = diagonal fun i : Fin n => if i.val = 0 then (c : x.K) else 1) : ev W M = W (dgG n c) := by
  have hd : M.det ≠ 0 := by
    rw [hM, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> simp
  rw [ev, dif_pos hd]
  congr 1
  ext : 1
  simp [hM, dgG]


theorem norm_det_integralGL_one (kk : RamanujanSelberg.KO x.v 1) : ‖((GeneralLinearGroup.det kk.1 : x.Kˣ) : x.K)‖ = 1 := by
  have h : (kk : GL (Fin 1) x.K) ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin 1) := by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact kk.2
  exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 h).2

theorem psi_eq (D : Ms x) (n : ℕ) (W : x.G n → ℂ) (s : ℂ) :
    RankinSelbergIntegralLowerRank D 0 W (fun _ : x.G 1 => 1) s = ∑' k : ℤ,
      (∫ kk : RamanujanSelberg.KO x.v 1, W (dgG n (D.ϖ ^ k * GeneralLinearGroup.det kk.1)) ∂D.dk 1) *
        ((‖(D.ϖ : x.K)‖ ^ k : ℝ) : ℂ) ^ (s - ((n : ℂ) - 1) / 2) := by
  unfold RankinSelbergIntegralLowerRank iwasawaIntegral₂
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  congr 1; funext k
  simp only [Fin.prod_univ_one, Equiv.funUnique_symm_apply, Nat.cast_one, sub_self, Fin.val_zero,
    Nat.cast_zero, mul_zero, zero_mul, zpow_zero, one_mul, uniqueElim_const]
  rw [← integral_mul_const]
  congr 1; funext kk
  set c : x.Kˣ := D.ϖ ^ k * GeneralLinearGroup.det kk.1 with hc
  have hM : diagonal (fun _ : Fin 1 => ((D.ϖ ^ k : x.Kˣ) : x.K)) * kk.1.val =
      diagonal fun i : Fin 1 => if i.val = 0 then (c : x.K) else 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [hc, diagonal_mul, Matrix.det_unique]
  rw [ev_firstDiagonal 1 _ c _ hM]
  have hb : ∀ u, ev W (blk n (dgG 1 c) u) = W (dgG n c) := fun u =>
    ev_firstDiagonal n W c _ (by rw [blk_eq]; simp [dgG])
  have hd : ‖(dgG 1 c).val.det‖ = ‖(D.ϖ : x.K)‖ ^ k := by
    have h1 : ‖(kk : GL (Fin 1) x.K).val 0 0‖ = 1 := by
      have := norm_det_integralGL_one kk; simpa [Matrix.det_unique] using this
    simp [dgG, hc, h1, norm_zpow]
  have hp : (Measure.pi fun _ : Fin 0 × Fin 1 => D.dx).real Set.univ = 1 := by
    rw [Measure.pi_of_empty]; simp
  simp only [hb, hd, integral_const, mul_one]
  simp [hp]


theorem iota_apply (n : ℕ) (h : GL (Fin 1) x.K) : iota (x := x) n h = dgG n (GeneralLinearGroup.det h) := rfl

instance compactSpaceIntegralGL : CompactSpace (RamanujanSelberg.KO x.v 1) := isCompact_iff_compactSpace.1 isCompact_integralGL_one
instance integralSubgroup_borelSpace : BorelSpace (RamanujanSelberg.KO x.v 1) := ⟨rfl⟩
instance ko_om : OpensMeasurableSpace (RamanujanSelberg.KO x.v 1) := inferInstance
instance measurableMulIntegralGLOne : MeasurableMul (RamanujanSelberg.KO x.v 1) :=
  ⟨fun _ => (continuous_const.mul continuous_id).measurable, fun _ => (continuous_id.mul continuous_const).measurable⟩

theorem integrable_of_continuous_integralGL_one (D : Ms x) (f : RamanujanSelberg.KO x.v 1 → ℂ) (hf : Continuous f) : Integrable f (D.dk 1) := by
  have := D.haarK 1
  exact hf.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _))

theorem int_eq (D : Ms x) {n : ℕ} (σ : Irr x n) (L : σ.V →ₗ[ℂ] ℂ) (a0 : σ.V) (N : ℕ)
    (r : Fin N → GL (Fin 1) x.K) (hN : 0 < N) (hr : ∀ i, r i ∈ RamanujanSelberg.KO x.v 1)
    (hfix : ∀ j ∈ RamanujanSelberg.KO x.v 1, σ.π (iota n j) (∑ i, σ.π (iota n (r i)) a0) = ∑ i, σ.π (iota n (r i)) a0) :
    ∫ kk : RamanujanSelberg.KO x.v 1, L (σ.π (iota n kk.1) a0) ∂D.dk 1 =
      ((D.dk 1).real Set.univ / N : ℂ) * L (∑ i, σ.π (iota n (r i)) a0) := by
  have := D.haarK 1
  set F : RamanujanSelberg.KO x.v 1 → ℂ := fun kk => L (σ.π (iota n kk.1) a0) with hF
  have hc : ∀ g : RamanujanSelberg.KO x.v 1 → RamanujanSelberg.KO x.v 1, Continuous g → Continuous (F ∘ g) := by
    intro g hg
    refine continuous_iff_continuousAt.2 fun k0 => ?_
    have hU : IsOpen {kk : RamanujanSelberg.KO x.v 1 | σ.π (iota n ((g k0).1⁻¹ * (g kk).1)) a0 = a0} :=
      (σ.smooth a0).preimage ((iota_cont n).comp (continuous_const.mul (continuous_subtype_val.comp hg)))
    have hk0 : k0 ∈ {kk : RamanujanSelberg.KO x.v 1 | σ.π (iota n ((g k0).1⁻¹ * (g kk).1)) a0 = a0} := by simp
    refine (continuousAt_const (y := F (g k0))).congr (Filter.eventually_of_mem (hU.mem_nhds hk0) fun kk hkk => ?_)
    simp only [Function.comp, hF]
    congr 1
    have : (g kk).1 = (g k0).1 * ((g k0).1⁻¹ * (g kk).1) := by group
    rw [this, map_mul, map_mul, Module.End.mul_apply, hkk]
  have hint : ∀ i, Integrable (fun kk : RamanujanSelberg.KO x.v 1 => F (kk * ⟨r i, hr i⟩)) (D.dk 1) := fun i =>
    integrable_of_continuous_integralGL_one D _ (hc _ (continuous_id.mul continuous_const))
  have hcomm : ∀ i (kk : RamanujanSelberg.KO x.v 1), F (kk * ⟨r i, hr i⟩) = F (⟨r i, hr i⟩ * kk) := by
    intro i kk; simp only [hF, Subgroup.coe_mul, iota_apply, map_mul, mul_comm (GeneralLinearGroup.det kk.1)]
  have hshift : ∀ i, ∫ kk, F (kk * ⟨r i, hr i⟩) ∂D.dk 1 = ∫ kk, F kk ∂D.dk 1 := by
    intro i
    simp_rw [hcomm i]
    exact integral_mul_left_eq_self F _
  have hsum : ∀ kk : RamanujanSelberg.KO x.v 1, ∑ i, F (kk * ⟨r i, hr i⟩) = L (∑ i, σ.π (iota n (r i)) a0) := by
    intro kk
    rw [← hfix kk.1 kk.2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hF, map_mul, Module.End.mul_apply]
  have key : (N : ℂ) * ∫ kk, F kk ∂D.dk 1 = (D.dk 1).real Set.univ * L (∑ i, σ.π (iota n (r i)) a0) := by
    calc (N : ℂ) * ∫ kk, F kk ∂D.dk 1 = ∑ i : Fin N, ∫ kk, F (kk * ⟨r i, hr i⟩) ∂D.dk 1 := by
          simp [hshift]
      _ = ∫ kk, ∑ i : Fin N, F (kk * ⟨r i, hr i⟩) ∂D.dk 1 := (integral_finsetSum _ fun i _ => hint i).symm
      _ = _ := by simp_rw [hsum]; rw [integral_const, Complex.real_smul]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [div_mul_eq_mul_div, eq_div_iff hN', ← key, mul_comm]


theorem whittakerUnitAveraging_holds : WhittakerUnitAveraging := by
  intro x n σ D _ W hW
  obtain ⟨Λ0, a0, hΛ0, rfl⟩ := hW
  let ρ : Representation ℂ (GL (Fin 1) x.K) σ.V := σ.π.comp (iota n)
  have hop : IsOpen {h | ρ h a0 = a0} := (σ.smooth a0).preimage (iota_cont n)
  obtain ⟨N, r, hN, hr, hfix⟩ := avg ρ (RamanujanSelberg.KO x.v 1) isCompact_integralGL_one a0 hop
  have hfix' : ∀ j ∈ RamanujanSelberg.KO x.v 1, σ.π (iota n j) (∑ i, σ.π (iota n (r i)) a0) = ∑ i, σ.π (iota n (r i)) a0 :=
    hfix
  refine ⟨Λ0, ∑ i, σ.π (iota n (r i)) a0, (D.dk 1).real Set.univ / N, hΛ0, ?_, fun s => ?_⟩
  · intro u hu
    have hm : dgG 1 u ∈ RamanujanSelberg.KO x.v 1 := by
      rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
      refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j
      · simp [dgG, hu]
      · show ‖(diagonal fun i : Fin 1 => if i.val = 0 then ((u⁻¹ : x.Kˣ) : x.K) else 1) 0 0‖ ≤ 1
        simp [hu]
    have hdet : GeneralLinearGroup.det (dgG 1 u) = u := by ext; simp [dgG]
    have := hfix' _ hm
    rwa [iota_apply, hdet] at this
  · rw [psi_eq]
    unfold Ser
    rw [← tsum_mul_left]
    congr 1; funext k
    rw [← mul_assoc]; congr 1
    have : ∀ kk : RamanujanSelberg.KO x.v 1, Λ0 (σ.π (dgG n (D.ϖ ^ k * GeneralLinearGroup.det kk.1)) a0) =
        (Λ0 ∘ₗ σ.π (dgG n (D.ϖ ^ k))) (σ.π (iota n kk.1) a0) := by
      intro kk
      simp only [LinearMap.comp_apply, iota_apply, ← firstDiagonalHom_apply, map_mul, Module.End.mul_apply]
    simp_rw [this]
    rw [int_eq D σ _ a0 N r hN hr hfix']
    rfl

theorem jpssInGodementJacquetSpan_of_core (hC : Core) : ArtinGalois.Z.JPSSInGodementJacquetSpan := jpssInGodementJacquetSpan_of_unitAveraging whittakerUnitAveraging_holds hC

end ArtinGaloisProofs.GodementJacquetBox
