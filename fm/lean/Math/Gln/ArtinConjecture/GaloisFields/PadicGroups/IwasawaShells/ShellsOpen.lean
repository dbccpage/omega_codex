import Gln.ArtinConjecture.GaloisFields.PadicGroups.IwasawaShells.ExistenceUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShellIntegrals
variable {x : LF} {m : ℕ}

local instance bK' : BorelSpace x.K := ⟨rfl⟩

theorem det_dg1 (t : x.K) : (dg (n := m + 1) t).det = t := by
  rw [dg, det_diagonal, Fin.prod_univ_succ]
  simp

theorem det_uR1 (r : Fin (m + 1 - 1) → x.K) : (uR (n := m + 1) r).det = 1 := by
  have hb : (uR (n := m + 1) r).BlockTriangular id := by
    intro i j hij
    simp only [id] at hij
    have h1 : i ≠ j := ne_of_gt hij
    have h2 : i.val ≠ 0 := by have := Fin.lt_def.1 hij; omega
    simp only [uR, of_apply, if_neg h1]
    rw [dif_neg]
    rintro ⟨hp, -⟩
    exact h2 hp
  rw [det_of_isUpperTriangular hb]
  simp [uR]

theorem detC_ne : (cm (n := m + 1) fun i => if i.val = 0 then (1 : x.K) else 0).det ≠ 0 := by
  have h := ArtinGaloisProofs.z6swap.companionShiftMatrix_mul_diagonal (x := x) (m := m) (t := 1) one_ne_zero
  have := congrArg Matrix.det h
  rw [det_mul, det_one] at this
  exact left_ne_zero_of_mul_eq_one this

theorem det_Gm (θ : x.K) (ρ : Fin (m + 1 - 1) → x.K) :
    (CompanionTorusMatrix (n := m + 1) θ ρ).det = ((cm (n := m + 1) fun i => if i.val = 0 then (1 : x.K) else 0).det)⁻¹ * θ⁻¹ := by
  rw [CompanionTorusMatrix, det_mul, det_mul, det_nonsing_inv, det_dg1, det_uR1, mul_one, Ring.inverse_eq_inv']

theorem Gm_det_ne (θ : x.K) (ρ : Fin (m + 1 - 1) → x.K) : (CompanionTorusMatrix (n := m + 1) θ ρ).det ≠ 0 ↔ θ ≠ 0 := by
  rw [det_Gm]
  constructor
  · intro h h0; apply h; rw [h0, _root_.inv_zero, mul_zero]
  · intro h; exact mul_ne_zero (inv_ne_zero detC_ne) (inv_ne_zero h)

def IntegralInvertibleMatrixSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) x.K) := {M | (∀ i j, ‖M i j‖ ≤ 1) ∧ ‖M.det‖ = 1}

theorem isOpen_Kset (n : ℕ) : IsOpen (IntegralInvertibleMatrixSet (x := x) n) := by
  have h1 : IsOpen {M : Matrix (Fin n) (Fin n) x.K | ∀ i j, ‖M i j‖ ≤ 1} := by
    have e : {M : Matrix (Fin n) (Fin n) x.K | ∀ i j, ‖M i j‖ ≤ 1} =
        ⋂ i, ⋂ j, (fun M : Matrix (Fin n) (Fin n) x.K => M i j) ⁻¹' Metric.closedBall 0 1 := by
      ext M; simp
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall (0 : x.K) one_ne_zero).preimage (continuous_id.matrix_elem i j)
  have h2 : IsOpen {M : Matrix (Fin n) (Fin n) x.K | ‖M.det‖ = 1} := by
    have e : {M : Matrix (Fin n) (Fin n) x.K | ‖M.det‖ = 1} = (fun M : Matrix (Fin n) (Fin n) x.K => M.det) ⁻¹'
        Metric.sphere 0 1 := by ext M; simp
    rw [e]
    exact (IsUltrametricDist.isOpen_sphere (0 : x.K) one_ne_zero).preimage continuous_id.matrix_det
  exact h1.inter h2

theorem val_mem_Kset_iff_mem_integralGL {n : ℕ} (k : x.G n) : k.val ∈ IntegralInvertibleMatrixSet n ↔ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := by
  rw [SymplecticTransfer.mem_integralGL_iff_norm_det]
  rfl

theorem U_eq (D : Ms x) {n : ℕ} (a : Fin n → ℤ) : {M : Matrix (Fin n) (Fin n) x.K | InSh D a M} =
    ⋃ v : UnipotentIndex n → x.K, (fun M => (unip v * diagonal (fun i => (D.ϖ ^ a i).val))⁻¹ * M) ⁻¹' IntegralInvertibleMatrixSet n := by
  have hu : ∀ v : UnipotentIndex n → x.K, IsUnit (unip v * diagonal (fun i => (D.ϖ ^ a i).val)).det := fun v => by
    rw [← val_unipotentGL, ← uniformizer_torus_val, ← Units.val_mul]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨v, k, hk, rfl⟩
    refine ⟨v, ?_⟩
    rw [nonsing_inv_mul_cancel_left _ _ (hu v), val_mem_Kset_iff_mem_integralGL]
    exact (mem_maximalCompact_iff_mem_integralGL₃ k).1 hk
  · rintro ⟨v, hv⟩
    have hd : ((unip v * diagonal (fun i => (D.ϖ ^ a i).val))⁻¹ * M).det ≠ 0 := by
      intro h0; have := hv.2; rw [h0, norm_zero] at this; exact zero_ne_one this
    let k : x.G n := GeneralLinearGroup.mkOfDetNeZero _ hd
    refine ⟨v, k, (mem_maximalCompact_iff_mem_integralGL₃ k).2 ((val_mem_Kset_iff_mem_integralGL k).1 hv), ?_⟩
    show M = _ * (_⁻¹ * M)
    rw [mul_nonsing_inv_cancel_left _ _ (hu v)]

theorem U_open (D : Ms x) {n : ℕ} (a : Fin n → ℤ) : IsOpen {M : Matrix (Fin n) (Fin n) x.K | InSh D a M} := by
  rw [U_eq]
  exact isOpen_iUnion fun v => (isOpen_Kset n).preimage (continuous_const.matrix_mul continuous_id)

theorem P_cont : Continuous fun p : x.K × (Fin (m + 1 - 1) → x.K) =>
    (cm (n := m + 1) fun i => if i.val = 0 then (1 : x.K) else 0)⁻¹ * dg (n := m + 1) p.1 * uR (n := m + 1) p.2 := by
  refine (continuous_const.matrix_mul ?_).matrix_mul ?_
  · refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    split_ifs
    · exact continuous_fst
    · exact continuous_const
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [uR, of_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_snd
    · exact continuous_const

def ShellParametrization (p : x.K × (Fin (m + 1 - 1) → x.K)) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K :=
  (cm (n := m + 1) fun i => if i.val = 0 then (1 : x.K) else 0)⁻¹ * dg (n := m + 1) p.1 * uR (n := m + 1) p.2

theorem Gm_eq : (fun z : x.K × (Fin (m + 1 - 1) → x.K) => CompanionTorusMatrix (n := m + 1) z.1 z.2) =
    ShellParametrization ∘ fun z => (z.1⁻¹, z.2) := rfl

theorem Gm_contOn : ContinuousOn (fun z : x.K × (Fin (m + 1 - 1) → x.K) => CompanionTorusMatrix (n := m + 1) z.1 z.2) {z | z.1 ≠ 0} := by
  rw [Gm_eq]
  have h1 : ContinuousOn (fun z : x.K × (Fin (m + 1 - 1) → x.K) => (z.1⁻¹, z.2)) {z | z.1 ≠ 0} :=
    (continuousOn_fst.inv₀ fun z hz => hz).prodMk continuousOn_snd
  exact (P_cont (x := x) (m := m)).comp_continuousOn h1

theorem sh_open (D : Ms x) (a : Fin (m + 1) → ℤ) :
    IsOpen {z : x.K × (Fin (m + 1 - 1) → x.K) | InSh D a (CompanionTorusMatrix (n := m + 1) z.1 z.2)} := by
  have e : {z : x.K × (Fin (m + 1 - 1) → x.K) | InSh D a (CompanionTorusMatrix (n := m + 1) z.1 z.2)} =
      {z | z.1 ≠ 0} ∩ (fun z : x.K × (Fin (m + 1 - 1) → x.K) => CompanionTorusMatrix (n := m + 1) z.1 z.2) ⁻¹'
        {M | InSh D a M} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h => ⟨(Gm_det_ne z.1 z.2).1 (inSh_det h), h⟩, fun h => h.2⟩
  rw [e]
  exact Gm_contOn.isOpen_inter_preimage (isOpen_ne_fun continuous_fst continuous_const) (U_open D a)

end ArtinGaloisProofs.ShellIntegrals

theorem ArtinGaloisProofs.ShellIntegrals.shP : ArtinGalois.ShellSumWhittakerSupport.ShP := by
  unfold ArtinGalois.ShellSumWhittakerSupport.ShP
  intro x n D hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : BorelSpace x.K := ⟨rfl⟩
  refine ⟨fun a => (ArtinGaloisProofs.ShellIntegrals.sh_open D a).measurableSet, fun a b M ha hb => ArtinGaloisProofs.ShellIntegrals.inSh_unique D a b M ha hb,
    fun z hz => ?_⟩
  have hd := (ArtinGaloisProofs.ShellIntegrals.Gm_det_ne z.1 z.2).2 hz
  exact ArtinGaloisProofs.ShellIntegrals.inSh_exists D (GeneralLinearGroup.mkOfDetNeZero _ hd)
