import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.ChangeOfVariables
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding ArtinGalois.ShellFunctionIntegrals Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralChangeOfVariables
variable {x : LF} {n : ℕ}

def Wsh (D : Ms x) (W : x.G n → ℂ) (a : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) x.K) : ℂ :=
  if InSh D a M then ev W M else 0

theorem isOpen_setOf_inK (m : ℕ) : IsOpen {j : Matrix (Fin n) (Fin n) x.K | InPrincipalCongruenceSubgroup m j} := by
  have e : {j : Matrix (Fin n) (Fin n) x.K | InPrincipalCongruenceSubgroup m j} =
      ⋂ a, ⋂ b, (fun j : Matrix (Fin n) (Fin n) x.K => (j - 1) a b) ⁻¹' Metric.closedBall 0 ((x.q : ℝ) ^ (-(m : ℤ))) := by
    ext j; simp [InPrincipalCongruenceSubgroup]
  rw [e]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  refine (IsUltrametricDist.isOpen_closedBall _ (ArtinGaloisProofs.z6int2.eps_pos x m).ne').preimage ?_
  exact (continuous_id.sub continuous_const).matrix_elem a b

theorem mem_KO_of_mem_principalCongruenceSubgroupGL {m : ℕ} {j : x.G n} (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m) : j ∈ RamanujanSelberg.KO x.v n := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m hj

theorem Wsh_loc {D : Ms x} {W : x.G n → ℂ} {a : Fin n → ℤ} {m : ℕ} (hm : 0 < m)
    (hW : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) {M : Matrix (Fin n) (Fin n) x.K} (hM : M.det ≠ 0) :
    ∀ᶠ N in 𝓝 M, Wsh D W a N = Wsh D W a M := by
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
  have hφ : Continuous fun N : Matrix (Fin n) (Fin n) x.K => M⁻¹ * N := continuous_const.matrix_mul continuous_id
  have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMu
  have hS : (fun N : Matrix (Fin n) (Fin n) x.K => M⁻¹ * N) ⁻¹' {j | InPrincipalCongruenceSubgroup m j} ∈ 𝓝 M := by
    refine hφ.continuousAt.preimage_mem_nhds ?_
    rw [h1]
    refine (isOpen_setOf_inK m).mem_nhds ?_
    intro a b; simp only [sub_self, Matrix.zero_apply, norm_zero]; exact (ArtinGaloisProofs.z6int2.eps_pos x m).le
  have hD : {N : Matrix (Fin n) (Fin n) x.K | N.det ≠ 0} ∈ 𝓝 M :=
    (isOpen_ne_fun (continuous_id.matrix_det) continuous_const).mem_nhds hM
  filter_upwards [hS, hD] with N hN hNd
  obtain ⟨jG, hjv, hjK⟩ := ArtinGaloisProofs.ElementaryZetaIntegral.exists_mem_congruence_of_inK hm (show InPrincipalCongruenceSubgroup m (M⁻¹ * N) from hN)
  have hNe : N = M * jG.val := by rw [hjv, Matrix.mul_nonsing_inv_cancel_left M N hMu]
  have hG : GeneralLinearGroup.mkOfDetNeZero N hNd = GeneralLinearGroup.mkOfDetNeZero M hM * jG := by
    ext1; simp [hNe]
  have hK := mem_KO_of_mem_principalCongruenceSubgroupGL hjK
  have hev : ev W N = ev W M := by
    unfold ev
    rw [dif_pos hNd, dif_pos hM, hG, hW _ _ (ArtinGaloisProofs.ElementaryZetaIntegral.inK_of_mem_principalCongruenceSubgroup hjK)]
  have hsh : InSh D a N ↔ InSh D a M := by
    constructor
    · rintro ⟨v, k, hk, e⟩
      refine ⟨v, k * jG⁻¹, (RamanujanSelberg.KO x.v n).mul_mem hk ((RamanujanSelberg.KO x.v n).inv_mem hK), ?_⟩
      have : M = N * (jG⁻¹ : x.G n).val := by
        rw [hNe, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      rw [this, e, Units.val_mul, Matrix.mul_assoc]
    · rintro ⟨v, k, hk, e⟩
      refine ⟨v, k * jG, (RamanujanSelberg.KO x.v n).mul_mem hk hK, ?_⟩
      rw [hNe, e, Units.val_mul, Matrix.mul_assoc]
  unfold Wsh
  simp only [hsh, hev]

theorem continuous_dg_prod : Continuous fun p : x.K × (Fin (n - 1) → x.K) => dg (n := n) p.1 := by
    unfold dg
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    split_ifs
    · exact continuous_fst
    · exact continuous_const
theorem continuous_uR_prod : Continuous fun p : x.K × (Fin (n - 1) → x.K) => uR (n := n) p.2 := by
    refine continuous_matrix fun i j => ?_
    simp only [uR, of_apply]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_snd
    · exact continuous_const
theorem F_cont : Continuous fun p : x.K × (Fin (n - 1) → x.K) =>
      (cm (n := n) fun i => if i.val = 0 then (1 : x.K) else 0)⁻¹ * dg (n := n) p.1 * uR (n := n) p.2 :=
    (continuous_const.matrix_mul continuous_dg_prod).matrix_mul continuous_uR_prod
theorem continuousAt_prod_inv_fst (θ : x.K) (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) : ContinuousAt (fun z : x.K × (Fin (n - 1) → x.K) => (z.1⁻¹, z.2)) (θ, ρ) :=
    ((continuous_fst.continuousAt).inv₀ hθ).prodMk continuous_snd.continuousAt

theorem Gm_cont (θ : x.K) (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) :
    ContinuousAt (fun z : x.K × (Fin (n - 1) → x.K) => CompanionTorusMatrix (n := n) z.1 z.2) (θ, ρ) := by
  have e : (fun z : x.K × (Fin (n - 1) → x.K) => CompanionTorusMatrix (n := n) z.1 z.2) =
      (fun p : x.K × (Fin (n - 1) → x.K) =>
        (cm (n := n) fun i => if i.val = 0 then (1 : x.K) else 0)⁻¹ * dg (n := n) p.1 * uR (n := n) p.2) ∘
      (fun z : x.K × (Fin (n - 1) → x.K) => (z.1⁻¹, z.2)) := by
    funext z; rfl
  rw [e]
  exact F_cont.continuousAt.comp (continuousAt_prod_inv_fst θ hθ ρ)

theorem Af_eq_Wsh_mul_norm_cpow (D : Ms x) (W : x.G n → ℂ) (s : ℂ) (a : Fin n → ℤ) (z : x.K × (Fin (n - 1) → x.K)) :
    ShellIntegrandSubstituted D W s a z = Wsh D W a (CompanionTorusMatrix z.1 z.2) * (‖z.1‖ : ℂ) ^ (s - ((n : ℂ) - 1) / 2 - 1) := by
  unfold ShellIntegrandSubstituted Wsh; split_ifs <;> simp

theorem measurable_Af (hn : 2 ≤ n) {D : Ms x} {W : x.G n → ℂ} {m : ℕ} (hm : 0 < m)
    (hW : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (s : ℂ) (a : Fin n → ℤ) : Measurable (ShellIntegrandSubstituted D W s a) := by
  set U : Set (x.K × (Fin (n - 1) → x.K)) := {z | z.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_fst continuous_const
  have e : ShellIntegrandSubstituted D W s a = U.piecewise (ShellIntegrandSubstituted D W s a) (fun _ => 0) := by
    ext z
    by_cases h : z.1 = 0
    · rw [Set.piecewise_eq_of_notMem _ _ _ (by simpa [U] using h)]
      have : z = (0, z.2) := Prod.ext h rfl
      rw [this, Af_zero_fst_eq_zero (by omega)]
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
  rw [e]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hU.measurableSet
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hz' : z.1 ≠ 0 := hz
  have hA : ContinuousAt (fun z : x.K × (Fin (n - 1) → x.K) => Wsh D W a (CompanionTorusMatrix z.1 z.2)) z := by
    have hd : (CompanionTorusMatrix (n := n) z.1 z.2).det ≠ 0 := by
      rw [← norm_ne_zero_iff, det_Gm (by omega)]; simpa using hz'
    have hev := Wsh_loc (D := D) (W := W) (a := a) hm hW hd
    have hc := Gm_cont (n := n) z.1 hz' z.2
    have : ∀ᶠ y in 𝓝 z, Wsh D W a (CompanionTorusMatrix y.1 y.2) = Wsh D W a (CompanionTorusMatrix z.1 z.2) := hc.eventually hev
    exact continuousAt_const.congr (this.mono fun y hy => hy.symm)
  have hP : ContinuousAt (fun z : x.K × (Fin (n - 1) → x.K) => (‖z.1‖ : ℂ) ^ (s - ((n : ℂ) - 1) / 2 - 1)) z := by
    refine ContinuousAt.cpow ?_ continuousAt_const ?_
    · exact (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).continuousAt
    · exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hz')
  have := hA.mul hP
  refine this.congr (Eventually.of_forall fun y => ?_)
  exact (Af_eq_Wsh_mul_norm_cpow D W s a y).symm

end ArtinGaloisProofs.ShellIntegralChangeOfVariables
