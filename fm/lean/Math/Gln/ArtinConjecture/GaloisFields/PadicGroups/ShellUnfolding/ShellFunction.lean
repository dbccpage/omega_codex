import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShellUnfolding.ShiftedCoordinates
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralSwap
variable {x : LF} {n : ℕ}
open ArtinGalois.ShellFunctionIntegrals

variable {m : ℕ}

theorem Cg_val {t : x.K} (ht : t ≠ 0) : (ArtinGaloisProofs.z6swap.CompanionShiftGL (m := m) ht).val = C0 (n := m + 1) t := rfl

theorem Ft_unip_mul (D : Ms x) {W : x.G (m + 1) → ℂ} {f : x.K → ℂ} {mm : ℕ} {Φ : Fn x (m + 1)} (hΦ : IsElementaryFunction D f mm Φ)
    (hW : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g) (s : ℂ) (a : Fin (m + 1) → ℤ) {t : x.K} (ht : t ≠ 0)
    (v : UnipotentIndex (m + 1) → x.K) (hv : ∀ p : UnipotentIndex (m + 1), p.1.2.val + 1 = m + 1 → v p = 0)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) : ShellFunction D W Φ s a t (unip v * M) = ShellFunction D W Φ s a t M := by
  unfold ShellFunction
  simp only [inSh_left_iff]
  split_ifs with h
  · have hd := det_ne_of_inSh h
    have hg : (ArtinGaloisProofs.z6swap.CompanionShiftGL ht * GeneralLinearGroup.mkOfDetNeZero M hd).val = C0 t * M := rfl
    have e : C0 t * (unip v * M) = unip (sh v) * (C0 t * M) := by rw [← mul_assoc, C0_conj t v hv, mul_assoc]
    rw [ev_left D hW, det_mul, det_unip, one_mul, e, ← hg, phi_left hΦ, unipotentCharacter_shift D v hv]
    have := ArtinGaloisProofs.ElementaryZetaIntegral.psiN_ne_zero D v
    field_simp
  · rfl

theorem Ft_mul_of_mem_principalCongruenceSubgroupGL (D : Ms x) {W : x.G (m + 1) → ℂ} {f : x.K → ℂ} {mm : ℕ} {Φ : Fn x (m + 1)} (hΦ : IsElementaryFunction D f mm Φ)
    (hK : ∀ g j : x.G (m + 1), InPrincipalCongruenceSubgroup mm j.val → W (g * j) = W g) (s : ℂ) (a : Fin (m + 1) → ℤ) {t : x.K}
    (ht : t ≠ 0) (g j : x.G (m + 1)) (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) mm) :
    ShellFunction D W Φ s a t (g.val * j.val) = ShellFunction D W Φ s a t g.val := by
  have hjK : j ∈ RamanujanSelberg.KO x.v (m + 1) := by rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ mm hj
  unfold ShellFunction
  simp only [inSh_right_iff _ j hjK]
  split_ifs with h
  · have e1 : C0 t * (g.val * j.val) = (ArtinGaloisProofs.z6swap.CompanionShiftGL ht * g * j).val := by
      rw [Units.val_mul, Units.val_mul, Cg_val, mul_assoc]
    have e2 : C0 t * g.val = (ArtinGaloisProofs.z6swap.CompanionShiftGL ht * g).val := by rw [Units.val_mul, Cg_val]
    rw [e1, e2, ArtinGaloisProofs.ElementaryZetaIntegral.phi_mul hΦ _ j hj, show g.val * j.val = (g * j).val from rfl, ev_val, ev_val,
      hK g j (ArtinGaloisProofs.ElementaryZetaIntegral.inK_of_mem_principalCongruenceSubgroup hj), Units.val_mul, det_mul, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ mm hj),
      mul_one]
  · rfl

theorem meas_loc {mm : ℕ} (hm : 0 < mm) (F : Matrix (Fin n) (Fin n) x.K → ℂ) (h0 : ∀ M, M.det = 0 → F M = 0)
    (hj : ∀ g j : x.G n, j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) mm → F (g.val * j.val) = F g.val) :
    Measurable (fun M : Fin n → Fin n → x.K => F (Matrix.of M)) := by
  intro S _
  set U : Set (Fin n → Fin n → x.K) := {M | (Matrix.of M).det ≠ 0} with hUdef
  have hdc : Continuous (fun M : Fin n → Fin n → x.K => (Matrix.of M).det) := Continuous.matrix_det continuous_id
  have hU : IsOpen U := isOpen_ne_fun hdc continuous_const
  have hA : IsOpen ((fun M : Fin n → Fin n → x.K => F (Matrix.of M)) ⁻¹' S ∩ U) := by
    rw [isOpen_iff_forall_mem_open]
    rintro M ⟨hMS, hMU⟩
    let g : x.G n := GeneralLinearGroup.mkOfDetNeZero (Matrix.of M) hMU
    refine ⟨{M' | (Matrix.of M').det ≠ 0 ∧ SymplecticTransfer.Cong x.v mm ((g⁻¹).val * Matrix.of M')}, ?_, ?_, ?_⟩
    · rintro M' ⟨h1, h2⟩
      obtain ⟨j, hj1, hj2⟩ := SymplecticTransfer.Cong.exists_gl hm h2
      have e : Matrix.of M' = g.val * j.val := by
        rw [hj2, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      refine ⟨?_, h1⟩
      show F (Matrix.of M') ∈ S
      rw [e, hj g j hj1]; exact hMS
    · exact hU.inter ((SymplecticTransfer.cong_clopen mm).isOpen.preimage (continuous_const.matrix_mul continuous_id))
    · refine ⟨hMU, ?_⟩
      have : (g⁻¹).val * Matrix.of M = 1 := by
        show (g⁻¹).val * g.val = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      show SymplecticTransfer.Cong x.v mm ((g⁻¹).val * Matrix.of M)
      rw [this]; exact SymplecticTransfer.Cong.one mm
  have hB : MeasurableSet ((fun M : Fin n → Fin n → x.K => F (Matrix.of M)) ⁻¹' S \ U) := by
    by_cases h : (0 : ℂ) ∈ S
    · have : (fun M : Fin n → Fin n → x.K => F (Matrix.of M)) ⁻¹' S \ U = Uᶜ := by
        ext M; simp only [Set.mem_diff, Set.mem_preimage, Set.mem_compl_iff]
        constructor
        · exact fun h => h.2
        · intro hM; refine ⟨?_, hM⟩; rw [h0 _ (by simpa [hUdef] using hM)]; exact h
      rw [this]; exact hU.measurableSet.compl
    · have : (fun M : Fin n → Fin n → x.K => F (Matrix.of M)) ⁻¹' S \ U = ∅ := by
        ext M; simp only [Set.mem_diff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hS; by_contra hM; rw [h0 _ (by simpa [hUdef] using hM)] at hS; exact h hS
      rw [this]; exact MeasurableSet.empty
  have := hA.measurableSet.union hB
  rwa [Set.inter_union_diff] at this

theorem measurable_Ft (D : Ms x) {W : x.G (m + 1) → ℂ} {f : x.K → ℂ} {mm : ℕ} {Φ : Fn x (m + 1)} (hΦ : IsElementaryFunction D f mm Φ)
    (hK : ∀ g j : x.G (m + 1), InPrincipalCongruenceSubgroup mm j.val → W (g * j) = W g) (s : ℂ) (a : Fin (m + 1) → ℤ) {t : x.K}
    (ht : t ≠ 0) : Measurable (fun M : Fin (m + 1) → Fin (m + 1) → x.K => ShellFunction D W Φ s a t (Matrix.of M)) :=
  meas_loc hΦ.1 _ (fun M hM => by unfold ShellFunction; rw [if_neg (fun h => det_ne_of_inSh h hM)])
    (fun g j hj => Ft_mul_of_mem_principalCongruenceSubgroupGL D hΦ hK s a ht g j hj)

theorem Ft_uL_zero_of_ne (D : Ms x) (W : x.G (m + 1) → ℂ) (Φ : Fn x (m + 1)) (s : ℂ) {a b : Fin (m + 1) → ℤ} (t : x.K)
    (hb : b ≠ a) (v : Fin m → x.K) (k : RamanujanSelberg.KO x.v (m + 1)) :
    ShellFunction D W Φ s a t (uL (n := m + 1) v * (pw D b * k.1.val)) = 0 := by
  unfold ShellFunction; rw [if_neg]; intro h; exact hb (sh_unique (inShell_unipotent_mul D b v k) h)

end ArtinGaloisProofs.UnipotentIntegralSwap
