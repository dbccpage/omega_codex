import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.Support
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ElementaryZetaIntegral
variable {x : LF} {n : ℕ}
open ArtinGaloisProofs.GodementJacquetBox (dgG dgH firstDiagonalHom_apply)

theorem firstDiagonalGL_val_eq (w : x.Kˣ) : (dgG n w).val = dg (n := n) (w : x.K) := rfl

theorem exists_firstDiagonalGL_mul_decomposition (w : x.Kˣ) (g : x.G n) (v : UnipotentIndex n → x.K) (t : x.K) (j : Matrix (Fin n) (Fin n) x.K)
    (e : g.val = unip v * dg t * j) :
    ∃ v' : UnipotentIndex n → x.K, (dgG n w * g).val = unip v' * dg ((w : x.K) * t) * j := by
  set d : Fin n → x.K := fun i => if i.val = 0 then (w : x.K) else 1 with hd
  have hd0 : ∀ i, d i ≠ 0 := fun i => by simp only [hd]; split_ifs <;> simp
  refine ⟨fun p => d p.1.1 * v p / d p.1.2, ?_⟩
  have e1 : (dgG n w).val = diagonal d := rfl
  rw [Units.val_mul, e1, e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, diag_unip d hd0 v, Matrix.mul_assoc (unip _)]
  congr 2
  simp only [dg, diagonal_mul_diagonal, hd]
  congr 1; funext i; split_ifs <;> simp

theorem det_firstDiagonal₂ (hn : 1 ≤ n) (t : x.K) : (dg (n := n) t).det = t := by
  rw [dg, det_diagonal, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
  · simp

theorem whittaker_mul_schwartz_on_doubleCoset {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n}
    (hW : W ∈ σ.Wh D.ψ) (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (hΦ : IsElementaryFunction D f m Φ)
    (g : x.G n) (v : UnipotentIndex n → x.K) (t : x.K) (ht : t ≠ 0) (j : Matrix (Fin n) (Fin n) x.K) (hj : InPrincipalCongruenceSubgroup m j)
    (e : g.val = unip v * dg t * j) :
    W g * Φ g.val = f t * W (dgG n (Units.mk0 t ht)) := by
  rw [w_dec hΦ.1 hW hinv g v t ht j hj e, e, hΦ.2.2.2.1 v t j ht hj]
  field_simp [psiN_ne_zero D v]

instance koN_cs : CompactSpace (RamanujanSelberg.KO x.v n) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ n)
instance koN_borel : BorelSpace (RamanujanSelberg.KO x.v n) := ⟨rfl⟩
instance measurableMulIntegralGL : MeasurableMul (RamanujanSelberg.KO x.v n) :=
  ⟨fun _ => (continuous_const.mul continuous_id).measurable, fun _ => (continuous_id.mul continuous_const).measurable⟩

def UnipotentDiagonalCongruenceSet (m : ℕ) : Set (RamanujanSelberg.KO x.v n) := {k | ∃ v t j, InPrincipalCongruenceSubgroup m j ∧ k.1.val = unip (n := n) v * dg t * j}

theorem cst_eq (D : Ms x) (m : ℕ) :
    cst D n m = (((D.dk n (UnipotentDiagonalCongruenceSet m)).toReal / (D.dk 1 Set.univ).toReal : ℝ) : ℂ) := rfl

theorem Sset_mul_of_mem {m : ℕ} {k : RamanujanSelberg.KO x.v n} (hk : k ∈ UnipotentDiagonalCongruenceSet (n := n) m) (j' : RamanujanSelberg.KO x.v n)
    (hj' : j'.1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m) : k * j' ∈ UnipotentDiagonalCongruenceSet m := by
  obtain ⟨v, t, j, hj, e⟩ := hk
  refine ⟨v, t, j * j'.1.val, inK_mul hj (inK_of_mem_principalCongruenceSubgroup hj'), ?_⟩
  show (k.1 * j'.1).val = _
  rw [Units.val_mul, e, Matrix.mul_assoc]

theorem nbhd_open (m : ℕ) (k : RamanujanSelberg.KO x.v n) :
    IsOpen {k' : RamanujanSelberg.KO x.v n | (k⁻¹ * k').1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m} :=
  (SymplecticTransfer.principalCongruenceSubgroupGL_open m).preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id))

theorem isOpen_Sset (m : ℕ) : IsOpen (UnipotentDiagonalCongruenceSet (x := x) (n := n) m) := by
  rw [isOpen_iff_forall_mem_open]
  intro k hk
  refine ⟨_, fun k' hk' => ?_, nbhd_open m k, by simp [one_mem]⟩
  have := Sset_mul_of_mem hk (k⁻¹ * k') hk'
  rwa [mul_inv_cancel_left] at this

theorem cont_of_inv {m : ℕ} (F : RamanujanSelberg.KO x.v n → ℂ) (hF : ∀ k j : RamanujanSelberg.KO x.v n, j.1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m → F (k * j) = F k) :
    Continuous F := by
  refine continuous_iff_continuousAt.2 fun k => ?_
  refine (continuousAt_const (y := F k)).congr ?_
  refine Filter.eventually_of_mem ((nbhd_open m k).mem_nhds (by simp [one_mem])) fun k' hk' => ?_
  have := hF k (k⁻¹ * k') hk'
  rw [mul_inv_cancel_left] at this
  exact this.symm

theorem firstDiagonalGL_mem_integralGL (u : x.Kˣ) (hu : ‖(u : x.K)‖ = 1) : dgG n u ∈ RamanujanSelberg.KO x.v n := by
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
  · show ‖(diagonal fun i : Fin n => if i.val = 0 then (u : x.K) else 1) i j‖ ≤ 1
    rw [diagonal_apply]; split_ifs <;> simp [hu]
  · show ‖(diagonal fun i : Fin n => if i.val = 0 then (u : x.K) else 1).det‖ = 1
    rw [det_diagonal, norm_prod]
    exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp [hu]

theorem exists_integralGL_one_det_eq (u : x.Kˣ) (hu : ‖(u : x.K)‖ = 1) :
    ∃ τ : RamanujanSelberg.KO x.v 1, GeneralLinearGroup.det τ.1 = u := by
  refine ⟨⟨GeneralLinearGroup.scalar (Fin 1) u, ?_⟩, ?_⟩
  · rw [ArtinGaloisProofs.GodementJacquetCases.mem_integralGL_one_iff]; simpa using hu
  · ext; simp

theorem norm_t {m : ℕ} (hm : 0 < m) (hn : 1 ≤ n) (kk : RamanujanSelberg.KO x.v n) (v : UnipotentIndex n → x.K) (t : x.K)
    (j : Matrix (Fin n) (Fin n) x.K) (hj : InPrincipalCongruenceSubgroup m j) (e : kk.1.val = unip v * dg t * j) : ‖t‖ = 1 := by
  obtain ⟨jG, hjG, hmem⟩ := exists_mem_congruence_of_inK hm hj
  have h1 : ‖kk.1.val.det‖ = 1 := by
    have : kk.1 ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact kk.2
    exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 this).2
  have h2 : ‖jG.val.det‖ = 1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m hmem)).2
  rw [e, det_mul, det_mul, det_unip, det_firstDiagonal₂ hn, one_mul, norm_mul, ← hjG, h2, mul_one] at h1
  exact h1

theorem avg {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hn : 2 ≤ n)
    (hW : W ∈ σ.Wh D.ψ) (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (hΦ : IsElementaryFunction D f m Φ) (c : x.Kˣ) :
    ∫ kk : RamanujanSelberg.KO x.v n, W (dgG n c * kk.1) * Φ (dgG n c * kk.1).val ∂D.dk n =
      cst D n m * ∫ k1 : RamanujanSelberg.KO x.v 1, f ((c * GeneralLinearGroup.det k1.1 : x.Kˣ) : x.K) *
        W (dgG n (c * GeneralLinearGroup.det k1.1)) ∂D.dk 1 := by
  have := D.haarK n
  have := D.haarK 1
  set Ψ : RamanujanSelberg.KO x.v n → ℂ := fun kk => W (dgG n c * kk.1) * Φ (dgG n c * kk.1).val with hΨ
  set Hh : x.Kˣ → ℂ := fun w => f ((c * w : x.Kˣ) : x.K) * W (dgG n (c * w)) with hHh
  set C := ∫ k1 : RamanujanSelberg.KO x.v 1, Hh (GeneralLinearGroup.det k1.1) ∂D.dk 1 with hC
  have hιm : ∀ k1 : RamanujanSelberg.KO x.v 1, dgG n (GeneralLinearGroup.det k1.1) ∈ RamanujanSelberg.KO x.v n :=
    fun k1 => firstDiagonalGL_mem_integralGL _ (ArtinGaloisProofs.GodementJacquetBox.norm_det_integralGL_one k1)
  let ι : RamanujanSelberg.KO x.v 1 → RamanujanSelberg.KO x.v n := fun k1 => ⟨_, hιm k1⟩
  have hιc : Continuous ι :=
    Continuous.subtype_mk ((ArtinGaloisProofs.GodementJacquetBox.iota_cont n).comp continuous_subtype_val) _
  have hΨc : Continuous Ψ := cont_of_inv (m := m) Ψ fun k j hj => by
    simp only [hΨ, Subgroup.coe_mul]
    rw [← mul_assoc, hinv _ _ (inK_of_mem_principalCongruenceSubgroup hj), phi_mul hΦ _ _ hj]
  have hmul : ∀ (k1 : RamanujanSelberg.KO x.v 1) (kk : RamanujanSelberg.KO x.v n), Ψ (ι k1 * kk) =
      W (dgG n (c * GeneralLinearGroup.det k1.1) * kk.1) * Φ (dgG n (c * GeneralLinearGroup.det k1.1) * kk.1).val := by
    intro k1 kk
    have e : dgG n c * (ι k1 * kk).1 = dgG n (c * GeneralLinearGroup.det k1.1) * kk.1 := by
      show dgG n c * (dgG n (GeneralLinearGroup.det k1.1) * kk.1) = _
      rw [← mul_assoc, ← firstDiagonalHom_apply, ← firstDiagonalHom_apply, ← map_mul, firstDiagonalHom_apply]
    simp only [hΨ, e]
  have hin : ∀ kk : RamanujanSelberg.KO x.v n, ∫ k1, Ψ (ι k1 * kk) ∂D.dk 1 = (UnipotentDiagonalCongruenceSet m).indicator (fun _ => C) kk := by
    intro kk
    by_cases hk : kk ∈ UnipotentDiagonalCongruenceSet (n := n) m
    · rw [Set.indicator_of_mem hk]
      obtain ⟨v, t, j, hj, e⟩ := hk
      have ht1 : ‖t‖ = 1 := norm_t hΦ.1 (by omega) kk v t j hj e
      have ht : t ≠ 0 := by intro h; rw [h, norm_zero] at ht1; exact zero_ne_one ht1
      obtain ⟨τ, hτ⟩ := exists_integralGL_one_det_eq (Units.mk0 t ht) ht1
      have hp : ∀ k1 : RamanujanSelberg.KO x.v 1, Ψ (ι k1 * kk) = Hh (GeneralLinearGroup.det (τ * k1).1) := by
        intro k1
        rw [hmul]
        obtain ⟨v', e'⟩ := exists_firstDiagonalGL_mul_decomposition (c * GeneralLinearGroup.det k1.1) kk.1 v t j e
        have ht' : ((c * GeneralLinearGroup.det k1.1 : x.Kˣ) : x.K) * t ≠ 0 := mul_ne_zero (Units.ne_zero _) ht
        rw [whittaker_mul_schwartz_on_doubleCoset hW hinv hΦ _ v' _ ht' j hj e']
        have eu : Units.mk0 (((c * GeneralLinearGroup.det k1.1 : x.Kˣ) : x.K) * t) ht' =
            c * GeneralLinearGroup.det (τ * k1).1 := by
          ext
          simp only [Units.val_mk0, Subgroup.coe_mul, map_mul, hτ, Units.val_mul]
          ring_nf
        rw [eu, hHh]
        simp only
        rw [← eu]
        simp
      simp only [hp]
      exact integral_mul_left_eq_self (fun k1 : RamanujanSelberg.KO x.v 1 => Hh (GeneralLinearGroup.det k1.1)) τ
    · rw [Set.indicator_of_notMem hk]
      have h0 : ∀ k1, Ψ (ι k1 * kk) = 0 := by
        intro k1
        rw [hmul]
        by_contra hne
        apply hk
        set w := c * GeneralLinearGroup.det k1.1
        have hΦne : Φ (dgG n w * kk.1).val ≠ 0 := right_ne_zero_of_mul hne
        obtain ⟨v, t, j, ht, hj, e⟩ := hΦ.2.2.2.2 _ hΦne
        have e2 : kk.1 = dgG n w⁻¹ * (dgG n w * kk.1) := by
          rw [← mul_assoc, ← firstDiagonalHom_apply, ← firstDiagonalHom_apply, ← map_mul, inv_mul_cancel, map_one, one_mul]
        obtain ⟨v', e'⟩ := exists_firstDiagonalGL_mul_decomposition w⁻¹ _ v t j e
        exact ⟨v', _, j, hj, by rw [e2]; exact e'⟩
      simp [h0]
  have hcu : Continuous (Function.uncurry fun (kk : RamanujanSelberg.KO x.v n) (k1 : RamanujanSelberg.KO x.v 1) => Ψ (ι k1 * kk)) :=
    hΨc.comp ((hιc.comp continuous_snd).mul continuous_fst)
  have hswap := integral_integral_swap_of_hasCompactSupport hcu
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _))
    (μ := D.dk n) (ν := D.dk 1)
  simp only [hin, integral_mul_left_eq_self Ψ] at hswap
  rw [integral_indicator_const _ (isOpen_Sset m).measurableSet, integral_const] at hswap
  have hfin : D.dk 1 Set.univ ≠ ⊤ := (isCompact_univ.measure_lt_top).ne
  have hpos : D.dk 1 Set.univ ≠ 0 := (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
  have hr : (D.dk 1).real Set.univ ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩
  rw [cst_eq]
  simp only [Complex.real_smul, measureReal_def] at hswap hr
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hr), hswap]
  ring

end ArtinGaloisProofs.ElementaryZetaIntegral
