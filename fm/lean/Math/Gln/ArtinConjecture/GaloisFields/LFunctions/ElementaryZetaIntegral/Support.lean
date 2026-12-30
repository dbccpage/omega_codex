import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.CompanionMatrix
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.DiagonalEmbedding
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ElementaryZetaIntegral
variable {x : LF} {n : ℕ}

theorem inK_iff_cong (m : ℕ) (j : Matrix (Fin n) (Fin n) x.K) : InPrincipalCongruenceSubgroup m j ↔ SymplecticTransfer.Cong x.v m j := by
  unfold InPrincipalCongruenceSubgroup SymplecticTransfer.Cong
  have : (x.q : ℝ) ^ (-(m : ℤ)) = (SymplecticTransfer.qv x.v)⁻¹ ^ m := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]; rfl
  rw [this]

theorem exists_mem_congruence_of_inK {m : ℕ} (hm : 0 < m) {j : Matrix (Fin n) (Fin n) x.K} (hj : InPrincipalCongruenceSubgroup m j) :
    ∃ jG : x.G n, jG.val = j ∧ jG ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m := by
  obtain ⟨k, hk, e⟩ := SymplecticTransfer.Cong.exists_gl hm ((inK_iff_cong m j).1 hj)
  exact ⟨k, e, hk⟩

theorem inK_of_mem_principalCongruenceSubgroup {m : ℕ} {j : x.G n} (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m) : InPrincipalCongruenceSubgroup m j.val :=
  (inK_iff_cong m _).2 hj.1

theorem inK_mul {m : ℕ} {j j' : Matrix (Fin n) (Fin n) x.K} (hj : InPrincipalCongruenceSubgroup m j) (hj' : InPrincipalCongruenceSubgroup m j') : InPrincipalCongruenceSubgroup m (j * j') :=
  (inK_iff_cong m _).2 (((inK_iff_cong m _).1 hj).mul ((inK_iff_cong m _).1 hj'))

theorem phi_mul {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hΦ : IsElementaryFunction D f m Φ) (g j : x.G n)
    (hj : j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m) : Φ (g * j).val = Φ g.val := by
  have key : ∀ g j : x.G n, j ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m → Φ g.val ≠ 0 → Φ (g * j).val = Φ g.val := by
    intro g j hj hg
    obtain ⟨v, t, j0, ht, hj0, e⟩ := hΦ.2.2.2.2 g hg
    have e2 : (g * j).val = unip v * dg t * (j0 * j.val) := by
      rw [Units.val_mul, e, Matrix.mul_assoc]
    rw [e2, e, hΦ.2.2.2.1 v t _ ht (inK_mul hj0 (inK_of_mem_principalCongruenceSubgroup hj)), hΦ.2.2.2.1 v t _ ht hj0]
  by_cases hg : Φ g.val ≠ 0
  · exact key g j hj hg
  · rw [not_ne_iff] at hg
    by_cases hne : Φ (g * j).val = 0
    · rw [hne, hg]
    · have h2 := key (g * j) j⁻¹ (inv_mem hj) hne
      rw [mul_inv_cancel_right, hg] at h2
      exact absurd h2.symm hne

theorem diag_unip (d : Fin n → x.K) (hd : ∀ i, d i ≠ 0) (v : UnipotentIndex n → x.K) :
    diagonal d * unip v = unip (fun p => d p.1.1 * v p / d p.1.2) * diagonal d := by
  ext i j
  simp only [diagonal_mul, mul_diagonal, unip, of_apply]
  split_ifs with h1 h2
  · subst h1; simp
  · rw [div_mul_cancel₀ _ (hd j)]
  · simp

theorem whittaker_unipotent_mul₈ {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ) (v : UnipotentIndex n → x.K) (g : x.G n) :
    W (unipotentGL₂ v * g) = psiN D v * W g := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  show Λ (σ.π (unipotentGL₂ v * g) a) = psiN D v * Λ (σ.π g a)
  rw [map_mul, Module.End.mul_apply, hΛ (unipotentGL₂ v) (blockTriangular_unip v) (unip_diag v)]
  rfl

theorem psiN_ne_zero (D : Ms x) (v : UnipotentIndex n → x.K) : psiN D v ≠ 0 := by
  unfold psiN; exact Circle.coe_ne_zero _

theorem w_dec {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} {m : ℕ} (hm : 0 < m) (hW : W ∈ σ.Wh D.ψ)
    (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (g : x.G n) (v : UnipotentIndex n → x.K) (t : x.K) (ht : t ≠ 0)
    (j : Matrix (Fin n) (Fin n) x.K) (hj : InPrincipalCongruenceSubgroup m j) (e : g.val = unip v * dg t * j) :
    W g = psiN D v * W (ArtinGaloisProofs.GodementJacquetBox.dgG n (Units.mk0 t ht)) := by
  obtain ⟨jG, hjG, hmem⟩ := exists_mem_congruence_of_inK hm hj
  have eg : g = unipotentGL₂ v * ArtinGaloisProofs.GodementJacquetBox.dgG n (Units.mk0 t ht) * jG := by
    ext : 1
    rw [e, Units.val_mul, Units.val_mul, hjG, val_unipotentGL]
    rfl
  rw [eg, hinv _ jG (by rw [hjG]; exact hj), whittaker_unipotent_mul₈ hW]

def diagonalUnits (u : Fin n → x.Kˣ) : x.G n where
  val := diagonal fun i => (u i : x.K)
  inv := diagonal fun i => (((u i)⁻¹ : x.Kˣ) : x.K)
  val_inv := by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; simp
  inv_val := by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; simp

theorem diagonalUnits_inv_val (u : Fin n → x.Kˣ) : ((diagonalUnits u)⁻¹).val = diagonal fun i => (((u i)⁻¹ : x.Kˣ) : x.K) := rfl

theorem norm_eq_one_of_prod {ι : Type} (s : Finset ι) (g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ g i)
    (h1 : ∀ i ∈ s, g i ≤ 1) (hp : ∏ i ∈ s, g i = 1) (i : ι) (hi : i ∈ s) : g i = 1 := by
  have e := Finset.mul_prod_erase s g hi
  have hle : ∏ j ∈ s.erase i, g j ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj => h0 j (Finset.mem_of_mem_erase hj)) fun j hj => h1 j (Finset.mem_of_mem_erase hj)
  have hnn : 0 ≤ ∏ j ∈ s.erase i, g j := Finset.prod_nonneg fun j hj => h0 j (Finset.mem_of_mem_erase hj)
  rw [hp] at e
  have := h1 i hi
  nlinarith [h0 i hi]

theorem supp_e {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hΦ : IsElementaryFunction D f m Φ) (a : Fin n → ℤ) (kk : x.G n)
    (hk : kk ∈ RamanujanSelberg.KO x.v n) (h : Φ (diagonal (fun i => (D.ϖ ^ a i : x.Kˣ).val) * kk.val) ≠ 0) :
    ∀ i : Fin n, i.val ≠ 0 → a i = 0 := by
  set u : Fin n → x.Kˣ := fun i => D.ϖ ^ a i with hu
  set g : x.G n := diagonalUnits u * kk with hg
  obtain ⟨v, t, j, ht, hj, e⟩ := hΦ.2.2.2.2 g h
  obtain ⟨jG, hjG, hmem⟩ := exists_mem_congruence_of_inK hΦ.1 hj
  have hkK : kk ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk
  have hP : kk * jG⁻¹ ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := mul_mem hkK (inv_mem (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m hmem))
  have ePv : (kk * jG⁻¹).val = ((diagonalUnits u)⁻¹).val * unip v * dg t := by
    have e1 : kk = (diagonalUnits u)⁻¹ * g := by rw [hg, inv_mul_cancel_left]
    have e2 : jG.val * (jG⁻¹).val = 1 := jG.mul_inv
    rw [e1, Units.val_mul, Units.val_mul, e, ← hjG, Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_one,
      Matrix.mul_assoc]
  have hbt : (kk * jG⁻¹).val.BlockTriangular id := by
    rw [ePv]
    refine (BlockTriangular.mul ?_ (blockTriangular_unip v)).mul ?_
    · rw [diagonalUnits_inv_val]; exact blockTriangular_diagonal _
    · exact blockTriangular_diagonal _
  have hdiag : ∀ i, (kk * jG⁻¹).val i i = (((u i)⁻¹ : x.Kˣ) : x.K) * (if i.val = 0 then t else 1) := by
    intro i
    rw [ePv, diagonalUnits_inv_val]
    simp only [dg, mul_diagonal, diagonal_mul, unip, of_apply, if_true, mul_one]
  have hdet := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hP).2
  have hint := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hP).1
  rw [Matrix.det_of_isUpperTriangular hbt, norm_prod] at hdet
  intro i hi
  have h1 := norm_eq_one_of_prod Finset.univ (fun i => ‖(kk * jG⁻¹).val i i‖) (fun _ _ => norm_nonneg _)
    (fun i _ => hint i i) hdet i (Finset.mem_univ i)
  rw [hdiag i, if_neg hi, mul_one] at h1
  simp only [hu] at h1
  rw [← _root_.zpow_neg, Units.val_zpow_eq_zpow_val, norm_zpow] at h1
  have hp0 := ArtinGaloisProofs.GodementJacquetCases.pi_pos D
  have hp1 := ArtinGaloisProofs.GodementJacquetCases.pi_lt D
  have := zpow_right_injective₀ hp0 (ne_of_lt hp1) (h1.trans (zpow_zero _).symm)
  omega

end ArtinGaloisProofs.ElementaryZetaIntegral
