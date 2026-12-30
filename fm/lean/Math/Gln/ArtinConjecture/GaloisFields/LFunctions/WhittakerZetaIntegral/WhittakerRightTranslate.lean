import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerZetaIntegral.WeylElementDiagonal
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.Projection
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.LevelSubgroup
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerZetaUnfolding
variable {x : LF} {n : ℕ}

theorem norm_mul_entry_le₂ (P X : Matrix (Fin n) (Fin n) x.K) {p e : ℝ} (hp0 : 0 ≤ p) (he0 : 0 ≤ e)
    (hP : ∀ i j, ‖P i j‖ ≤ p) (hX : ∀ i j, ‖X i j‖ ≤ e) : ∀ i j, ‖(P * X) i j‖ ≤ p * e := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hp0 he0) fun c _ => ?_
  rw [norm_mul]; exact mul_le_mul (hP i c) (hX c j) (norm_nonneg _) hp0

theorem norm_mul_entry_le_right (X Q : Matrix (Fin n) (Fin n) x.K) {e r : ℝ} (he0 : 0 ≤ e) (hr0 : 0 ≤ r)
    (hX : ∀ i j, ‖X i j‖ ≤ e) (hQ : ∀ i j, ‖Q i j‖ ≤ r) : ∀ i j, ‖(X * Q) i j‖ ≤ e * r := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg he0 hr0) fun c _ => ?_
  rw [norm_mul]; exact mul_le_mul (hX i c) (hQ c j) (norm_nonneg _) he0

def EntryNormSum₃ (M : Matrix (Fin n) (Fin n) x.K) : ℝ := ∑ i, ∑ j, ‖M i j‖

theorem matrixNorm_nonneg₄ (M : Matrix (Fin n) (Fin n) x.K) : 0 ≤ EntryNormSum₃ M :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _

theorem norm_entry_le_matrixNorm₄ (M : Matrix (Fin n) (Fin n) x.K) (i j : Fin n) : ‖M i j‖ ≤ EntryNormSum₃ M := by
  unfold EntryNormSum₃
  calc ‖M i j‖ ≤ ∑ j', ‖M i j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖M i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖M i' j'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖M i' j'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem q_gt_one : (1 : ℝ) < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ x.v

theorem conj_mem_congruenceSubgroup₃ {m M1 c : ℕ} (hm : M1 + c ≤ m) (a k j : x.G n) (hk : k ∈ RamanujanSelberg.KO x.v n)
    (hc : EntryNormSum₃ (a⁻¹).val * EntryNormSum₃ a.val ≤ (x.q : ℝ) ^ c) (hj : InPrincipalCongruenceSubgroup m j.val) :
    InPrincipalCongruenceSubgroup M1 ((a * k)⁻¹ * j * (a * k)).val := by
  have hq := q_gt_one (x := x)
  have hq0 : (0 : ℝ) < x.q := by linarith
  have e1 : ((a * k)⁻¹ * j * (a * k)).val - 1 =
      (k⁻¹).val * ((a⁻¹).val * (j.val - 1) * a.val) * k.val := by
    have h1 : (a⁻¹).val * a.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 : (k⁻¹).val * k.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1' : (a⁻¹).val * (a.val * k.val) = k.val := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    have e0 : ((a * k)⁻¹ * j * (a * k)).val = (k⁻¹).val * ((a⁻¹).val * (j.val * (a.val * k.val))) := by
      simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [e0]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, h1', h2]
  intro i' j'
  rw [e1]
  have hk1 : ∀ i1 j1, ‖k.val i1 j1‖ ≤ 1 := ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.norm_le_of_mem_maximalCompact₂ hk
  have hk2 : ∀ i1 j1, ‖(k⁻¹).val i1 j1‖ ≤ 1 := ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.norm_le_of_mem_maximalCompact₂ (inv_mem hk)
  have hJ : ∀ i1 j1, ‖(j.val - 1) i1 j1‖ ≤ (x.q : ℝ) ^ (-(m : ℤ)) := hj
  have hz : (0 : ℝ) ≤ (x.q : ℝ) ^ (-(m : ℤ)) := zpow_nonneg hq0.le _
  have s1 := norm_mul_entry_le₂ _ _ (matrixNorm_nonneg₄ _) hz (norm_entry_le_matrixNorm₄ (a⁻¹).val) hJ
  have s2 := norm_mul_entry_le_right _ _ (mul_nonneg (matrixNorm_nonneg₄ _) hz) (matrixNorm_nonneg₄ _) s1 (norm_entry_le_matrixNorm₄ a.val)
  have s3 := norm_mul_entry_le₂ _ _ zero_le_one (mul_nonneg (mul_nonneg (matrixNorm_nonneg₄ _) hz) (matrixNorm_nonneg₄ _)) hk2 s2
  have s4 := norm_mul_entry_le_right _ _ (mul_nonneg zero_le_one (mul_nonneg (mul_nonneg (matrixNorm_nonneg₄ _) hz) (matrixNorm_nonneg₄ _)))
    zero_le_one s3 hk1 i' j'
  refine s4.trans ?_
  have : 1 * (EntryNormSum₃ (a⁻¹).val * (x.q : ℝ) ^ (-(m : ℤ)) * EntryNormSum₃ a.val) * 1 =
      (EntryNormSum₃ (a⁻¹).val * EntryNormSum₃ a.val) * (x.q : ℝ) ^ (-(m : ℤ)) := by ring
  rw [this]
  calc (EntryNormSum₃ (a⁻¹).val * EntryNormSum₃ a.val) * (x.q : ℝ) ^ (-(m : ℤ)) ≤ (x.q : ℝ) ^ c * (x.q : ℝ) ^ (-(m : ℤ)) :=
        mul_le_mul_of_nonneg_right hc hz
    _ = (x.q : ℝ) ^ ((c : ℤ) - m) := by
        rw [← zpow_natCast, ← zpow_add₀ hq0.ne']; ring_nf
    _ ≤ (x.q : ℝ) ^ (-(M1 : ℤ)) := zpow_le_zpow_right₀ hq.le (by omega)

theorem exists_c (a : x.G n) : ∃ c : ℕ, EntryNormSum₃ (a⁻¹).val * EntryNormSum₃ a.val ≤ (x.q : ℝ) ^ c :=
  pow_unbounded_of_one_lt _ q_gt_one |>.imp fun _ h => h.le

theorem level {σ : Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) (A : Finset (x.G n)) :
    ∃ m₁ : ℕ, 0 < m₁ ∧ ∀ m, m₁ ≤ m → ∀ a ∈ A, ∀ k ∈ RamanujanSelberg.KO x.v n, ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val →
      W (g * j * (a * k)) = W (g * (a * k)) := by
  obtain ⟨Λ, v0, -, rfl⟩ := hW
  obtain ⟨M0, hM0⟩ := ArtinGaloisProofs.f41.exists_fix (σ := σ) v0
  choose c hc using fun a : x.G n => exists_c a
  refine ⟨M0 + 1 + A.sup c, by omega, fun m hm a ha k hk g j hj => ?_⟩
  have hca : c a ≤ A.sup c := Finset.le_sup ha
  have hI := conj_mem_congruenceSubgroup₃ (M1 := M0 + 1) (c := c a) (by omega) a k j hk (hc a) hj
  obtain ⟨jG, hjG, hmem⟩ := ArtinGaloisProofs.ElementaryZetaIntegral.exists_mem_congruence_of_inK (by omega) hI
  have e : jG = (a * k)⁻¹ * j * (a * k) := Units.ext hjG
  have hfix := hM0 (M0 + 1) (by omega) jG hmem
  show Λ (σ.π (g * j * (a * k)) v0) = Λ (σ.π (g * (a * k)) v0)
  have e2 : g * j * (a * k) = g * (a * k) * jG := by rw [e]; group
  rw [e2, map_mul, Module.End.mul_apply, hfix]

theorem whittaker_right_translate_mem {σ : Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) (h : x.G n) :
    (fun g => W (g * h)) ∈ σ.Wh ψ := by
  obtain ⟨Λ, v0, hΛ, rfl⟩ := hW
  refine ⟨Λ, σ.π h v0, hΛ, ?_⟩
  funext g
  show Λ (σ.π (g * h) v0) = Λ (σ.π g (σ.π h v0))
  rw [map_mul, Module.End.mul_apply]

end ArtinGaloisProofs.WhittakerZetaUnfolding
