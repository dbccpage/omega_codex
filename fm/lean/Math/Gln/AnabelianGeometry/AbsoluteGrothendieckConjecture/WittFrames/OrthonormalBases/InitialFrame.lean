import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.OrthonormalBases.BestApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.OrthonormalBases.Existence

namespace AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
noncomputable section
open Matrix

variable {K : Type} [NormedField K] {h : ℕ}

theorem mulVec_norm_le [IsUltrametricDist K] {A : Matrix (Fin h) (Fin h) K} (hA : IsIntegralMatrix A)
    (v : Fin h → K) : ‖A *ᵥ v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg v) fun b _ => ?_
  rw [norm_mul]
  calc ‖A a b‖ * ‖v b‖ ≤ 1 * ‖v‖ :=
        mul_le_mul (hA a b) (norm_le_pi_norm v b) (norm_nonneg _) zero_le_one
    _ = ‖v‖ := one_mul _

theorem entry_eq (M : Matrix (Fin h) (Fin h) K) (a b : Fin h) :
    M a b = (M *ᵥ Pi.single b 1) a := by
  rw [Matrix.mulVec_single_one]; rfl

theorem norm_single_le (b : Fin h) : ‖(Pi.single b 1 : Fin h → K)‖ ≤ 1 := by
  rw [Pi.norm_single, norm_one]

theorem frameModP_of_orthonormalBasisExistence (hB : BestApproximationExistence) (hO : OrthonormalBasisExistence) : FrameModP := by
  intro K _ h G Gi m hK hm hinv hle
  have := hK.ultra
  have hinv' : ∀ j : ℕ, Gi j * G j = 1 := fun j => mul_eq_one_comm.1 (hinv j)
  have hmono : ∀ i j : ℕ, i ≤ j → ∀ x : Fin h → K, ‖Gi i *ᵥ x‖ ≤ ‖Gi j *ᵥ x‖ := by
    intro i j hij x
    have h1 : Gi i *ᵥ x = (Gi i * G j) *ᵥ (Gi j *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv j, Matrix.mul_one]
    rw [h1]
    exact mulVec_norm_le (hle i j hij).1 _
  have hup : ∀ i j : ℕ, i ≤ j → ∀ x : Fin h → K, ‖m i‖ * ‖Gi j *ᵥ x‖ ≤ ‖Gi i *ᵥ x‖ := by
    intro i j hij x
    have h1 : m i • (Gi j *ᵥ x) = (m i • (Gi j * G i)) *ᵥ (Gi i *ᵥ x) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv i, Matrix.mul_one]
    rw [← norm_smul, h1]
    exact mulVec_norm_le (hle i j hij).2 _
  have hm0 : 0 < ‖m 0‖ := norm_pos_iff.2 (hm 0)
  have hbd : ∀ (j : ℕ) (x : Fin h → K), ‖Gi j *ᵥ x‖ ≤ ‖m 0‖⁻¹ * ‖Gi 0 *ᵥ x‖ := by
    intro j x
    rw [le_inv_mul_iff₀ hm0]
    exact hup 0 j (Nat.zero_le j) x
  have hbdd : ∀ x : Fin h → K, BddAbove (Set.range fun j : ℕ => ‖Gi j *ᵥ x‖) :=
    fun x => ⟨_, by rintro _ ⟨j, rfl⟩; exact hbd j x⟩
  have hNj : ∀ (j : ℕ) (x : Fin h → K), ‖Gi j *ᵥ x‖ ≤ ⨆ k : ℕ, ‖Gi k *ᵥ x‖ :=
    fun j x => le_ciSup (hbdd x) j
  have hN : NormOn (fun x : Fin h → K => ⨆ k : ℕ, ‖Gi k *ᵥ x‖) := by
    refine ⟨fun x hx => ?_, fun x y => ?_, fun c x => ?_⟩
    · have h0 : ‖Gi 0 *ᵥ x‖ = 0 := le_antisymm ((hNj 0 x).trans hx.le) (norm_nonneg _)
      have h1 : Gi 0 *ᵥ x = 0 := norm_eq_zero.1 h0
      calc x = (G 0 * Gi 0) *ᵥ x := by rw [hinv 0, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    · refine ciSup_le fun j => ?_
      rw [Matrix.mulVec_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hNj j x) (hNj j y))
    · show (⨆ k : ℕ, ‖Gi k *ᵥ (c • x)‖) = ‖c‖ * ⨆ k : ℕ, ‖Gi k *ᵥ x‖
      rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
      congr 1
      funext k
      rw [Matrix.mulVec_smul, norm_smul]
  obtain ⟨f, hf⟩ := hO K K (RingHom.id K) h _ hN (by
    intro l e w he hw
    simp only [RingHom.id_apply] at he hw ⊢
    obtain ⟨y, hy⟩ := hB K h l _ e w hK.sph hN he
    have hne : w - ∑ a, y a • e a ≠ 0 := fun h0 => hw y (sub_eq_zero.1 h0)
    obtain ⟨ρ, hρ⟩ := hK.full _ (normOn_pos hN hne)
    exact ⟨y, ρ, hρ.symm, fun y' => by rw [hρ]; exact hy y'⟩)
  have hfm : f.map (RingHom.id K) = f := by ext; rfl
  have hf' : ∀ x : Fin h → K, (⨆ k : ℕ, ‖Gi k *ᵥ (f *ᵥ x)‖) = ‖x‖ := by
    intro x; have h1 := hf x; rwa [hfm] at h1
  have hinj : Function.Injective f.mulVec := by
    intro x x' hxx
    have h1 : f *ᵥ (x - x') = 0 := by rw [Matrix.mulVec_sub, hxx, sub_self]
    have h2 := hf' (x - x')
    rw [h1] at h2
    have h3 : (⨆ k : ℕ, ‖Gi k *ᵥ (0 : Fin h → K)‖) = 0 := normOn_zero hN
    rw [h3] at h2
    exact sub_eq_zero.1 (norm_eq_zero.1 h2.symm)
  have hunit : IsUnit f := Matrix.mulVec_injective_iff_isUnit.1 hinj
  have hffi : f * f⁻¹ = 1 := Matrix.mul_nonsing_inv f ((Matrix.isUnit_iff_isUnit_det f).1 hunit)
  refine ⟨f, f⁻¹, hffi, fun j => ⟨fun a b => ?_, fun a b => ?_⟩⟩
  · rw [entry_eq (Gi j * f) a b]
    refine (norm_le_pi_norm _ a).trans ?_
    rw [← Matrix.mulVec_mulVec]
    exact ((hNj j _).trans (hf' _).le).trans (norm_single_le b)
  · have hmj : ‖m j‖ ≤ 1 := by
      have h1 := (hle j j le_rfl).2 a a
      rwa [hinv' j, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    have hmj0 : 0 < ‖m j‖ := norm_pos_iff.2 (hm j)
    have hz1 : ‖Gi j *ᵥ (G j *ᵥ Pi.single b 1)‖ ≤ 1 := by
      rw [Matrix.mulVec_mulVec, hinv' j, Matrix.one_mulVec]; exact norm_single_le b
    have hNz : (⨆ k : ℕ, ‖Gi k *ᵥ (G j *ᵥ Pi.single b 1)‖) ≤ ‖m j‖⁻¹ := by
      refine ciSup_le fun k => ?_
      rcases le_total k j with hkj | hjk
      · exact ((hmono k j hkj _).trans hz1).trans ((one_le_inv₀ hmj0).2 hmj)
      · have h2 := (hup j k hjk _).trans hz1
        rw [← one_div, le_div_iff₀ hmj0, mul_comm]
        exact h2
    have hfz : ‖f⁻¹ *ᵥ (G j *ᵥ Pi.single b 1)‖ ≤ ‖m j‖⁻¹ := by
      have h1 := hf' (f⁻¹ *ᵥ (G j *ᵥ Pi.single b 1))
      rw [Matrix.mulVec_mulVec (G j *ᵥ Pi.single b 1) f f⁻¹, hffi, Matrix.one_mulVec] at h1
      rw [← h1]; exact hNz
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, entry_eq (f⁻¹ * G j) a b, ← Matrix.mulVec_mulVec]
    calc ‖m j‖ * ‖(f⁻¹ *ᵥ (G j *ᵥ Pi.single b 1)) a‖ ≤ ‖m j‖ * ‖m j‖⁻¹ :=
          mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ a).trans hfz) hmj0.le
      _ = 1 := mul_inv_cancel₀ hmj0.ne'

theorem frameModP_holds : FrameModP := frameModP_of_orthonormalBasisExistence on_best orthonormalBasisExistence_holds

end
end AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
