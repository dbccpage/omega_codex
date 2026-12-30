import Gln.ArtinConjecture.GaloisFields.LFunctions.NonsplitZetaConvergence.BoxMeasure
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.ProperSection
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_conv
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

open ArtinGaloisProofs.InertUnramifiedVector (X X_inv deltaUnitriangular_apply det_deltaUnitriangular σσ σe σδ two_δ_ne cont_cAt cAt)
open ArtinGaloisProofs.WhittakerOfAverage (rec' rec_X cont_rec continuous_unipotentSection₃ cAt_two)
open ArtinGaloisProofs.TestFunctionAverage (act_mul)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r : ℕ}

theorem cont_bar : Continuous fun s : Matrix (Fin n) (Fin n) Q.x.K => Q.entrywiseConjugate s := continuous_id.matrix_map Q.cont

theorem test_eq {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    {s : Matrix (Fin n) (Fin n) Q.x.K} (hs : Q.InLocalSymmetricSpace s) :
    ∀ᶠ s' in 𝓝 s, Q.InLocalSymmetricSpace s' → Φ s' = Φ s := by
  obtain ⟨-, ⟨V, hV, hinv⟩, -, -⟩ := hΦ
  have h2 : (2 : Q.x.K) ≠ 0 := two_ne_zero
  let g : Matrix (Fin n) (Fin n) Q.x.K → Matrix (Fin n) (Fin n) Q.x.K := fun s' => (2 : Q.x.K)⁻¹ • (1 + s * Q.entrywiseConjugate s')
  have hg : Continuous g :=
    (continuous_const.add (continuous_const.matrix_mul (cont_bar Q))).const_smul (2 : Q.x.K)⁻¹
  have h1 : g s = 1 := by
    show (2 : Q.x.K)⁻¹ • (1 + s * Q.entrywiseConjugate s) = 1
    rw [show s * Q.entrywiseConjugate s = 1 from hs, ← two_smul Q.x.K (1 : Matrix (Fin n) (Fin n) Q.x.K), smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  have hev : ∀ᶠ s' in 𝓝 s, g s' ∈ V ∩ {M | M.det ≠ 0} := hg.continuousAt.preimage_mem_nhds (by
    rw [h1]
    exact inter_mem hV ((isOpen_ne_fun continuous_id.matrix_det continuous_const).mem_nhds (by simp)))
  filter_upwards [hev] with s' ⟨hgV, hd⟩ hs'
  have hs2 : Q.entrywiseConjugate s' * s' = 1 := mul_eq_one_comm.1 hs'
  have hσ : Q.σ (2 : Q.x.K)⁻¹ = (2 : Q.x.K)⁻¹ := by rw [map_inv₀, map_ofNat]
  have hbar : Q.entrywiseConjugate (g s') = (2 : Q.x.K)⁻¹ • (1 + Q.entrywiseConjugate s * s') := by
    rw [show Q.entrywiseConjugate (g s') = Q.σ.toRingHom.mapMatrix (g s') from rfl]
    simp only [g]
    rw [show ((2 : Q.x.K)⁻¹ • (1 + s * Q.entrywiseConjugate s')) = Matrix.scalar (Fin n) (2 : Q.x.K)⁻¹ * (1 + s * Q.entrywiseConjugate s') by
      simp [Matrix.smul_eq_diagonal_mul, mul_add]]
    rw [map_mul, map_add, map_one, map_mul]
    simp [Matrix.smul_eq_diagonal_mul, QL.entrywiseConjugate, RingHom.mapMatrix_apply, Matrix.map_map, Function.comp_def, σσ Q, hσ, mul_add]
  have e : s * Q.entrywiseConjugate (g s') = g s' * s' := by
    rw [hbar, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, show s * Q.entrywiseConjugate s = 1 from hs,
      Matrix.one_mul]
    simp only [g]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hs2, Matrix.mul_one, add_comm]
  rw [← hinv s _ hgV]
  congr 1
  rw [QL.act, Matrix.mul_assoc, e, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hd)]

theorem test_bdd {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, ‖Φ s‖ ≤ M := by
  have hS : IsClosed {s : Matrix (Fin n) (Fin n) Q.x.K | Q.InLocalSymmetricSpace s} :=
    isClosed_eq (continuous_id.matrix_mul (cont_bar Q)) continuous_const
  obtain ⟨t, -, ht⟩ := (hΦ.2.2.1.isCompact.inter_right hS).elim_nhds_subcover
    (fun s => {s' | Q.InLocalSymmetricSpace s' → Φ s' = Φ s}) fun s hs => test_eq Q hΦ hs.2
  refine ⟨∑ s ∈ t, ‖Φ s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun s => ?_⟩
  by_cases h : Φ s = 0
  · rw [h, norm_zero]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · have hs : Q.InLocalSymmetricSpace s := by_contra fun h' => h (hΦ.1 s h')
    obtain ⟨s₀, hs₀, e⟩ := Set.mem_iUnion₂.1 (ht ⟨subset_tsupport _ h, hs⟩)
    rw [e hs]
    exact Finset.single_le_sum (f := fun s => ‖Φ s‖) (fun _ _ => norm_nonneg _) hs₀

def eN (h : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))

variable {h : r ≤ n}

theorem val_eN_inl (i : Fin r) : (eN h (.inl i)).val = i.val := rfl
theorem val_eN_inr (i : Fin (n - r)) : (eN h (.inr i)).val = r + i.val := rfl

theorem le_val_eN_inr (i : Fin (n - r)) : r ≤ (eN h (.inr i)).val := by rw [val_eN_inr]; omega
theorem not_le_val_eN_inl (i : Fin r) : ¬ r ≤ (eN h (.inl i)).val := by rw [val_eN_inl]; omega

theorem submatrix_sX_eq_fromBlocks₂ (X : Fin (n - r) → Fin r → Q.y.K) : (Q.sX n r X).submatrix (eN h) (eN h) =
    Matrix.fromBlocks 1 0 ((2 * Q.δv) • Q.up (Matrix.of X)) 1 := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, QL.sX, Matrix.of_apply, (eN h).injective.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, Matrix.one_apply, Matrix.zero_apply]
  · rw [dif_neg fun hh => not_le_val_eN_inl i hh.1]
  · rw [dif_neg fun hh => not_le_val_eN_inl i hh.1]
  · rw [dif_pos ⟨le_val_eN_inr i, by rw [val_eN_inl]; exact j.isLt⟩, Matrix.smul_apply, smul_eq_mul]
    simp only [QL.up, Matrix.map_apply, Matrix.of_apply, val_eN_inl, val_eN_inr, Nat.add_sub_cancel_left]
  · rw [dif_neg fun hh => absurd hh.2 (not_lt.2 (le_val_eN_inr j))]

theorem submatrix_lrU_eq_fromBlocks (b : Tri (n - r) → Q.y.K) : (Q.lrU n r b).submatrix (eN h) (eN h) =
    Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) Q.x.K) 0 0 (Q.unipotentQuotientRepresentative b) := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, QL.lrU, Matrix.of_apply, (eN h).injective.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, Matrix.one_apply, Matrix.zero_apply]
  · rw [dif_neg fun hh => not_le_val_eN_inl i hh.1]
  · rw [dif_neg fun hh => not_le_val_eN_inl i hh.1]
  · rw [dif_neg fun hh => not_le_val_eN_inl j hh.2.1]
  · rw [deltaUnitriangular_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij]
    rw [if_neg hij, if_neg hij]
    by_cases hlt : i < j
    · rw [dif_pos hlt, dif_pos ⟨le_val_eN_inr i, le_val_eN_inr j, by rw [val_eN_inr, val_eN_inr]; exact Nat.add_lt_add_left hlt r⟩]
      simp only [val_eN_inr, Nat.add_sub_cancel_left]
    · rw [dif_neg hlt, dif_neg fun hh => hlt (by have := hh.2.2; rw [val_eN_inr, val_eN_inr] at this; exact Nat.lt_of_add_lt_add_left this)]

theorem submatrix_ul_eq_fromBlocks (a : Matrix (Fin r) (Fin r) Q.x.K) : (Q.ul n a).submatrix (eN h) (eN h) =
    Matrix.fromBlocks a 0 0 1 := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, QL.ul, Matrix.of_apply, (eN h).injective.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, Matrix.one_apply, Matrix.zero_apply]
  · rw [dif_pos ⟨by rw [val_eN_inl]; exact i.isLt, by rw [val_eN_inl]; exact j.isLt⟩]
    simp only [val_eN_inl]
  · rw [dif_neg fun hh => absurd hh.2 (not_lt.2 (le_val_eN_inr j))]
  · rw [dif_neg fun hh => absurd hh.1 (not_lt.2 (le_val_eN_inr i))]
  · rw [dif_neg fun hh => absurd hh.1 (not_lt.2 (le_val_eN_inr i))]

def pt (n : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) (b : Tri (n - r) → Q.y.K) (a : Matrix (Fin r) (Fin r) Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K := Q.act (Q.sX n r X) (Q.lrU n r b * Q.ul n a)

theorem sub_pt (X : Fin (n - r) → Fin r → Q.y.K) (b : Tri (n - r) → Q.y.K) (a : Matrix (Fin r) (Fin r) Q.x.K)
    (ha : a.det ≠ 0) : (pt Q n X b a).submatrix (eN h) (eN h) =
      Matrix.fromBlocks (a⁻¹ * Q.entrywiseConjugate a) 0 ((Q.unipotentQuotientRepresentative b)⁻¹ * ((2 * Q.δv) • Q.up (Matrix.of X)) * Q.entrywiseConjugate a)
        (ArtinGaloisProofs.InertUnramifiedVector.X Q b) := by
  have hM : (Q.lrU n r b * Q.ul n a).submatrix (eN h) (eN h) = Matrix.fromBlocks a 0 0 (Q.unipotentQuotientRepresentative b) := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (eN h) _, submatrix_lrU_eq_fromBlocks, submatrix_ul_eq_fromBlocks, Matrix.fromBlocks_multiply]
    simp
  have hi : (Matrix.fromBlocks a 0 0 (Q.unipotentQuotientRepresentative b))⁻¹ = Matrix.fromBlocks a⁻¹ 0 0 (Q.unipotentQuotientRepresentative b)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ha),
      Matrix.mul_nonsing_inv _ (by rw [det_deltaUnitriangular]; exact isUnit_one)]
    simp
  rw [pt, QL.act, ← Matrix.submatrix_mul_equiv _ _ _ (eN h) _, ← Matrix.submatrix_mul_equiv _ _ _ (eN h) _,
    ← Matrix.inv_submatrix_equiv, QL.entrywiseConjugate, Matrix.submatrix_map, hM, submatrix_sX_eq_fromBlocks₂, hi, Matrix.fromBlocks_map,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, X_inv]
  simp [QL.entrywiseConjugate, Matrix.map_zero]

theorem bar_mul {l p q : ℕ} (A : Matrix (Fin l) (Fin p) Q.x.K) (B : Matrix (Fin p) (Fin q) Q.x.K) :
    Q.entrywiseConjugate (A * B) = Q.entrywiseConjugate A * Q.entrywiseConjugate B := Matrix.map_mul

theorem bar_up {l p : ℕ} (M : Matrix (Fin l) (Fin p) Q.y.K) : Q.entrywiseConjugate (Q.up M) = Q.up M :=
  Matrix.ext fun _ _ => σe Q _

theorem supp_le {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) (hr : r ≤ n)
    (g : Q.x.G r) : ∃ (K : Set (Tri (n - r) → Q.y.K)) (R : ℕ), IsCompact K ∧
      ∀ (hy : Q.y.G r) (X : Fin (n - r) → Fin r → Q.y.K) (b : Tri (n - r) → Q.y.K),
        Φ (pt Q n X b (Q.up hy.val * g.val)) ≠ 0 →
          b ∈ K ∧ (∀ p, ‖b p‖ ≤ (Q.y.q : ℝ) ^ R) ∧ ∀ i c, ‖(X i ᵥ* hy.val) c‖ ≤ (Q.y.q : ℝ) ^ R := by
  let fb : Matrix (Fin n) (Fin n) Q.x.K → Tri (n - r) → Q.y.K := fun s =>
    rec' Q (s.submatrix (eN hr) (eN hr)).toBlocks₂₂
  let fX : Matrix (Fin n) (Fin n) Q.x.K → Matrix (Fin (n - r)) (Fin r) Q.y.K := fun s =>
    (HMul.hMul (HMul.hMul (Q.unipotentQuotientRepresentative (fb s)) (s.submatrix (eN hr) (eN hr)).toBlocks₂₁) (Q.entrywiseConjugate g.val)⁻¹).map (cAt Q)
  have cb : Continuous fb := (cont_rec Q).comp
    (continuous_matrix fun i j => continuous_id.matrix_elem (eN hr (.inr i)) (eN hr (.inr j)))
  have hc0 : Continuous fun z => cAt Q z := cont_cAt Q _ continuous_id
  have cX : Continuous fX := ((((continuous_unipotentSection₃ Q).comp cb).matrix_mul
    (continuous_matrix fun i j => continuous_id.matrix_elem (eN hr (.inr i)) (eN hr (.inl j)))).matrix_mul
      continuous_const).matrix_map hc0
  have hK := hΦ.2.2.1.isCompact
  obtain ⟨R1, hR1⟩ := hK.exists_bound_of_continuousOn (f := fb) cb.continuousOn
  have hb2 : ∀ i c, ∃ R, ∀ s ∈ tsupport Φ, ‖fX s i c‖ ≤ R := fun i c =>
    hK.exists_bound_of_continuousOn (cX.matrix_elem i c).continuousOn
  choose R2 hR2 using hb2
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt (max R1 (∑ i, ∑ c, |R2 i c|)) (q1 Q.y)
  refine ⟨fb '' tsupport Φ, R, hK.image cb, fun hy X b hne => ?_⟩
  have hdet : (Q.up hy.val * g.val).det ≠ 0 :=
    GeneralLinearGroup.det_ne_zero (upG Q hy * g)
  have hs := subset_tsupport Φ hne
  have e := sub_pt (h := hr) Q X b _ hdet
  have eb : fb (pt Q n X b (Q.up hy.val * g.val)) = b := by
    simp only [fb]
    rw [e, Matrix.toBlocks_fromBlocks₂₂, rec_X]
  have eX : fX (pt Q n X b (Q.up hy.val * g.val)) = HMul.hMul (Matrix.of X) hy.val := by
    simp only [fX]
    rw [eb, e, Matrix.toBlocks_fromBlocks₂₁, bar_mul, bar_up, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [det_deltaUnitriangular]; exact isUnit_one), Matrix.one_mul,
      Matrix.mul_assoc _ (Q.entrywiseConjugate g.val), Matrix.mul_nonsing_inv, Matrix.mul_one, Matrix.smul_mul,
      show HMul.hMul (Q.up (Matrix.of X)) (Q.up hy.val) = Q.up (HMul.hMul (Matrix.of X) hy.val) from Matrix.map_mul.symm]
    · refine Matrix.ext fun i c => ?_
      rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      exact cAt_two Q _
    · rw [show Q.entrywiseConjugate g.val = Q.σ.toRingHom.mapMatrix g.val from rfl]
      exact (Matrix.isUnit_iff_isUnit_det _).1 (g.isUnit.map _)
  refine ⟨⟨_, hs, eb⟩, fun p => ?_, fun i c => ?_⟩
  · have := hR1 _ hs
    rw [eb] at this
    exact (norm_le_pi_norm b p).trans (this.trans ((le_max_left _ _).trans hR.le))
  · rw [show (X i ᵥ* hy.val) c = fX (pt Q n X b (Q.up hy.val * g.val)) i c by rw [eX]; rfl]
    refine (hR2 i c _ hs).trans ((le_abs_self _).trans (le_trans ?_ ((le_max_right _ _).trans hR.le)))
    exact (Finset.single_le_sum (f := fun c => |R2 i c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (f := fun i => ∑ c, |R2 i c|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end ArtinGaloisProofs.a5y_conv
