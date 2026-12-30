import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.SmallFiniteParameters
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.SmallnessUnderOperations
set_option backward.isDefEq.respectTransparency false

theorem eig_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (C : ℝ) (hC : ∀ (k : ℕ) i j, ‖(A ^ k) i j‖ ≤ C) {μ : ℂ}
    (hμ : μ ∈ A.charpoly.roots) : ‖μ‖ ≤ 1 := by
  have hd : (Matrix.scalar (Fin n) μ - A).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots'.1 hμ).2
  obtain ⟨v, hv, hA⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have hAv : A *ᵥ v = μ • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hA
    rw [← hA]
    ext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hk : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hvi : 0 < ‖v i‖ := norm_pos_iff.2 hi
  by_contra h
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((C * ∑ j, ‖v j‖) / ‖v i‖) (not_le.1 h)
  have h1 : ‖μ‖ ^ k * ‖v i‖ ≤ C * ∑ j, ‖v j‖ := by
    have h2 := congrFun (hk k) i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← norm_pow, ← norm_mul, ← h2, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC k i j) (norm_nonneg _))
  rw [div_lt_iff₀ hvi] at hk'
  linarith

theorem tr_le {n : ℕ} {H : Type} [Group H] (ρ : H →* Matrix (Fin n) (Fin n) ℂ) (hb : ∃ C, ∀ g i j, ‖ρ g i j‖ ≤ C)
    (g : H) : ‖(ρ g).trace‖ ≤ n := by
  obtain ⟨C, hC⟩ := hb
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans ?_
  have h1 : ∀ μ ∈ (ρ g).charpoly.roots, ‖μ‖ ≤ 1 := fun μ hμ =>
    eig_le (ρ g) C (fun k i j => by rw [← map_pow]; exact hC _ i j) hμ
  refine (Multiset.sum_le_card_nsmul _ 1 fun r hr => ?_).trans ?_
  · obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hr
    exact h1 μ hμ
  · rw [Multiset.card_map, nsmul_eq_mul, mul_one]
    have h2 := Polynomial.card_roots' (ρ g).charpoly
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h2
    exact_mod_cast h2

theorem irr_le {k : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb} (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter k P) (g : CharactersWithLocalConditions.G) :
    ‖a.1 g‖ ≤ (⌊(a.1 1).re⌋₊ : ℝ) := by
  obtain ⟨θ, n, ρ, -, -, hb, rfl⟩ := a
  show ‖WeilDeligneTheory.ch ρ g‖ ≤ (⌊(WeilDeligneTheory.ch ρ 1).re⌋₊ : ℝ)
  have h1 : WeilDeligneTheory.ch ρ 1 = (n : ℂ) := by
    rw [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (one_mem _)]
    rw [show (⟨1, one_mem _⟩ : WeilDeligneTheory.WW k P) = 1 from rfl, map_one, Matrix.trace_one, Fintype.card_fin]
  rw [h1, Complex.natCast_re, Nat.floor_natCast]
  by_cases hg : g ∈ WeilDeligneTheory.WW k P
  · rw [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hg]
    exact tr_le ρ hb _
  · rw [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hg]
    simp

theorem irr_pos {k : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb} (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter k P) : 0 < ⌊(a.1 1).re⌋₊ := by
  obtain ⟨θ, n, ρ, -, hirr, -, rfl⟩ := a
  show 0 < ⌊(WeilDeligneTheory.ch ρ 1).re⌋₊
  rw [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (one_mem _), show (⟨1, one_mem _⟩ : WeilDeligneTheory.WW k P) = 1 from rfl, map_one, Matrix.trace_one,
    Fintype.card_fin, Complex.natCast_re, Nat.floor_natCast]
  exact hirr.1

theorem small_tr_le {x : LF} {n : ℕ} (V : WD x n) (hV : ArtinGalois.Par.SmallF V) (w : x.W) :
    ‖V.tr w‖ ≤ n * (x.q : ℝ) ^ ((((n : ℝ) + 1) / 2) * |(deg w : ℝ)|) := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨hsm, -⟩ := (smallF_iff M V).1 hV
  obtain ⟨-, hdim, hch, -⟩ := ((WeilDeligneDictionary.flat x M).2 n).1 V
  have hq := ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt x
  have hnrm := (WeilDeligneDictionary.flat x M).1
  have e1 : V.tr w = WeilDeligneTheory.chP M.pt (M.par V) (M.θ w) := by
    rw [hch, LocalCorrespondence.LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (M.θ w).2]
    simp
  set P : WeilDeligneTheory.Par M.pt := M.par V with hP
  set B : ℝ := (((n : ℝ) + 1) / 2) * |(deg w : ℝ)| with hB
  have hterm : ∀ a ∈ P, ‖(a.1.1.1 * WeilDeligneTheory.seg M.pt a.1.2 (a.2 : ℂ)) (M.θ w)‖ ≤
      (((WeilDeligneTheory.locOf M.pt).dim a.1 : ℕ) : ℝ) * (x.q : ℝ) ^ B := by
    intro a ha
    have hd : (WeilDeligneTheory.locOf M.pt).dim a.1 ≤ n := by
      rw [← hdim]
      exact Multiset.single_le_sum (fun y _ => Nat.zero_le y) _ (Multiset.mem_map_of_mem _ ha)
    have hd' : (WeilDeligneTheory.locOf M.pt).dim a.1 = ⌊(a.1.1.1 1).re⌋₊ * (a.1.2 + 1) := rfl
    rw [Pi.mul_apply, norm_mul, hd', Nat.cast_mul, mul_assoc]
    refine mul_le_mul (irr_le a.1.1 _) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
    have h0 := irr_pos a.1.1
    have hj : a.1.2 + 1 ≤ n := by
      refine le_trans ?_ hd
      rw [hd']; exact Nat.le_mul_of_pos_left _ h0
    rw [WeilDeligneTheory.seg, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (x.q : ℝ) ^ B) fun i hi => ?_).trans ?_)
    · rw [hnrm]
      show ‖(x.q : ℂ) ^ _‖ ≤ _
      rw [show (x.q : ℂ) = ((x.q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq)]
      refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
      have hi' : (i : ℝ) ≤ a.1.2 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have ht := abs_lt.1 (hsm a ha)
      have hjn : (a.1.2 : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
      rw [hB]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.div_ofNat_re]
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [e1, WeilDeligneTheory.chP, ArtinGaloisProofs.SmallParameterTraceDetermination.multiset_sum_map_apply₂]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_map_le_sum_map _ _ hterm).trans ?_
  rw [Multiset.sum_map_mul_right]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (zero_lt_one.trans hq).le _)
  refine le_of_eq ?_
  conv_rhs => rw [← hdim]
  simp [SymmetricPowerDeduction.Loc.parameterDim, Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def, ← hP]

end ArtinGaloisProofs.SmallnessUnderOperations
