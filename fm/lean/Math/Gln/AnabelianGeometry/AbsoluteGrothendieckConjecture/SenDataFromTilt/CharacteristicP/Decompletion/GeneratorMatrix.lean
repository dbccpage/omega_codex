import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Decompletion.FixedBasisMatrix

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
variable {I : Type} {n : ℕ}

def productBasisMatrix (e : Fin (n + 1) → Cb) (B : I → I → Cb) :
    Fin (n + 1) × I → Fin (n + 1) × I → Cb :=
  fun r c => if r.1 = 0 then e c.1 * B r.2 c.2 else 0

def gammaProductDefect (γ : baseGaloisGroup p) (e : Fin (n + 1) → Cb) (V : I → I → Cb) (i : Fin (n + 1))
    (j j' : I) : Cb :=
  γ • e i * V j' j - if j' = j then e i else 0

def gammaProductMatrix (crd : Cb → Fin (n + 1) → Cb) (γ : baseGaloisGroup p) (e : Fin (n + 1) → Cb)
    (V : I → I → Cb) : Fin (n + 1) × I → Fin (n + 1) × I → Cb :=
  fun r c => crd (gammaProductDefect γ e V c.1 c.2 r.2) r.1 + infiniteIdentityMatrix r c

theorem productBasisMatrix_isMat (e : Fin (n + 1) → Cb) (B : I → I → Cb) (he : ∀ i, ‖e i‖ ≤ 1)
    (hB : isNullColMatrix B) (hB1 : matrixSupNorm B ≤ 1) :
    isNullColMatrix (productBasisMatrix e B) ∧ matrixSupNorm (productBasisMatrix e B) ≤ 1 := by
  have hle : ∀ r c, ‖productBasisMatrix e B r c‖ ≤ ‖B r.2 c.2‖ := fun r c => by
    unfold productBasisMatrix; split_ifs
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (he _)
    · simp
  have hle1 : ∀ r c, ‖productBasisMatrix e B r c‖ ≤ 1 := fun r c =>
    (hle r c).trans ((norm_entry_le_matrixSupNorm hB _ _).trans hB1)
  refine ⟨isMat_mk 1 hle1 fun c => ?_, matrixSupNorm_le_of_forall_le zero_le_one hle1⟩
  have h1 : Tendsto (fun r : Fin (n + 1) × I => B r.2 c.2) cofinite (𝓝 0) :=
    (isNullColMatrix_tendsto_column hB c.2).comp tendsto_snd_fin_prod_cofinite
  exact squeeze_zero_norm (fun r => hle r c) (tendsto_zero_iff_norm_tendsto_zero.1 h1)

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem infiniteIdentityMatrix_prod_apply (r c : Fin (n + 1) × I) :
    (infiniteIdentityMatrix : Fin (n + 1) × I → Fin (n + 1) × I → Cb) r c =
      if r.1 = c.1 ∧ r.2 = c.2 then 1 else 0 := by
  unfold infiniteIdentityMatrix
  obtain ⟨a, k⟩ := r; obtain ⟨b, l⟩ := c
  simp only [Prod.mk.injEq]

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem gammaProductMatrix_sum (crd : Cb → Fin (n + 1) → Cb) (γ : baseGaloisGroup p) (e : Fin (n + 1) → Cb)
    (V : I → I → Cb) (i : Fin (n + 1)) (j j' : I)
    (hS : gammaProductDefect γ e V i j j' =
      ∑ i', crd (gammaProductDefect γ e V i j j') i' * e i') :
    ∑ i', e i' * gammaProductMatrix crd γ e V (i', j') (i, j) = γ • e i * V j' j := by
  simp only [gammaProductMatrix, infiniteIdentityMatrix_prod_apply, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i', e i' * crd (gammaProductDefect γ e V i j j') i' = gammaProductDefect γ e V i j j' :=
    (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hS.symm
  rw [h1]
  by_cases hj : j' = j
  · subst hj
    simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    unfold gammaProductDefect; simp
  · simp only [hj, and_false, if_false, mul_zero, Finset.sum_const_zero, add_zero]
    unfold gammaProductDefect; simp [hj]

omit [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] in
theorem gammaProductMatrix_sub (crd : Cb → Fin (n + 1) → Cb) (γ : baseGaloisGroup p) (e : Fin (n + 1) → Cb)
    (V : I → I → Cb) (r c : Fin (n + 1) × I) :
    (gammaProductMatrix crd γ e V - (infiniteIdentityMatrix : Fin (n + 1) × I → Fin (n + 1) × I → Cb)) r c = crd (gammaProductDefect γ e V c.1 c.2 r.2) r.1 := by
  simp [gammaProductMatrix]

theorem gammaProductDefect_le (TD : CyclotomicTiltData p Cb) (γ : baseGaloisGroup p) (e : Fin (n + 1) → Cb)
    (V : I → I → Cb) (hV : isNullColMatrix V) (he : ∀ i, ‖e i‖ ≤ 1)
    (hγe : ∀ i, ‖γ • e i - e i‖ ≤ (p : ℝ) ^ (-(3 : ℤ)))
    (hV3 : matrixSupNorm (V - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ))) (i : Fin (n + 1)) (j j' : I) :
    ‖gammaProductDefect γ e V i j j'‖ ≤ (p : ℝ) ^ (-(3 : ℤ)) ∧
    ‖gammaProductDefect γ e V i j j'‖ ≤ max ‖V j' j‖ ‖(V - (infiniteIdentityMatrix : I → I → Cb)) j' j‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hV1 : ‖(V - (infiniteIdentityMatrix : I → I → Cb)) j' j‖ ≤ (p : ℝ) ^ (-(3 : ℤ)) := by
    have hVm : isNullColMatrix (V - (infiniteIdentityMatrix : I → I → Cb)) := by
      rw [sub_eq_add_neg]; exact isMat_add hV (isMat_neg isMat_one)
    exact (norm_entry_le_matrixSupNorm hVm j' j).trans hV3
  have hlt : (p : ℝ) ^ (-(3 : ℤ)) ≤ 1 := (zpow_lt_one_of_neg₀ hp1 (by norm_num)).le
  have hVj : ‖V j' j‖ ≤ 1 := by
    have e1 : V j' j = (V - (infiniteIdentityMatrix : I → I → Cb)) j' j + (infiniteIdentityMatrix : I → I → Cb) j' j := by simp
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hV1.trans hlt) ?_)
    unfold infiniteIdentityMatrix; split_ifs <;> simp
  have e2 : gammaProductDefect γ e V i j j' = (γ • e i - e i) * V j' j + e i * (V - (infiniteIdentityMatrix : I → I → Cb)) j' j := by
    unfold gammaProductDefect infiniteIdentityMatrix
    simp only [Pi.sub_apply]
    split_ifs <;> ring
  rw [e2]
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_),
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)⟩
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hVj).trans (hγe i)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (he i)).trans hV1
  · rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [TD.isom]; exact he i
    · rw [norm_neg]; exact he i
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (he i)

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
