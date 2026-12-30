import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.HeckeIterationBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)
variable {x : LocalCorrespondence.LF} {N : ℕ}

theorem norm_unif' (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ) ^ (-1 : ℤ) := by
  rw [FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp only [LocalCorrespondence.LF.q]
  erw [WithZero.unzero_coe]
  simp

def MinorsBoundedBy (r : ℕ) (A : Matrix (Fin N) (Fin N) x.K) (β : ℝ) : Prop :=
  ∀ I J : Fin r → Fin N, ‖(A.submatrix I J).det‖ ≤ β

def ScalesMinorBoundLeft (r : ℕ) (A : Matrix (Fin N) (Fin N) x.K) (β : ℝ) : Prop :=
  ∀ (P : Matrix (Fin N) (Fin N) x.K) (β' : ℝ), 0 ≤ β' → MinorsBoundedBy r P β' → MinorsBoundedBy r (A * P) (β * β')

theorem det_rowsum {r M : ℕ} (c : Fin r → Fin M → x.K) (v : Fin M → Fin r → x.K) :
    (Matrix.of fun i j => ∑ k, c i k * v k j).det =
      ∑ f : Fin r → Fin M, (∏ i, c i (f i)) * (Matrix.of fun i j => v (f i) j).det := by
  have h : (Matrix.of fun i j => ∑ k, c i k * v k j) = fun i => ∑ k, c i k • v k := by
    ext i j; simp [Finset.sum_apply]
  rw [h]
  show Matrix.detRowAlternating (fun i => ∑ k, c i k • v k) = _
  have h1 := (Matrix.detRowAlternating (n := Fin r) (R := x.K)).toMultilinearMap.map_sum (fun i k => c i k • v k)
  refine h1.trans (Finset.sum_congr rfl fun f _ => ?_)
  have h2 := (Matrix.detRowAlternating (n := Fin r) (R := x.K)).toMultilinearMap.map_smul_univ
    (fun i => c i (f i)) (fun i => v (f i))
  exact h2.trans rfl

theorem norm_det_le_one {r : ℕ} (A : Matrix (Fin r) (Fin r) x.K) (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have hs : ‖(Equiv.Perm.sign σ) • ∏ i, A (σ i) i‖ = ‖∏ i, A (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e] <;> simp
  rw [hs, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _

theorem minorBound_one_of_integral {r : ℕ} {A : Matrix (Fin N) (Fin N) x.K} (hA : ∀ i j, ‖A i j‖ ≤ 1) : MinorsBoundedBy r A 1 :=
  fun I J => norm_det_le_one _ fun i j => hA _ _

theorem minorBound_integral_mul {r : ℕ} {A P : Matrix (Fin N) (Fin N) x.K} (hA : ∀ i j, ‖A i j‖ ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hP : MinorsBoundedBy r P β) : MinorsBoundedBy r (A * P) β := by
  intro I J
  have e : (A * P).submatrix I J = Matrix.of fun i j => ∑ k, A (I i) k * P k (J j) := by
    ext i j; simp [Matrix.mul_apply]
  rw [e, det_rowsum (fun i k => A (I i) k) (fun k j => P k (J j))]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hβ fun f _ => ?_
  rw [norm_mul, norm_prod]
  have h1 : ∏ i, ‖A (I i) (f i)‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hA _ _
  have h2 : ‖(Matrix.of fun i j => P (f i) (J j)).det‖ ≤ β := hP f J
  calc (∏ i, ‖A (I i) (f i)‖) * ‖(Matrix.of fun i j => P (f i) (J j)).det‖ ≤ 1 * β :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = β := one_mul β

theorem scalesMinorBoundLeft_of_integral {r : ℕ} {A : Matrix (Fin N) (Fin N) x.K} (hA : ∀ i j, ‖A i j‖ ≤ 1) : ScalesMinorBoundLeft r A 1 :=
  fun P β' hβ' hP => by rw [one_mul]; exact minorBound_integral_mul hA hβ' hP

theorem scalesMinorBoundLeft_diagonal {r : ℕ} (d : Fin N → x.K) (hd : ∀ i, 1 ≤ ‖d i‖) : ScalesMinorBoundLeft r (diagonal d) (∏ i, ‖d i‖) := by
  intro P β' hβ' hP I J
  by_cases hI : Function.Injective I
  · have e : (diagonal d * P).submatrix I J = Matrix.of fun i j => d (I i) * (P.submatrix I J) i j := by
      ext i j; simp [diagonal_mul]
    rw [e, Matrix.det_mul_column, norm_mul, norm_prod]
    have h1 : ∏ i, ‖d (I i)‖ ≤ ∏ i, ‖d i‖ := by
      rw [show (∏ i, ‖d (I i)‖) = ∏ a ∈ Finset.univ.map ⟨I, hI⟩, ‖d a‖ from (Finset.prod_map Finset.univ ⟨I, hI⟩ (fun a => ‖d a‖)).symm]
      rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map ⟨I, hI⟩))]
      have h1 : (1 : ℝ) ≤ ∏ a ∈ Finset.univ \ Finset.univ.map ⟨I, hI⟩, ‖d a‖ := by
        have := Finset.prod_le_prod₀ (s := Finset.univ \ Finset.univ.map ⟨I, hI⟩) (f := fun _ => (1 : ℝ))
          (g := fun a => ‖d a‖) (fun _ _ => zero_le_one) (fun a _ => hd a)
        simpa using this
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) h1
    exact mul_le_mul h1 (hP I J) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · obtain ⟨i, i', h, hne⟩ : ∃ i i', I i = I i' ∧ i ≠ i' := by
      by_contra hc; push_neg at hc; exact hI fun a b e => hc a b e
    rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [h]), norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) hβ'

theorem scalesMinorBoundLeft_mul {r : ℕ} {A B : Matrix (Fin N) (Fin N) x.K} {β γ : ℝ} (hγ : 0 ≤ γ) (hA : ScalesMinorBoundLeft r A β) (hB : ScalesMinorBoundLeft r B γ) :
    ScalesMinorBoundLeft r (A * B) (β * γ) := by
  intro P β' hβ' hP
  rw [Matrix.mul_assoc, mul_assoc]
  exact hA _ _ (mul_nonneg hγ hβ') (hB P β' hβ' hP)

theorem scalesMinorBoundLeft_mono {r : ℕ} {A : Matrix (Fin N) (Fin N) x.K} {β γ : ℝ} (h : β ≤ γ) (hA : ScalesMinorBoundLeft r A β) : ScalesMinorBoundLeft r A γ := by
  intro P β' hβ' hP I J
  exact (hA P β' hβ' hP I J).trans (mul_le_mul_of_nonneg_right h hβ')

theorem lowMinor_eq (s : Matrix (Fin N) (Fin N) x.K) (r : ℕ) (h : r ≤ N) :
    ArtinGalois.KA.lowMinor s r h = (s.submatrix (fun i : Fin r => (⟨N - r + i.val, by omega⟩ : Fin N))
      (fun j : Fin r => (⟨j.val, by omega⟩ : Fin N))).det := rfl

theorem entry_eq (s : Matrix (Fin N) (Fin N) x.K) (i j : Fin N) :
    s i j = (s.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det := by
  rw [Matrix.det_unique]; rfl
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
