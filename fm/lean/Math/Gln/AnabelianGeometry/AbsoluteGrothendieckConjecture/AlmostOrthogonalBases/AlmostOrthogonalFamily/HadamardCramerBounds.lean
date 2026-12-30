import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNormProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative

namespace AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem snorm_sum_le_of_forall_le₂ {ι : Type*} (n : ℕ) (s : Finset ι) (x : ι → S.Ainf)
    (hx : ∀ i ∈ s, x i ∈ S.A n ⊤) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, S.snorm (x i) ≤ B) :
    S.snorm (∑ i ∈ s, x i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero S]; exact hB
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have hs : ∑ i ∈ s, x i ∈ S.A n ⊤ := Subring.sum_mem _ fun i hi => hx i (mem_insert_of_mem hi)
    refine (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_add S (hx j (mem_insert_self _ _)) hs).trans ?_
    exact max_le (h j (mem_insert_self _ _))
      (ih (fun i hi => hx i (mem_insert_of_mem hi)) fun i hi => h i (mem_insert_of_mem hi))

theorem snorm_prod_le_prod_snorm {ι : Type*} (n : ℕ) (s : Finset ι) (x : ι → S.Ainf)
    (hx : ∀ i ∈ s, x i ∈ S.A n ⊤) :
    S.snorm (∏ i ∈ s, x i) ≤ ∏ i ∈ s, S.snorm (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tate_snorm_le_qnorm S 1).trans (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.qnorm_one_le S)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hs : ∏ i ∈ s, x i ∈ S.A n ⊤ := Subring.prod_mem _ fun i hi => hx i (mem_insert_of_mem hi)
    have hxj := hx j (mem_insert_self _ _)
    refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_mul_le S (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n hxj)
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n hs)).trans ?_
    exact mul_le_mul_of_nonneg_left (ih fun i hi => hx i (mem_insert_of_mem hi))
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _)

def columnNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) S.Ainf) (c : Fin m) : ℝ :=
  ⨆ a, S.snorm (M a c)

theorem columnNorm_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) S.Ainf) (c : Fin m) :
    0 ≤ columnNorm S M c :=
  Real.iSup_nonneg fun a => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S (M a c)

theorem le_colN {m : ℕ} (M : Matrix (Fin m) (Fin m) S.Ainf) (a c : Fin m) :
    S.snorm (M a c) ≤ columnNorm S M c :=
  le_ciSup (f := fun a => S.snorm (M a c)) (Finite.bddAbove_range _) a

theorem snorm_det_le_prod_columnNorm_hadamard (n : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin m) S.Ainf)
    (hM : ∀ a c, M a c ∈ S.A n ⊤) :
    S.snorm M.det ≤ ∏ c, columnNorm S M c := by
  rw [Matrix.det_apply]
  have hB : 0 ≤ ∏ c, columnNorm S M c := Finset.prod_nonneg fun c _ => columnNorm_nonneg S M c
  have hP : ∀ σ : Equiv.Perm (Fin m), ∏ i, M (σ i) i ∈ S.A n ⊤ :=
    fun σ => Subring.prod_mem _ fun i _ => hM _ _
  have hPle : ∀ σ : Equiv.Perm (Fin m), S.snorm (∏ i, M (σ i) i) ≤ ∏ c, columnNorm S M c := by
    intro σ
    refine (snorm_prod_le_prod_snorm S n _ _ fun i _ => hM _ _).trans ?_
    exact Finset.prod_le_prod₀ (fun i _ => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S _)
      fun i _ => le_colN S M (σ i) i
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      Equiv.Perm.sign σ • ∏ i, M (σ i) i ∈ S.A n ⊤ ∧
      S.snorm (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∏ c, columnNorm S M c := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]; exact ⟨hP σ, hPle σ⟩
    · rw [h, Units.neg_smul, one_smul, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_neg]
      exact ⟨neg_mem (hP σ), hPle σ⟩
  exact snorm_sum_le_of_forall_le₂ S n _ _ (fun σ _ => (hterm σ).1) hB fun σ _ => (hterm σ).2

theorem snorm_coeff_le_columnNorm_cramer (hW : W4Norm S) (n : ℕ) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) S.Ainf) (hM : ∀ a c, M a c ∈ S.A n ⊤)
    (c : Fin m → S.Ainf) (hc : ∀ i, c i ∈ S.A n ⊤) (j : Fin m) :
    S.snorm (c j) * S.snorm M.det ≤
      (⨆ a, S.snorm (∑ i, c i * M a i)) * ∏ i ∈ univ.erase j, columnNorm S M i := by
  have hK := (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S) hW ⊤ isClosed_univ le_top n hT
  have hdet : M.det ∈ S.A n ⊤ := by
    rw [Matrix.det_apply]
    refine Subring.sum_mem _ fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]; exact Subring.prod_mem _ fun i _ => hM _ _
    · rw [h, Units.neg_smul, one_smul]; exact neg_mem (Subring.prod_mem _ fun i _ => hM _ _)
  set U := M.updateCol j (fun k => ∑ i, c i • M k i) with hU
  have hUm : ∀ a b, U a b ∈ S.A n ⊤ := by
    intro a b
    rw [hU, Matrix.updateCol_apply]
    split_ifs
    · exact Subring.sum_mem _ fun i _ => by
        rw [smul_eq_mul]; exact Subring.mul_mem _ (hc i) (hM a i)
    · exact hM a b
  have h1 : U.det = c j * M.det := by rw [hU, Matrix.det_updateCol_sum, smul_eq_mul]
  have h2 := snorm_det_le_prod_columnNorm_hadamard S n U hUm
  rw [h1, hK.1 _ (hc j) _ hdet] at h2
  refine h2.trans (le_of_eq ?_)
  rw [← Finset.mul_prod_erase _ _ (mem_univ j)]
  congr 1
  · simp only [columnNorm, hU, Matrix.updateCol_self, smul_eq_mul]
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp only [columnNorm, hU, Matrix.updateCol_ne (ne_of_mem_erase hi)]

end

end AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂
