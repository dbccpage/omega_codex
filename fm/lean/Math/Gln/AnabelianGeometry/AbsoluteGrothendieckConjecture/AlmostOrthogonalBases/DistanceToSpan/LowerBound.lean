import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostOrthogonalFamily.HadamardCramerBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.DistanceToSpan.MaxNorm

namespace AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def borderedSubmatrix {q k : ℕ} (b : Fin k → Fin q → S.Ainf) (v : Fin q → S.Ainf)
    (R : Fin (k + 1) → Fin q) : Matrix (Fin (k + 1)) (Fin (k + 1)) S.Ainf :=
  Matrix.of fun (a c : Fin (k + 1)) => (Fin.snoc (α := fun _ => Fin q → S.Ainf) b v c) (R a)

theorem borderedSubmatrix_mem {n q k : ℕ} (b : Fin k → Fin q → S.Ainf) (v : Fin q → S.Ainf)
    (R : Fin (k + 1) → Fin q) (hb : ∀ j a, b j a ∈ S.A n ⊤) (hv : ∀ a, v a ∈ S.A n ⊤) :
    ∀ a c, borderedSubmatrix S b v R a c ∈ S.A n ⊤ := by
  intro a c
  refine Fin.lastCases ?_ (fun j => ?_) c
  · simp only [borderedSubmatrix, Matrix.of_apply, Fin.snoc_last]; exact hv _
  · simp only [borderedSubmatrix, Matrix.of_apply, Fin.snoc_castSucc]; exact hb _ _

theorem sum_snoc_mul_borderedMinor_eq {q k : ℕ} (b : Fin k → Fin q → S.Ainf) (v : Fin q → S.Ainf)
    (R : Fin (k + 1) → Fin q) (d : S.Ainf) (g : Fin k → S.Ainf) (a : Fin (k + 1)) :
    ∑ i, (Fin.snoc (α := fun _ => S.Ainf) (fun j => -g j) d i) * borderedSubmatrix S b v R a i =
      (d • v - ∑ j, g j • b j) (R a) := by
  rw [Fin.sum_univ_castSucc]
  simp only [borderedSubmatrix, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, neg_mul, Finset.sum_neg_distrib]
  ring

theorem snorm_mul_borderedMinor_le_prod_columnNorm (hW : W4Norm S) (n : ℕ) (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {q k : ℕ} (b : Fin k → Fin q → S.Ainf) (v : Fin q → S.Ainf) (R : Fin (k + 1) → Fin q)
    (hb : ∀ j a, b j a ∈ S.A n ⊤) (hv : ∀ a, v a ∈ S.A n ⊤)
    (d : S.Ainf) (hd : d ∈ S.A n ⊤) (g : Fin k → S.Ainf) (hg : ∀ j, g j ∈ S.A n ⊤) :
    S.snorm d * S.snorm (borderedSubmatrix S b v R).det ≤
      vectorSpectralNorm S (d • v - ∑ j, g j • b j) *
        ∏ i ∈ univ.erase (Fin.last k), AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.columnNorm S (borderedSubmatrix S b v R) i := by
  have hc : ∀ i, (Fin.snoc (α := fun _ => S.Ainf) (fun j => -g j) d i) ∈ S.A n ⊤ := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact hd
    · simp only [Fin.snoc_castSucc]; exact neg_mem (hg j)
  have h := AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.snorm_coeff_le_columnNorm_cramer S hW n hT (borderedSubmatrix S b v R)
    (borderedSubmatrix_mem S b v R hb hv) _ hc (Fin.last k)
  simp only [Fin.snoc_last] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ =>
    AbsoluteGrothendieck.UniformSenBounds.Core.AlmostOrthogonalFamily₂.columnNorm_nonneg S _ i))
  refine Real.iSup_le (fun a => ?_) (vectorSpectralNorm_nonneg₂ S _)
  rw [sum_snoc_mul_borderedMinor_eq]
  exact le_anorm S _ _

end

end AbsoluteGrothendieck.UniformSenBounds.Core.SpanDistance
