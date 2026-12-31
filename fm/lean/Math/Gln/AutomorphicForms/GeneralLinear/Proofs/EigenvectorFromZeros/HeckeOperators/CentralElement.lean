import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SmoothingProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.Closure
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.RowBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.TorusReduction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckePolynomialOperator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.ClosurePreservation (avg_sum cont_row)

section pure
variable {R : Type} [CommRing R] {m n : ℕ}

theorem tmul (K : AdelicBasicFacts) (g h : GL (Fin n) R) : transposeInverse₃ (g * h) = transposeInverse₃ g * transposeInverse₃ h := ((K.wl R n).1 g h).1
theorem transposeInv_transposeInv (K : AdelicBasicFacts) (g : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ g) = g := ((K.wl R n).1 g g).2.1
theorem inverseTranspose_one₈ : transposeInverse₃ (1 : GL (Fin n) R) = 1 := by apply Units.ext; simp [transposeInverse₃]
theorem inverseTranspose_pow (K : AdelicBasicFacts) (g : GL (Fin n) R) (j : ℕ) : transposeInverse₃ (g ^ j) = transposeInverse₃ g ^ j := by
  induction j with
  | zero => simp [inverseTranspose_one₈]
  | succ j ih => rw [pow_succ, pow_succ, tmul K, ih]

theorem row_add (K : AdelicBasicFacts) (x y : Fin m → R) : row (x + y) = row x * row y := by
  unfold EigenvectorFromZeros.row
  rw [neg_add, ((K.mat R (m + 1)).col m (-x) (-y)).2.1, tmul K]

theorem uni_col (X : Blk (m + 1) m → R) :
    (uni X : GL (Fin (m + 1)) R) = col m fun j : Fin m => X ⟨(j.castSucc, Fin.last m), j.2, le_refl m⟩ := by
  unfold RankinSelbergDefinitions.col
  congr 1
  funext p
  obtain ⟨⟨a, b⟩, h1, h2⟩ := p
  have hb : b = Fin.last m := Fin.ext (by have := b.2; simp only [Fin.val_last]; simp only at h2; omega)
  subst hb
  simp only [Fin.val_last, if_true]
  rfl

theorem exists_transposeInv_unipotent_eq_row (X : Blk (m + 1) m → R) : ∃ y : Fin m → R, transposeInverse₃ (uni X : GL (Fin (m + 1)) R) = row y :=
  ⟨fun j => -X ⟨(j.castSucc, Fin.last m), j.2, le_refl m⟩, by
    rw [uni_col]; unfold EigenvectorFromZeros.row; congr 2; funext j; simp⟩

theorem transposeInv_partialScalar₂ (i : ℕ) (t : Rˣ) : transposeInverse₃ (blockScalarDiagonal i t : GL (Fin n) R) = blockScalarDiagonal i t⁻¹ := by
  apply Units.ext
  show (diagonal fun a : Fin n => if a.val < i then (↑t⁻¹ : R) else 1)ᵀ = diagonal fun a : Fin n => if a.val < i then (↑t⁻¹ : R) else 1
  rw [diagonal_transpose]

theorem blockEmbed_scalar (K : AdelicBasicFacts) (t : Rˣ) : up m.le_succ (blockScalarDiagonal m t : GL (Fin m) R) = blockScalarDiagonal m t := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [((K.mat R (m + 1)).up m m.le_succ _).2.2.2.2 i j]
  show _ = (diagonal fun a : Fin (m + 1) => if a.val < m then (t : R) else 1) i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < m
    · simp [blockScalarDiagonal, hi]
    · simp [hi]
  · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rw [diagonal_apply_ne _ hij]
    by_cases e : i.val < m ∧ j.val < m
    · rw [dif_pos e]
      show (diagonal fun a : Fin m => if a.val < m then (t : R) else 1) _ _ = 0
      exact diagonal_apply_ne _ (fun h => this (Fin.mk.inj_iff.mp h))
    · rw [dif_neg e, if_neg hij]
end pure

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem transposeInv_localEmbed (K : AdelicBasicFacts) (u : Pl k) (y : GL (Fin n) (u.adicCompletion k)) : transposeInverse₃ (finitePlaceEmbedding u y : G k n) = finitePlaceEmbedding u (transposeInverse₃ y) := by
  have hc := K.cmp k n
  refine hc.ext _ _ ?_ fun w => ?_
  · show GeneralLinearGroup.map pinf (transposeInverse₃ _) = _
    rw [((K.wl (Ad k) n).2.2.2.2.2 _ pinf).2]
    show transposeInverse₃ (glInfiniteComponent (finitePlaceEmbedding u y)) = _
    rw [(hc.jF u _).1, (hc.jF u _).1, inverseTranspose_one₈]
  · show GeneralLinearGroup.map (pv w) (transposeInverse₃ _) = _
    rw [((K.wl (Ad k) n).2.2.2.2.2 _ (pv w)).2]
    show transposeInverse₃ (gv w (finitePlaceEmbedding u y)) = _
    by_cases hw : w = u
    · subst hw; rw [(hc.jF w _).2.1, (hc.jF w _).2.1]
    · rw [(hc.jF u _).2.2 w hw, (hc.jF u _).2.2 w hw, inverseTranspose_one₈]

theorem mul_central_pow_eq_central_pow_mul (K : AdelicBasicFacts) (u : Pl k) (t : (u.adicCompletion k)ˣ) (j : ℕ) (g : G k (m + 1)) (hg : ∃ h, gv u g = up m.le_succ h) :
    g * uh (finitePlaceEmbedding u (blockScalarDiagonal m t ^ j)) = (finitePlaceEmbedding u (blockScalarDiagonal m t) : G k (m + 1)) ^ j * g := by
  have hc := K.cmp k (m + 1)
  rw [GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.adelicBlockEmbed_localEmbed K.cmp, map_pow, blockEmbed_scalar K, map_pow]
  obtain ⟨h, hh⟩ := hg
  rw [← map_pow]
  refine hc.ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, (hc.jF u _).1, one_mul, mul_one]
  · rw [map_mul, map_mul]
    by_cases hw : w = u
    · subst hw
      rw [(hc.jF w _).2.1, hh, ← blockEmbed_scalar K, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁, ← mul_assoc]
    · rw [(hc.jF u _).2.2 w hw, one_mul, mul_one]

end GeneralLinearForms.Proofs₂.HeckePolynomialOperator
