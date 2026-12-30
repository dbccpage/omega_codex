import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.BlockEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding

theorem placesOver_self_pairDiagonal {k : Type} [Field k] [NumberField k] (S : Set (Pl k)) : placesOver₉ k S = S := by
  ext w
  have key : ∀ u : Pl k, u.asIdeal = w.asIdeal → (u ∈ S ↔ w ∈ S) := fun u hu => by rw [HeightOneSpectrum.ext hu]
  change _ ∈ S ↔ _
  refine key _ ?_
  ext x
  exact Iff.rfl

section alg
variable {A B : Type} [CommRing A] [CommRing B] {m n : ℕ}

theorem emb_entry (ι : A →ₙ+* B) (y : GL (Fin n) A) (i j : Fin n) :
    (emb ι y).val i j = (if i = j then 1 else 0) + ι (y.val i j - if i = j then 1 else 0) := by
  change (1 + (y.val - 1).map ι : Matrix (Fin n) (Fin n) B) i j = _
  rw [Matrix.add_apply, one_apply, map_apply, Matrix.sub_apply, one_apply]

theorem up_emb (h : m ≤ n) (ι : A →ₙ+* B) (y : GL (Fin m) A) : up h (emb ι y) = emb ι (up h y) := by
  apply Units.ext
  ext i j
  rw [up_entry, emb_entry, up_entry]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e, dif_pos e, emb_entry]
    simp [Fin.ext_iff]
  · rw [dif_neg e, dif_neg e]
    simp

theorem blockEmbedding_diagonal_eq_diagonal_pad (h : m ≤ n) (t : Fin m → Aˣ) : up h (dg t) = dg fun i : Fin n => if e : i.val < m then t ⟨i, e⟩ else 1 := by
  apply Units.ext
  ext i j
  rw [up_entry]
  change _ = (diagonal fun i : Fin n => ((if e : i.val < m then t ⟨i, e⟩ else 1 : Aˣ) : A)) i j
  rw [diagonal_apply]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e]
    change (diagonal fun i : Fin m => (t i : A)) _ _ = _
    rw [diagonal_apply]
    simp [Fin.ext_iff, e.1]
  · rw [dif_neg e]
    by_cases e2 : i = j
    · subst e2
      have : ¬ i.val < m := fun c => e ⟨c, c⟩
      simp [this]
    · simp [e2]

theorem upperBlock_diagonalGL_zpow (h : m ≤ n) (ϖ : Aˣ) (l : Fin m → ℤ) : up h (dg fun j => ϖ ^ l j) = dg fun j => ϖ ^ padWithZeros n l j := by
  rw [blockEmbedding_diagonal_eq_diagonal_pad]
  congr 1
  funext i
  unfold padWithZeros
  split_ifs <;> simp

theorem map_id' (g : GL (Fin n) A) : GeneralLinearGroup.map (RingHom.id A) g = g := by
  apply Units.ext
  ext i j
  rfl

theorem det_scalarBlock_fin_one (z : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 z : GL (Fin 1) A) = z := by
  apply Units.ext; simp [blockScalarDiagonal]

theorem diagonalGL_fun_one : (dg fun _ => 1 : GL (Fin n) A) = 1 := by
  apply Units.ext
  change (diagonal fun _ : Fin n => ((1 : Aˣ) : A)) = 1
  simp

end alg

end GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors
