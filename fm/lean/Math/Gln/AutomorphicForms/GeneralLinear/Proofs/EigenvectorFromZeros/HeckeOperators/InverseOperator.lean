import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.HeckeAdjoint
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeOnWhittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeDoubleCosetInverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem exists_maximalCompact_doubleCoset_inv (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (hi : i ≤ m) : ∃ w ∈ KO v m, (∀ g : GL (Fin m) (v.adicCompletion k), blockScalarDiagonal m ϖ⁻¹ * g = g * blockScalarDiagonal m ϖ⁻¹) ∧
    (blockScalarDiagonal m ϖ⁻¹ * blockScalarDiagonal (m - i) ϖ : GL (Fin m) (v.adicCompletion k))⁻¹ * w = w * blockScalarDiagonal i ϖ := by
  let w : GL (Fin m) (v.adicCompletion k) := ⟨submatrix 1 Fin.revPerm id, submatrix 1 id Fin.revPerm, by
    simpa using submatrix_mul_equiv (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) Fin.revPerm (.refl _) Fin.revPerm, by simp⟩
  have w1 : w ∈ KO v m := mem_integralGL_iff₅.2 fun a b => by simp only [w, submatrix_apply, Matrix.one_apply]; split_ifs <;> simp
  have w2 : ∀ i ≤ m, (blockScalarDiagonal i ϖ)⁻¹ * blockScalarDiagonal m ϖ * w = w * blockScalarDiagonal (m - i) ϖ := fun i hi => Units.ext (Matrix.ext fun a b => by
    show (diagonal _ * diagonal _ * _ : Matrix _ _ _) a b = (_ * diagonal _ : Matrix _ _ _) a b
    simp only [diagonal_mul_diagonal, diagonal_mul, mul_diagonal, w, submatrix_apply, Matrix.one_apply, Fin.ext_iff, Fin.revPerm_apply,
      Fin.val_rev, id, a.2, if_true]
    split_ifs <;> first | omega | simp)
  have z1 : (blockScalarDiagonal m ϖ⁻¹ : GL (Fin m) (v.adicCompletion k))⁻¹ = blockScalarDiagonal m ϖ := Units.ext (by
    show diagonal _ = diagonal _
    simp)
  have ce : ∀ g : GL (Fin m) _, blockScalarDiagonal m ϖ⁻¹ * g = g * blockScalarDiagonal m ϖ⁻¹ := fun g => Units.ext (by simp [blockScalarDiagonal, ← smul_one_eq_diagonal])
  exact ⟨w, w1, ce, by rw [_root_.mul_inv_rev, z1, w2 _ (Nat.sub_le _ _), Nat.sub_sub_self hi]⟩

theorem hecke_inv_eq_hecke_complement (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (hi : i ≤ m) (φ : G k m → ℂ) (hφ : ∀ x ∈ KO v m, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) (h : G k m) :
    hecke v (blockScalarDiagonal i ϖ)⁻¹ φ h = hecke v (blockScalarDiagonal (m - i) ϖ) φ (h * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹)) := by
  obtain ⟨w, w1, ce, e⟩ := exists_maximalCompact_doubleCoset_inv v ϖ i hi
  rw [hecke, orb_sum (KO v m) (blockScalarDiagonal i ϖ) (blockScalarDiagonal (m - i) ϖ) (blockScalarDiagonal m ϖ⁻¹) w ce w1 e (fun y => φ (h * finitePlaceEmbedding v y))
    (fun g x hx => by rw [(finitePlaceEmbedding v).map_mul, ← mul_assoc, hφ x hx]), hecke]
  simp only [(finitePlaceEmbedding v).map_mul, ← mul_assoc]

end GeneralLinearForms.Proofs₂.HeckeDoubleCosetInverse
