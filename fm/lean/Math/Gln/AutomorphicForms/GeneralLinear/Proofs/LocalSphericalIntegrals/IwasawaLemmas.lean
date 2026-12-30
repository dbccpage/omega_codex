import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalIwasawaDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

lemma ineq (Q A B : ℝ) (hQ : 0 < Q) (hB : 0 < B) (θ m i j c : ℤ) (hc : m + 2 * c = j + i)
    (h : A * Q ^ (-θ * m) ≤ B * Q ^ (-θ * i)) : A * (Q ^ (θ * c)) ^ 2 / B ≤ Q ^ (θ * j) := by
  rw [div_le_iff₀ hB]
  have hp : 0 < Q ^ (θ * (j + i)) := zpow_pos hQ _
  calc A * (Q ^ (θ * c)) ^ 2 = A * Q ^ (-θ * m) * Q ^ (θ * (j + i)) := by
        rw [← hc, ← zpow_natCast, ← _root_.zpow_mul, mul_assoc A, ← zpow_add₀ hQ.ne']
        congr 2
        push_cast
        ring
    _ ≤ B * Q ^ (-θ * i) * Q ^ (θ * (j + i)) := by gcongr
    _ = Q ^ (θ * j) * B := by
        rw [mul_assoc, ← zpow_add₀ hQ.ne', mul_comm]
        congr 2
        ring

lemma card_sd {n : ℕ} (I J : Finset (Fin n)) :
    ((J ∆ I).card : ℤ) + 2 * ((J ∩ I).card : ℤ) = (J.card : ℤ) + I.card := by
  have h1 : (J ∆ I).card = (J \ I).card + (I \ J).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.2 fun a ha hb => (Finset.mem_sdiff.1 hb).2 (Finset.mem_sdiff.1 ha).1
  have h2 := Finset.card_sdiff_add_card_inter J I
  have h3 := Finset.card_sdiff_add_card_inter I J
  rw [Finset.inter_comm] at h3
  omega

lemma row_mul_weyl_inv_mul_levi_apply {R : Type} [CommRing R] {n : ℕ} (hM : LeviEmbeddingProperties R n) (hW : WeylElementProperties R n) (g : SpinorMatrix R n) (I J : Finset (Fin n))
    (s' : Fin n → Rˣ) : ∃ s : R, (s = 1 ∨ s = -1) ∧
    (g * (((wI R I)⁻¹).val * (lv (dg s')).val)) (oo n) (ix n J) = g (oo n) (ix n (J ∆ I)) * s * ∏ i ∈ J, (s' i).val := by
  obtain ⟨s, hs, he⟩ := hW.ent I J (J ∆ I)
  refine ⟨s, hs, ?_⟩
  rw [(hW.val I).2, hM.dg, ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.mul_apply, Equiv.symm_apply_apply,
    Finset.sum_eq_single (ix n (J ∆ I))]
  · rw [transpose_apply, he, if_pos rfl]
  · intro b _ hb
    obtain ⟨s2, _, he2⟩ := hW.ent I J ((ix n).symm b)
    rw [Equiv.apply_symm_apply] at he2
    rw [transpose_apply, he2, if_neg, mul_zero]
    intro h
    exact hb (by rw [← h, Equiv.apply_symm_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma inv_levi_diagonal {R : Type} [CommRing R] {n : ℕ} (hM : LeviEmbeddingProperties R n) (s : Fin n → Rˣ) :
    (lv (dg s) : SpinorGL R n)⁻¹ = lv (dg fun i => (s i)⁻¹) := by
  rw [inv_eq_iff_mul_eq_one, ← hM.mul.2]
  have : dg s * dg (fun i => (s i)⁻¹) = 1 := by
    apply Units.ext
    simp [dg, diagonal_mul_diagonal]
  rw [this, hM.mul.1]

end GeneralLinearForms.Proofs₂.SphericalIwasawaDecomposition
