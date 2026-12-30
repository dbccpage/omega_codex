import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.ConjugationScaling
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section pure
variable {R : Type} [CommRing R] {m n : ℕ}

theorem unipotentStep_mono {l l' : ℕ} (h : l ≤ l') {y : GL (Fin n) R} (hy : IsUnipotentTrivialColumns₂ l' y) : IsUnipotentTrivialColumns₂ l y :=
  ⟨hy.1, fun a b hb hab => hy.2 a b (lt_of_lt_of_le hb h) hab⟩

theorem mv_apply (A : Matrix (Fin n) (Fin n) R) (j : Fin n) (a : R) (i : Fin n) :
    (A *ᵥ Pi.single j a) i = A i j * a := by
  simp [mulVec, dotProduct, Pi.single_apply]

theorem mv_single (A : Matrix (Fin n) (Fin n) R) (j : Fin n) (c a : R) (h : ∀ i, A i j = if i = j then c else 0) :
    A *ᵥ Pi.single j a = Pi.single j (c * a) := by
  ext i
  rw [mv_apply, h, Pi.single_apply]
  split_ifs <;> simp

theorem key (hm : MatApi R n) (h : m < n) (g : GL (Fin m) R) (y u : GL (Fin n) R) (t' : Fin n → Rˣ) (a : Rˣ)
    (hy : IsUnipotentTrivialColumns₂ (m + 1) y) :
    (blockScalarDiagonal n (a * t' ⟨m, h⟩)⁻¹ * (y * up h.le g * (dg fun i => if i.val < m then 1 else t' i) * u) : GL (Fin n) R).inv *ᵥ
      Pi.single ⟨m, h⟩ 1 = u.inv *ᵥ Pi.single ⟨m, h⟩ a.val := by
  set j : Fin n := ⟨m, h⟩ with hj
  set W : GL (Fin n) R := blockScalarDiagonal n (a * t' j)⁻¹ * (y * up h.le g * (dg fun i => if i.val < m then 1 else t' i) * u) with hW
  have e : W.val *ᵥ (u.inv *ᵥ Pi.single j a.val) = Pi.single j 1 := by
    rw [hW]
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [mulVec_mulVec _ u.val u.inv, u.val_inv, one_mulVec]
    rw [mv_single _ j (t' j).val a.val, mv_single _ j 1, mv_single _ j 1, mv_single _ j ((a * t' j)⁻¹).val]
    · congr 1
      rw [one_mul, one_mul, mul_comm (t' j).val, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    · intro i
      simp only [blockScalarDiagonal, diagonal_apply, Fin.is_lt, if_true]
    · intro i
      by_cases hij : i = j
      · rw [hij]; exact hy.1 j j le_rfl
      · rw [hy.2 i j (by simp [hj]) hij, if_neg hij]
    · intro i
      rw [(hm.up m h.le g).2.2.2.2 i j, dif_neg (by simp [hj])]
    · intro i
      simp only [dg, diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]
  rw [← e, mulVec_mulVec, W.inv_val, one_mulVec]
end pure

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem norm_archAddChar_eq_one (x : EE k) : ‖ee x‖ = 1 := by
  unfold ee
  have : (2 * Real.pi * I * (Algebra.trace ℝ (EE k) x : ℂ)) = ((2 * Real.pi * Algebra.trace ℝ (EE k) x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_psi (x : Ad k) : ‖psi x‖ = 1 := by
  unfold psi; split_ifs
  · exact norm_archAddChar_eq_one _
  · simp

theorem ideleLogNorm_pow_eq_mul₂ (hl : IdeleLogNormProperties k) (a : (Ad k)ˣ) (e : ℕ) : ln (a ^ e) = e * ln a := by
  induction e with
  | zero => simp [IntegrabilityTorusMajorant.logNorm_one₄ hl]
  | succ e ih => rw [pow_succ, hl.mul, ih]; push_cast; ring

theorem logNormDet_scalar₃ (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (z : (Ad k)ˣ) : lnd (blockScalarDiagonal n z : G k n) = n * ln z := by
  rw [hm.dg.2.2.1 n z, IntegrabilityTorusMajorant.logNormDet_diagonal_eq_sum hl hm]
  simp

theorem infinitePart_inv_apply_of_infiniteComponent_eq_one (y : G k n) (hy : glInfiniteComponent y = 1) (a b : Fin n) : pinf (y.inv a b) = if a = b then 1 else 0 := by
  have h1 : glInfiniteComponent y⁻¹ = 1 := by rw [map_inv, hy, inv_one]
  have := congrArg (fun g : GL (Fin n) (EE k) => g.val a b) h1
  change pinf (y⁻¹.val a b) = (1 : Matrix (Fin n) (Fin n) (EE k)) a b at this
  rw [one_apply] at this
  exact this

theorem co_le [AdeleTopologyProperties k] (ha : St_avg) (hm : MatApi (Ad k) n) {c : k} (hc : CoefficientOperatorProperties k n c) (φ : G k n → ℂ) (B : ℝ) :
    ∀ (d p : ℕ), n ≤ p + 1 + d → ∀ x, (∀ y, IsUnipotentTrivialColumns₂ (p + 1) y → ‖φ (y * x)‖ ≤ B) → ‖co c p φ x‖ ≤ B := by
  intro d
  induction d with
  | zero =>
    intro p hp x hx
    rw [hc.top p φ (by omega)]; simpa using hx 1 (hm.zs _).1
  | succ d ih =>
    intro p hp x hx
    by_cases hpn : n ≤ p + 1
    · rw [hc.top p φ hpn]; simpa using hx 1 (hm.zs _).1
    · have h1 := hc.step (p + 1) φ (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h1
      rw [h1]; unfold RankinSelbergDefinitions.step
      refine (ha k (Fin (p + 1))).le _ B fun u => ?_
      rw [norm_mul, RCLike.norm_conj, norm_psi, mul_one]
      refine ih (p + 1) (by omega) _ fun y hy => ?_
      rw [← mul_assoc]
      exact hx _ ((hm.zs _).2.1 _ _ (unipotentStep_mono (by omega) hy) (hm.col _ _ 0).1)

end GeneralLinearForms.Proofs₂.TestFunctionDecay
