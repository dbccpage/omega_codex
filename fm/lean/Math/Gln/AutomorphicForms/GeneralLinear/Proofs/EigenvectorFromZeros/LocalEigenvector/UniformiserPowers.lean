import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.CentralAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalRayVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem firstSeries_localCompactInvariance (hpR : St_hpR) (X : Dat k m) (hX : X.Bas) : IsSmallerCompactInvariant X.v X.A := by
  intro κ hκ g
  obtain ⟨C, h⟩ := hpR k m X.v X.ϖ hX.unif
  unfold Dat.A
  congr 1; funext j
  obtain ⟨μ, μ', -, -, -, -, hF⟩ := h j
  rw [(hF X.Φ hX.kH).1 κ hκ g]

theorem partialScalar_one_eq_blockEmbed (hm : St_mat) {R : Type} [CommRing R] (t : Rˣ) :
    (blockScalarDiagonal 1 t : GL (Fin (m + 1 + 1)) R) = up (m + 1).le_succ (blockScalarDiagonal 1 t) := by
  apply Units.ext
  ext i j
  rw [((hm R (m + 1 + 1)).up (m + 1) (m + 1).le_succ (blockScalarDiagonal 1 t)).2.2.2.2 i j]
  show (diagonal fun a : Fin (m + 1 + 1) => if a.val < 1 then (t : R) else 1) i j =
    if e : i.val < m + 1 ∧ j.val < m + 1 then (diagonal fun a : Fin (m + 1) => if a.val < 1 then (t : R) else 1) ⟨i, e.1⟩ ⟨j, e.2⟩
      else if i = j then 1 else 0
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, if_pos rfl]
    by_cases h2 : i.val < m + 1 ∧ i.val < m + 1
    · rw [dif_pos h2, Matrix.diagonal_apply_eq]
    · rw [dif_neg h2, if_neg]
      intro h1; exact h2 ⟨by omega, by omega⟩
  · rw [Matrix.diagonal_apply_ne _ hij, if_neg hij]
    split_ifs with h2
    · rw [Matrix.diagonal_apply_ne]
      intro h; exact hij (Fin.ext (by simpa using h))
    · rfl

theorem partialScalar_one_mem_maximalCompact (hc : AdelicGLComponentProperties k n) (v : Pl k) (e : (v.adicCompletion k)ˣ) (he : ‖e.val‖ = 1) : blockScalarDiagonal 1 e ∈ KO v n := by
  rw [hc.ko]
  have he' : ‖(↑e⁻¹ : v.adicCompletion k)‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, he, inv_one]
  intro a b
  constructor
  · show ‖(diagonal fun a : Fin n => if a.val < 1 then (e : v.adicCompletion k) else 1) a b‖ ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs <;> simp [he]
  · show ‖(diagonal fun a : Fin n => if a.val < 1 then (↑e⁻¹ : v.adicCompletion k) else 1) a b‖ ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact he'.le
    · simp
    · simp

theorem tw (hm : St_mat) (v : Pl k) (ϖ t e : (v.adicCompletion k)ˣ) (j : ℕ) (ht : t = ϖ ^ (j : ℤ) * e) (l₀ : Fin (m + 1) → ℤ) :
    finitePlaceEmbedding v (blockScalarDiagonal 1 t : GL (Fin (m + 1 + 1)) (v.adicCompletion k)) * pw v ϖ l₀ =
      pw v ϖ (fun i => l₀ i + if i = 0 then (j : ℤ) else 0) * uh (finitePlaceEmbedding v (blockScalarDiagonal 1 e)) := by
  unfold pw
  rw [partialScalar_one_eq_blockEmbed hm, ← blockEmbed_localInclusion, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  congr 2
  rw [(hm _ (m + 1)).dg.2.2.1 1 t, (hm _ (m + 1)).dg.2.2.1 1 e, ← (hm _ (m + 1)).dg.1, ← (hm _ (m + 1)).dg.1]
  congr 1
  funext i
  simp only [Pi.mul_apply]
  by_cases h : i = 0
  · subst h
    simp only [Fin.val_zero, zero_lt_one, if_true]
    rw [ht, _root_.zpow_add]; ac_rfl
  · have : ¬ i.val < 1 := fun h' => h (Fin.ext (by simpa using h'))
    simp only [this, h, if_false, add_zero, one_mul, mul_one]

theorem unit_of (hb : AdeleComponentProperties k) (hq : NumberFieldPlaces.St_q1) (v : Pl k) (ϖ t : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (j : ℕ)
    (ht : Valued.v t.val = WithZero.exp (-(j : ℤ))) : ∃ e : (v.adicCompletion k)ˣ, ‖e.val‖ = 1 ∧ t = ϖ ^ (j : ℤ) * e := by
  refine ⟨(ϖ ^ (j : ℤ))⁻¹ * t, ?_, by rw [mul_inv_cancel_left]⟩
  have h1 : ‖t.val‖ = q v ^ (-(j : ℤ)) := ((hb.nrm v t.val).2.1 j).1 ht
  have h2 : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
  have q0 : q v ≠ 0 := by have := (hq k).1 v; linarith
  rw [Units.val_mul, norm_mul, h1, Units.val_inv_eq_inv_val, norm_inv, Units.val_zpow_eq_zpow_val, norm_zpow, h2,
    ← _root_.zpow_mul, neg_one_mul, ← _root_.zpow_neg, neg_neg, ← zpow_add₀ q0]
  simp

end GeneralLinearForms.Proofs₂.LocalRayVector
