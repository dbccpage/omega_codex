import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.AdjointIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition

theorem main : St_base → SliceMeasureIntegration → ConvolutionPairingAdjoint → SphericalHeckeGeneratorsCommute → InverseTransposeLongWeylRules → HeckeOperatorTranspose := by
  intro hb hz hs _ _ k _ _ _ m v ϖ i φ ψ hm hϖ hi h1 h2 h3 h4 hK
  have := (hz k m hm).1
  obtain ⟨U, hU1, hU2⟩ := hb.cos k v m i ϖ hϖ hi
  obtain ⟨U', hU1', hU2'⟩ := hb.cos k v m (m - i) ϖ hϖ (Nat.sub_le _ _)
  obtain ⟨f1, n1⟩ := count (q v) i U _ _ (fun I => (hU1 I).1) hU2
  obtain ⟨f2, n2⟩ := count (q v) (m - i) U' _ _ (fun I => (hU1' I).1) hU2'
  have nn : (MulAction.orbit (KO v m) ((blockScalarDiagonal i ϖ : GL (Fin m) _) : _ ⧸ KO v m)).ncard =
      (MulAction.orbit (KO v m) ((blockScalarDiagonal (m - i) ϖ : GL (Fin m) _) : _ ⧸ KO v m)).ncard := by
    have : ((MulAction.orbit (KO v m) ((blockScalarDiagonal i ϖ : GL (Fin m) _) : _ ⧸ KO v m)).ncard : ℝ) =
      (MulAction.orbit (KO v m) ((blockScalarDiagonal (m - i) ϖ : GL (Fin m) _) : _ ⧸ KO v m)).ncard := by rw [n1, n2, cnt_symm _ i hi]
    exact_mod_cast this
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
  have e : (blockScalarDiagonal m ϖ⁻¹ * blockScalarDiagonal (m - i) ϖ)⁻¹ * w = w * blockScalarDiagonal i ϖ := by
    rw [_root_.mul_inv_rev, z1, w2 _ (Nat.sub_le _ _), Nat.sub_sub_self hi]
  have L := sum_int v φ ψ (blockScalarDiagonal i ϖ) 1 f1
  have R := sum_int v ψ φ (blockScalarDiagonal (m - i) ϖ) (blockScalarDiagonal m ϖ⁻¹) f2
  simp only [map_one, mul_one, one_mul] at L
  rw [L, pure (KO v m) (blockScalarDiagonal i ϖ) (blockScalarDiagonal (m - i) ϖ) (blockScalarDiagonal m ϖ⁻¹) w (TranslatedPairingIntegral v φ ψ) (TranslatedPairingIntegral v ψ φ)
    (translatedPairingIntegral_biinvariant hs hm v φ ψ h1 h2 h3 h4 (fun x hx g => (hK x hx g).1) fun x hx g => (hK x hx g).2)
    (translatedPairingIntegral_biinvariant hs hm v ψ φ h3 h4 h1 h2 (fun x hx g => (hK x hx g).2) fun x hx g => (hK x hx g).1)
    (translatedPairingIntegral_swap_inv hs hm v φ ψ h1 h2 h3 h4) ce w1 e f1 f2 nn, ← R]
  exact integral_congr_ae (.of_forall fun g => mul_comm _ _)

end GeneralLinearForms.Proofs₂.HeckeOperatorAdjoint
