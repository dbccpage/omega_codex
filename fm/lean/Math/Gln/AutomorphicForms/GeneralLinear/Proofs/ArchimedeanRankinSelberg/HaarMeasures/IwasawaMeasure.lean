import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegrationMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

instance m1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
instance m2 : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕜))
instance m3 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
instance m4 : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
instance sc : SecondCountableTopology (GL (Fin n) 𝕜) := Units.isEmbedding_embedProduct.secondCountableTopology
instance lc : LocallyCompactSpace (GL (Fin n) 𝕜) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace

theorem upperTriangular_iff_blockTriangular (p : GL (Fin n) 𝕜) : IsUpperTriangularGL p ↔ p.val.BlockTriangular id := ⟨fun h a b hab => h a b hab, fun h a b hab => h hab⟩

def UpperTriangularSubgroup₄ (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Subgroup (GL (Fin n) 𝕜) where
  carrier := {p | IsUpperTriangularGL p}
  mul_mem' := fun {a b} ha hb => (upperTriangular_iff_blockTriangular _).mpr (by rw [Units.val_mul]; exact ((upperTriangular_iff_blockTriangular a).mp ha).mul ((upperTriangular_iff_blockTriangular b).mp hb))
  one_mem' := (upperTriangular_iff_blockTriangular _).mpr (by rw [Units.val_one]; exact Matrix.blockTriangular_one)
  inv_mem' := fun {a} ha => (upperTriangular_iff_blockTriangular _).mpr (by
    rw [Matrix.coe_units_inv]
    haveI : Invertible a.val := a.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular ((upperTriangular_iff_blockTriangular a).mp ha))

theorem main : GodementJacquet.IntegrationFormulaCompactFactor → IwasawaDecompositionBounds₂ → St_hg → UpperTriangularMeasureProperties → IwasawaProductMeasureFormula := by
  intro hpk hiw hhg hhb 𝕜 _ _ _ μ hμ n ν hν
  obtain ⟨hc, h1, h2, h3, -⟩ := hiw 𝕜 n
  obtain ⟨g1, g2, g3, -, -⟩ := hhg 𝕜 μ hμ n
  obtain ⟨b1, b2, b3, b4⟩ := hhb 𝕜 μ hμ n
  let J : Subgroup (GL (Fin n) 𝕜) :=
    { carrier := {o | IsUnitaryGL o}
      mul_mem' := fun {a b} ha hb => (h2 a ha).2.2.2 b hb
      one_mem' := h1
      inv_mem' := fun {a} ha => (h2 a ha).2.2.1 }
  haveI := hν.1
  refine hpk (GL (Fin n) 𝕜) (mG μ n) (mB μ n) ν (UpperTriangularSubgroup₄ n 𝕜) J hc g2 b2 ?_ b3 hν.2.1 (fun κ hκ => ⟨(hν.2.2 κ hκ).1, (hν.2.2 κ hκ).2, (g3 κ).2⟩)
    (fun p hp => ⟨(g3 p).1, (b4 p hp).1, (b4 p hp).2⟩)
  intro g
  obtain ⟨y, t, o, hy, ho, hg, -⟩ := h3 g (∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun a b => by
    have e : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)) (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ a))
      exact Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun j _ => by positivity) (Finset.mem_univ b)
    exact ⟨by linarith [norm_nonneg (g.inv a b)], by linarith [norm_nonneg (g.val a b)]⟩)
  refine ⟨y * dg t, (UpperTriangularSubgroup₄ n 𝕜).mul_mem ?_ ?_, o, ho, hg⟩
  · intro a b hab
    rw [hy a b hab.le, if_neg (ne_of_gt hab)]
  · intro a b hab
    simp [dg, Matrix.diagonal_apply_ne _ (ne_of_gt hab)]

end GeneralLinearForms.Proofs₂.IwasawaIntegrationMeasure
