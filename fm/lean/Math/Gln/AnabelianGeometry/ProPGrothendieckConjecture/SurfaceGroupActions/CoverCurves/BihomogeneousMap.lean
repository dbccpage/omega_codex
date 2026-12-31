import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.Pullback
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.Uniqueness

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open ProPGrothendieck.SeriesGrowthTranscendence
theorem bi_of_e2_eq_mul_e2_mulVec {D : Type} [Field D] [Infinite D] {h r : ℕ} (A : Matrix (Fin h) (Ix h) D) (F0 : MvPolynomial (Fin h ⊕ Fin h) D) (F : MvPolynomial (Ix h ⊕ Ix h) D) (c : D) :
    IsSymmetricBihomogeneous r F0 → F ≠ 0 → (∀ a b, e2 F a b = c * e2 F0 (A.mulVec a) (A.mulVec b)) → IsSymmetricBihomogeneous r F := by
  intro b n H
  have ev : ∀ (G : MvPolynomial (Ix h ⊕ Ix h) D) x, MvPolynomial.eval x G = e2 G (x ∘ .inl) (x ∘ .inr) := fun G x => by rw [e2, Sum.elim_comp_inl_inr]
  refine ⟨n, ?_, MvPolynomial.funext fun x => ?_⟩
  · let f : Fin h ⊕ Fin h → MvPolynomial (Ix h ⊕ Ix h) D := Sum.elim (fun j => ∑ i, MvPolynomial.C (A j i) * MvPolynomial.X (.inl i)) fun j => ∑ i, MvPolynomial.C (A j i) * MvPolynomial.X (.inr i)
    have : F = MvPolynomial.C c * MvPolynomial.aeval f F0 := MvPolynomial.funext fun x => by
      rw [ev, H, map_mul, MvPolynomial.eval_C, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, ← MvPolynomial.eval_assoc, e2]
      congr 3
      funext s
      cases s <;> simp [f, Matrix.mulVec, dotProduct]
    rw [this]
    refine (isWeightedHomogeneous_aeval₂ b.2.1 f fun i => ?_).C_mul c
    have hX := fun s (c : D) => (MvPolynomial.isWeightedHomogeneous_X D
      (Sum.elim (fun _ : Ix h => ((1, 0) : ℕ × ℕ)) fun _ : Ix h => (0, 1)) s).C_mul c
    cases i
    · exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => hX (.inl i) _
    · exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => hX (.inr i) _
  · rw [MvPolynomial.eval_rename, ev, ev, H, H, e2_comm_of_bi b]
    rfl
theorem bi_mvPolynomial_map {D E J : Type} [Field D] [Field E] (j : D →+* E) {r : ℕ} {F0 : MvPolynomial (J ⊕ J) D} : IsSymmetricBihomogeneous r F0 → IsSymmetricBihomogeneous r (MvPolynomial.map j F0) := bi_map j
end ProPGrothendieck.NodalCurveReduction
