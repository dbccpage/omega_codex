import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.DecompositionGroupClosed
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace SenTheoryCharts
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {E m n : Type} [Group E] [TopologicalSpace E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def operatorComparedAlongFamilyAtEveryPrime (B : Set E) (𝓑 : Set (Set E)) (r : E → padicAbsGaloisGroup p) (ρ : E → Matrix n n ℚ_[p]) : Prop :=
  ∃ Θ, EventuallyMatrixRelation B r ρ (SenExponentialRelationAtEveryPrime Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
    EventuallyMatrixRelation B r ρ fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ B' ∈ 𝓑, ∀ Ξ, EventuallyMatrixRelation B' r ρ (SenExponentialRelationAtEveryPrime Ξ) →
    ∀ Φ, IsHiggsFieldIndependent {A | ∀ e, Commute A (ρ e)} Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2

theorem se_submatrix_atEveryPrime (e : m ≃ n) (Θ : Matrix n n ℂ_[p]) (c P P') (h : SenExponentialRelationAtEveryPrime Θ c P P') : SenExponentialRelationAtEveryPrime (Θ.submatrix e e) c (P.submatrix e e) (P'.submatrix e e) := fun l a b => by
  rw [h l a b, ← submatrix_mul_equiv _ _ _ e, submatrix_exp_equiv]; rfl

theorem operatorComparedAlongFamily_submatrix_atEveryPrime (e : m ≃ n) {B : Set E} {𝓑} {r : E → padicAbsGaloisGroup p} {ρ : E → Matrix n n ℚ_[p]} {ρ' : E → Matrix m m ℚ_[p]} (h : ∀ s, ρ' s = (ρ s).submatrix e e) :
    operatorComparedAlongFamilyAtEveryPrime B 𝓑 r ρ → operatorComparedAlongFamilyAtEveryPrime B 𝓑 r ρ' := fun ⟨Θ, a, b, c⟩ => by
  have h' : ∀ s, ρ s = (ρ' s).submatrix e.symm e.symm := fun s => by simp [h]
  refine ⟨Θ.submatrix e e, nv_submatrix e h (se_submatrix_atEveryPrime e Θ) a, fun w P k => nv_submatrix e h (fun c P P' k => ?_) (b (w ∘ e.symm) (reindexGL e.symm P) ?_), fun B' hB Ξ k Φ l => ?_⟩
  · rw [k, ← submatrix_mul_equiv _ _ _ e, submatrix_diagonal_equiv]; simp [Function.comp_def]
  · have := congrArg (·.submatrix e.symm e.symm) k
    simp only [← submatrix_mul_equiv _ _ _ e.symm, submatrix_diagonal_equiv, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at this
    exact this
  · have := c B' hB _ (nv_submatrix e.symm h' (se_submatrix_atEveryPrime e.symm Ξ) k) (MvPolynomial.rename (Prod.map e e) Φ) fun T θ u v w => by
      simp only [MvPolynomial.eval_rename]
      refine l (T.submatrix e e) (θ.submatrix e e) ((charpoly_reindex e.symm T).trans (u.trans (charpoly_reindex e.symm Θ).symm)) (fun A hA => ?_) ?_
      · have := v (A.submatrix e.symm e.symm) fun s => h' s ▸ commute_submatrix_equiv e.symm (hA s)
        have q : (bc (A.submatrix e.symm e.symm)).submatrix e e = bc A := by ext; simp
        exact ⟨q ▸ commute_submatrix_equiv e this.1, q ▸ commute_submatrix_equiv e this.2⟩
      · rw [submatrix_mul_equiv, submatrix_mul_equiv, w]; rfl
    simpa [MvPolynomial.eval_rename, Function.comp_def] using this

end ProPGrothendieck.SurfaceGroupOuterActions.C
