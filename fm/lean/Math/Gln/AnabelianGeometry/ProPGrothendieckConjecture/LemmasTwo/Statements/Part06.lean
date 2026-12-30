import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable {p : ℕ} [Fact p.Prime] {Ω Γ H : Type} [Field Ω] [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H]
def PowerIsIdempotentImage (ϖ : Γ → Ω → Ω) (η : Γ →* End ℂ_[p] H) : Prop := ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω')
  (ε : _) (d : ℕ) (T : Fin d → H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C), AbsoluteGenusZero.IsCurveMotiveRealization C ϖ η ⊥ ε (Set.range T) ∧ Injective fun v : Fin d → H => ∑ i, T i (v i)
variable (p) {K Q E : Type} [Field K] [Algebra K Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (𝓘 : Set (Set Q)) (j : Q →* E) (π : E →* (Ω ≃ₐ[K] Ω))
def NormalizerActionClause : Prop := ∀ (O : OpenSubgroup Q) (N : Subgroup E) (H : Submodule ℂ_[p] (O → ℂ_[p])) (η : N →* End ℂ_[p] H), (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) →
  (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ 𝓘} → (∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ → PowerIsIdempotentImage (fun e : N => π e) η
end
def QuotientCurves : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Γ H : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Group Γ] [TopologicalSpace Γ] [Pf Γ] [AddCommGroup H] [Module ℂ_[p] H] (Δ : Subgroup Γ) [Δ.Normal]
  (ϖ : Γ ⧸ Δ → Ω → Ω) (η : Γ ⧸ Δ →* End ℂ_[p] H), Nonempty (Ω →+* PadicAlgCl p) → IsClosed (Δ : Set Γ) → ϖ 1 = id → PowerIsIdempotentImage (fun e : Γ => ϖ e) (η.comp (QuotientGroup.mk' Δ)) → PowerIsIdempotentImage ϖ η
def LL : Prop := ForallMarkedExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => NormalizerActionClause p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom ↔ LocalExtensionCondition X
def N3 (h : ℕ) : Prop := ForallMarkedExtensions fun p _ g _ _ _ _ _ _ _ _ _ _ _ _ _ X => g = h → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom ↔ NormalizerActionClause p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom)
theorem n3_of {h : ℕ} (l : LL) (n : N2 h) : N3 h := fun p _ g k K Ω P E _ _ _ _ _ _ _ _ _ _ _ X a b e => (n p g k K Ω P E X a b e).trans (l p g k K Ω P E X a b).symm
def OfQ : Prop := QuotientCurves → LL
end ProPGrothendieck.MotivicMarkedExtensions
