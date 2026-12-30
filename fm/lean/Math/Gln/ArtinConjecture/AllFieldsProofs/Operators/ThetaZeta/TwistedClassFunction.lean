import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.KernelCochain
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ThetaMeasures.TwistedClassFunction
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Op
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K]
  [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)}
  [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A]
  {𝔰 : Stage Q K F} (τ : 𝔰.Twist Λ A) {S : Set (Pl K)}

theorem wild_sub (h : τ.IsGlobal S) : wild p K ⊆ S := fun v m => h.lt.1 (by rw [KernelFaces.wild_mul]; exact Or.inl m)

theorem isLev (h : τ.IsGlobal S) : IsLev p S := ⟨h.finite, wild_sub τ h⟩

theorem isTwFn (h : τ.IsGlobal S) {la : (Af K)ˣ → A} (hl : IsClassFn S la) : IsTwFn S τ.χ (la * τ.tame) := by
  refine ⟨hl.smooth.mul h.smooth, fun x u => ?_, fun x u hu => ?_⟩
  · have e : τ.ψ (part (wild p K) (princ u)) * τ.ψ (part (wild p K)ᶜ (princ u)) = 1 := by
      rw [← map_mul, part_mul_compl, h.princ]
    have e' := eq_inv_of_mul_eq_one_right e
    simp only [Pi.mul_apply, hl.princ, Stage.Twist.tame, map_mul, e', Stage.Twist.χ, MonoidHom.comp_apply, MonoidHom.inv_apply,
      Units.coeHom_apply, Units.val_mul]
    ring
  · have e : part (wild p K)ᶜ (part Sᶜ u) = part Sᶜ u := by
      rw [part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 (wild_sub τ h))]
    simp only [Pi.mul_apply, hl.unram x u hu, Stage.Twist.tame, map_mul, e, h.unram u hu, mul_one]

end ThetaMeasures.TwistedClassFunction
