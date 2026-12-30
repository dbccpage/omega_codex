import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.DefsKey
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

section generic
variable {R Γ I A : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A]

abbrev restrictToSubgroup (Φ : Sys R Γ I A) (Δ : Subgroup Γ) : Sys R Δ I A := Φ.res Δ.subtype

abbrev conjMap (Φ : Sys R Γ I A) (Δ : Subgroup Γ) (z : Γ) : (restrictToSubgroup Φ Δ).Ch →ₗ[R] (restrictToSubgroup Φ Δ).Ch :=
  (restrictToSubgroup Φ Δ).map (restrictToSubgroup Φ Δ) (Φ.act z) (Φ.ρ z)

def KillsBy {Γ' : Type} (Ψ : Sys R Γ' I A) (T : Ψ.Ch →ₗ[R] Ψ.Ch) (c : R) (e : ℕ) : Prop :=
  ∀ x : Ψ.Ch, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = ((T - c • LinearMap.id : Module.End R Ψ.Ch) ^ e) x

def HBound {Γ' : Type} (Ψ : Sys R Γ' I A) (L : ℕ) : Prop :=
  ∀ n : ℤ, (L : ℤ) < n → ∀ x ∈ DifferentialGrading.X (M := Ψ.Ch) n, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = x

end generic

variable {N : ℕ} {K : Type} [Field K] [NumberField K]

def rad (F : CoordSubspace K N) : Subgroup (par F) where
  carrier := {γ | (∀ x ∈ F, (γ : GeneralLinearOver K N).1.mulVec x = x) ∧ ∀ x, (γ : GeneralLinearOver K N).1.mulVec x - x ∈ F}
  mul_mem' := by
    rintro a b ⟨a1, a2⟩ ⟨b1, b2⟩
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · simp only [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, b1 x hx, a1 x hx]
    · simp only [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
      have h := a1 _ (b2 x)
      rw [Matrix.mulVec_sub] at h
      have e : (a : GeneralLinearOver K N).1.mulVec ((b : GeneralLinearOver K N).1.mulVec x) - x =
          ((a : GeneralLinearOver K N).1.mulVec ((b : GeneralLinearOver K N).1.mulVec x) - (a : GeneralLinearOver K N).1.mulVec x) + ((a : GeneralLinearOver K N).1.mulVec x - x) := by abel
      rw [e, h]
      exact F.add_mem (b2 x) (a2 x)
  one_mem' := ⟨fun x _ => by simp, fun x => by simp⟩
  inv_mem' := by
    rintro a ⟨a1, a2⟩
    have li : ∀ y, (a⁻¹ : par F).1.1.mulVec ((a : GeneralLinearOver K N).1.mulVec y) = y := fun y => by
      rw [Matrix.mulVec_mulVec]; simp
    have ri : ∀ y, (a : GeneralLinearOver K N).1.mulVec ((a⁻¹ : par F).1.1.mulVec y) = y := fun y => by
      rw [Matrix.mulVec_mulVec]; simp
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · have := li x; rw [a1 x hx] at this; exact this
    · have h := a1 _ (a2 ((a⁻¹ : par F).1.1.mulVec x))
      rw [ri, Matrix.mulVec_sub, ri] at h
      have e : (a⁻¹ : par F).1.1.mulVec x - x = -((a : GeneralLinearOver K N).1.mulVec x - x) := by
        rw [h]; abel
      rw [e]
      exact F.neg_mem (a2 x)

abbrev chi {M : ℕ} {R : Type} [CommRing R] (S : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M K) (I₀ : Pos K) (u : Kˣ) : R :=
  ∏ j, (δ j (part {v ∈ S | j.1 ∈ I₀ v ∧ ¬ B.Has v j} (princ u)) : R)

end ArtinAllFieldsProofs.StrataBlockAnnihilation
