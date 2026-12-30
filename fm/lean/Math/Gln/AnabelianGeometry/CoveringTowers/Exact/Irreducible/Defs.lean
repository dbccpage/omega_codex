import Gln.AnabelianGeometry.CoveringTowers.Exact.Pairing.Duality

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Filter Matrix Module

variable {p g n : ℕ} [Fact p.Prime]

section Thin

variable {L : Type} (Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p))

def evaluation (x : L) : Z →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p := (LinearMap.proj x).comp Z.subtype

@[simp]
theorem evaluation_apply (x : L) (z : Z) : evaluation Z x z = z.1 x := rfl

def IsThin (b : ℕ) : Prop :=
  ∃ F : Finset (Z →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p), F.card ≤ b ∧
    ∀ x, evaluation Z x ∈ Submodule.span ℤ_[p] (F : Set (Z →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p))

end Thin

variable {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

abbrev magnusCentralizer (N : Subgroup Φ.group) [N.Normal] : Subgroup Φ.group :=
  magnusKernel Φ (derived Φ.kernel 1) ⊓ centralizerModulo Φ.kernel N

variable (V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p))

def DichotomyStep : Prop :=
  ∃ S₀ : Finset (DualModule Φ), ∀ ψ, Avoids ψ S₀ → ∀ᶠ h in atTop, ∀ D : RootTwist V₀ ψ h,
    ∃ (b : ℕ) (S : Finset (DualModule Φ)), ∀ (L : Subgroup Φ.group)
      (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), D.IsDeepTwist S σ →
      ∀ Z, IsStableSpace (magnusCentralizer D.level) σ Z →
        IsThin Z b ∨ finrank (PadicAlgCl p) (cocycleSpace σ) ≤ finrank (PadicAlgCl p) Z + b

def ThinStep : Prop :=
  ∃ S₀ : Finset (DualModule Φ), ∀ ψ, Avoids ψ S₀ → ∀ᶠ h in atTop, ∀ (D : RootTwist V₀ ψ h) (b : ℕ),
    ∃ S : Finset (DualModule Φ), ∀ (L : Subgroup Φ.group)
      (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), D.IsDeepTwist S σ →
      ∀ Z, IsStableSpace (magnusCentralizer D.level) σ Z → IsThin Z b →
        ∀ z ∈ Z, ∃ v, z = fun x => σ x *ᵥ v - v

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
