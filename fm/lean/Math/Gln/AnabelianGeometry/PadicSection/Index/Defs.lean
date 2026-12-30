import Gln.AnabelianGeometry.PadicSection.Index.LocalDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Index
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv)
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}

structure GaloisModel (Y : Cv (PadicAlgCl p)) where
  Γ : Subgroup (AbsGalois p)
  ρ : Γ →* RingAut Y.F
  isModel : Model ℚ_[p] Γ Y ρ

namespace GaloisModel
variable (M : GaloisModel Y)

theorem isOpen : IsOpen (M.Γ : Set (AbsGalois p)) := M.isModel.1

theorem map_algebraMap (γ : M.Γ) (c : PadicAlgCl p) :
    M.ρ γ (algebraMap (PadicAlgCl p) Y.F c) = algebraMap (PadicAlgCl p) Y.F (γ.1 c) :=
  M.isModel.2.1 γ c

def restrict (H : Subgroup (AbsGalois p)) (hle : H ≤ M.Γ) (hH : IsOpen (H : Set (AbsGalois p))) :
    GaloisModel Y where
  Γ := H
  ρ := M.ρ.comp (Subgroup.inclusion hle)
  isModel := ⟨hH, fun γ => M.isModel.2.1 (Subgroup.inclusion hle γ),
    fun f => (M.isModel.2.2 f).preimage (continuous_inclusion hle)⟩

def actPlace (γ : M.Γ) (V : Place (PadicAlgCl p) Y.F) : Place (PadicAlgCl p) Y.F :=
  ⟨V.1.comap (M.ρ γ⁻¹).toRingHom, fun c => by
    change M.ρ γ⁻¹ _ ∈ V.1
    rw [map_algebraMap]
    exact V.2.1 _, fun h => V.2.2 <| eq_top_iff.2 fun f _ => by
    obtain ⟨g, rfl⟩ := (M.ρ γ⁻¹).surjective f
    exact h.ge (ValuationSubring.mem_top g)⟩

def act (γ : M.Γ) : Dv (PadicAlgCl p) Y.F →+ Dv (PadicAlgCl p) Y.F :=
  Finsupp.mapDomain.addMonoidHom (M.actPlace γ)

def rationalDivisors : AddSubgroup (Dv (PadicAlgCl p) Y.F) where
  carrier := {D | ∀ γ, M.act γ D = D}
  zero_mem' _ := map_zero _
  add_mem' hD hE γ := by rw [map_add, hD γ, hE γ]
  neg_mem' hD γ := by rw [map_neg, hD γ]

def points : AddSubgroup (J Y) where
  carrier := {x | ∀ γ, aJ (M.ρ γ) x = x}
  zero_mem' _ := map_zero _
  add_mem' hx hy γ := by rw [map_add, hx γ, hy γ]
  neg_mem' hx γ := by rw [map_neg, hx γ]

def IsUnobstructed (x : J Y) : Prop := ∃ D ∈ M.rationalDivisors, Rep x D

structure IsCocycle (N : ℕ) (z : M.Γ → J Y) : Prop where
  torsion : ∀ σ, N • z σ = 0
  locallyConstant : IsLocallyConstant z
  map_mul : ∀ σ τ, z (σ * τ) = z σ + aJ (M.ρ σ) (z τ)

def IsKummerCocycle (N : ℕ) (z : M.Γ → J Y) : Prop :=
  ∃ D ∈ M.rationalDivisors, ∃ E, N • E - D ∈ PrincipalDivisors₂ Y ∧ ∀ γ, Rep (z γ) (M.act γ E - E)

def Orthogonal (e : J Y → J Y → PadicAlgCl p) (z z' : M.Γ → J Y) : Prop :=
  IsCoboundary M.Γ fun σ τ => e (z σ) (aJ (M.ρ σ) (z' τ))

structure IsUnipotent (n r : ℕ) : Prop where
  root : ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ n ∧ ∀ σ ∈ M.Γ, σ ζ = ζ
  torsion : ∀ γ : M.Γ, ∃ m : ℕ, ∀ x : J Y, n ^ r • x = 0 → aJ (M.ρ (γ ^ n ^ m)) x = x

end GaloisModel
end MainClauses.AnabelianReciprocity.PadicSection.Index
