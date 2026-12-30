import Mathlib
import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped TensorProduct Quaternion
noncomputable section
namespace QuaternionJacquetLanglands.M
variable (F : Type) [Field F] [NumberField F]
abbrev FiniteAdeles := FiniteAdeleRing (𝓞 F) F
abbrev FiniteAdelicGLTwo := GL (Fin 2) (FiniteAdeles F)
def finiteAdelicInclusionGL2 : FiniteAdelicGLTwo F →* GT.G F := GT.emb
  { toFun := fun x => (0, x)
    map_zero' := rfl
    map_add' := fun _ _ => Prod.ext (add_zero _).symm rfl
    map_mul' := fun _ _ => Prod.ext (mul_zero _).symm rfl }
variable {F}
def Smooth {H : Type} [Group H] (i : FiniteAdelicGLTwo F →* H) (f : H → ℂ) : Prop := IsOpen {k | ∀ g, f (g * i k) = f g}
def IsHolomorphicWeightTwoAt (φ : GT.G F → ℂ) (w : InfinitePlace F) (hw : w.IsReal) : Prop :=
  let j := GT.jInf w (ringEquivRealOfIsReal hw)
  GT.SmoothAt j φ ∧ (∀ (θ : ℝ) g, φ (g * j (GT.ex !![0, 1; -1, 0] θ)) = exp (2 * θ * I) * φ g) ∧
    (∀ g, GT.lie j !![1, 0; 0, -1] φ g = I * GT.lie j !![0, 1; 1, 0] φ g) ∧ ∀ z g, φ (g * j (GT.diag z z)) = φ g
variable (F) in
def S2 : Submodule ℂ (GT.G F → ℂ) :=
  Submodule.span ℂ {φ | GT.IsCusp φ ∧ Smooth (finiteAdelicInclusionGL2 F) φ ∧ ∀ w hw, IsHolomorphicWeightTwoAt φ w hw}
variable {D : Type} [DivisionRing D] [Algebra F D] (e : FiniteAdeles F ⊗[F] D ≃ₐ[FiniteAdeles F] Matrix (Fin 2) (Fin 2) (FiniteAdeles F))
def QuaternionicForms : Submodule ℂ (FiniteAdelicGLTwo F → ℂ) := Submodule.span ℂ {f | Smooth (MonoidHom.id _) f ∧
  ∀ (d : D) (γ : FiniteAdelicGLTwo F), γ.val = e (1 ⊗ₜ d) → ∀ g, f (γ * g) = f g}
def QuaternionicNormForms : Submodule ℂ (FiniteAdelicGLTwo F → ℂ) := QuaternionicForms e ⊓ Submodule.span ℂ {f | ∀ g g' : FiniteAdelicGLTwo F, g.val.det = g'.val.det → f g = f g'}
def JacquetLanglandsWeightTwo : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D : Type) [DivisionRing D] [Algebra F D]
  [Algebra.IsCentral F D] (e : FiniteAdeles F ⊗[F] D ≃ₐ[FiniteAdeles F] Matrix (Fin 2) (Fin 2) (FiniteAdeles F)), 1 < Module.finrank ℚ F →
  (∀ τ : F →+* ℝ, ∃ ψ : D →+* ℍ[ℝ], ∀ a, ψ (algebraMap F D a) = τ a) →
  (∃ T : S2 F →ₗ[ℂ] (FiniteAdelicGLTwo F → ℂ), Function.Injective T ∧ Disjoint (LinearMap.range T) (QuaternionicNormForms e) ∧
    LinearMap.range T ⊔ QuaternionicNormForms e = QuaternionicForms e ∧
    ∀ (φ φ' : S2 F) h, (∀ g, φ'.1 g = φ.1 (g * finiteAdelicInclusionGL2 F h)) → ∀ x, T φ' x = T φ (x * h)) ∧
  ∀ (A : QuaternionicForms e →ₗ[ℂ] QuaternionicForms e), (∀ (f f' : QuaternionicForms e) h, (∀ x, f'.1 x = f.1 (x * h)) → ∀ x, (A f').1 x = (A f).1 (x * h)) →
    ∀ W : Submodule ℂ (FiniteAdelicGLTwo F → ℂ), (∀ f ∈ W, ∀ h, (fun x => f (x * h)) ∈ W) → ∀ f : QuaternionicForms e, f.1 ∈ W → (A f).1 ∈ W
end QuaternionJacquetLanglands.M
