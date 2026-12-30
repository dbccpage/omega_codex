import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Defs
noncomputable section
open PadicHodge
open scoped TensorProduct
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]

variable (K) in
def emb (s : Γ p) : Emb p K := (IsScalarTower.toAlgHom ℚ_[p] (Qp p) ℂ_[p]).comp (s.toAlgHom.comp K.val)

variable (K) in
def comm : Subgroup (Γ p) := ⁅K.fixingSubgroup, K.fixingSubgroup⁆

variable (K) in
structure IsCocycle (χ : Γ p → Qp p) (h : Γ p → ℂ_[p]) : Prop where
  mul : ∀ a ∈ K.fixingSubgroup, ∀ b ∈ K.fixingSubgroup, h (a * b) = h a + χ a * h b
  cont : ContinuousOn h K.fixingSubgroup

variable (K) in
def IsExp (z : P.Roots p) (χ : Γ p → Qp p) (s : Γ p) (k : ℤ) (h : Γ p → ℂ_[p]) : Prop :=
  1 ≤ k ∧ ∃ (μ : Γ p → (Qp p)ˣ) (c : Γ p → Qp p) (Ω : ℂ_[p]), (∀ g, μ g = χ g) ∧ P.wt μ s = k ∧
    IsExpAt z K.fixingSubgroup μ s c Ω ∧ ∀ g ∈ K.fixingSubgroup, h g = c g / Ω

structure IsSymbol (U : Unif p K) (g : K.fixingSubgroup) : Prop where
  frob : ∀ x : Qp p, ‖x‖ ≤ 1 → ‖g.1 (x ^ p ^ U.f) - x‖ < 1
  tower : ∀ (n : ℕ) (x : Qp p), (fun y : Qp p => (U.π : Qp p) * y + y ^ p ^ U.f)^[n] x = 0 → g.1 x = x

variable (K) in
structure Ab (𝒢 : Type) [CommGroup 𝒢] [TopologicalSpace 𝒢] where
  odd : p ≠ 2
  art : Kˣ →ₜ* 𝒢
  gal : K.fixingSubgroup →ₜ* 𝒢
  symbol : ∀ (U : Unif p K) g, IsSymbol U g → gal g = art (.mk0 U.π U.ne)
  artin_dense : DenseRange art
  gal_surj : Function.Surjective gal
  artin_universal : ∀ η : Kˣ →ₜ* (Qp p)ˣ, (∀ a, ‖(η a : Qp p) - 1‖ < 1) → ∃ χ : Char p 𝒢, χ.comp art = η
  gal_univ : ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (η : K.fixingSubgroup →ₜ* G),
    ∃ χ : 𝒢 →ₜ* G, χ.comp gal = η
  eps : Char p 𝒢
  eps_gal : ∀ g, eps (gal g) = epsL g.1
  epsArtin : ∀ (U : Unif p K) (a : K) (j : ℤ), ‖a‖ = ‖U.π‖ ^ j → eps.on art a = algChar 1 a / ((p : ℂ_[p]) ^ U.f) ^ j

namespace Ab
variable {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] (A : Ab K 𝒢)

open Classical in
def toGal (χ : Char p 𝒢) (g : Γ p) : Qp p := if h : g ∈ K.fixingSubgroup then χ (A.gal ⟨g, h⟩) else 1

def Reg (χ : Char p 𝒢) : Prop := χ ≠ 1 ∧ χ ≠ A.eps

structure IsFamCocycle (h : Char p 𝒢 → Γ p → ℂ_[p]) : Prop where
  cocycle : ∀ χ, IsCocycle K (A.toGal χ) (h χ)
  mem : ∀ g ∈ K.fixingSubgroup, (h · g) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)

structure Pres (n : ℕ) where
  rank : Module.finrank ℚ_[p] K = n
  x : Fin (n + 2) → Γ p
  x_mem : ∀ i, x i ∈ K.fixingSubgroup
  r : Char p 𝒢 → Fin (n + 2) → ℂ_[p]
  r_mem : ∀ i, (r · i) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)
  span_r : Submodule.span (iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (Set.range fun i => (r · i)) =
    Submodule.span (iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)) (Set.range fun (g : 𝒢) (χ : Char p 𝒢) => χ.toC g - A.eps.toC g)
  fox : Char p 𝒢 → Γ p → Fin (n + 2) → ℂ_[p]
  foxDerivative_mem : ∀ g i, (fox · g i) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)
  foxDerivative_generator : ∀ χ i, fox χ (x i) = Pi.single i 1
  iff : ∀ χ h, IsCocycle K (A.toGal χ) h ↔ r χ ⬝ᵥ (h ∘ x) = 0 ∧ ∀ g ∈ K.fixingSubgroup, h g = fox χ g ⬝ᵥ (h ∘ x)

variable {A} in
def Pres.IsWedge {n : ℕ} (R : A.Pres n) (χ : Char p 𝒢) (h : Fin n → Γ p → ℂ_[p]) (c : ℂ_[p]) : Prop := ∀ u,
  (Matrix.of (Matrix.vecCons u (Matrix.vecCons (fun j => (A.toGal χ (R.x j) : ℂ_[p]) - 1) fun i => h i ∘ R.x))).det =
    c * (R.r χ ⬝ᵥ u)

end Ab
end ArtinSoluble.C.Rec
