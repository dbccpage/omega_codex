import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
def Im {R G V : Type} [CommRing R] [Group G] [AddCommGroup V] [Module R V] (ρ : Representation R G V) {n : ℕ} (H : Fin n → Subgroup G) (U : Fin n → Submodule R V) : Prop :=
  (∀ i, ∀ g ∈ H i, (U i).map (ρ g) ≤ U i) ∧ DirectSum.IsInternal fun x : (i : Fin n) × (G ⧸ H i) => (U x.1).map (ρ x.2.out)
def M1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [Finite G], Group.IsNilpotent G → ∃ (n : ℕ) (H : Fin n → Subgroup G) (χ : Fin n → G → PadicAlgClosureIntegers₅ l) (e : Fin n → G → PadicAlgClosureIntegers₅ l) (m : ℕ), (∀ i, IsMultiplicativeOn₄ (H i) (o1 (χ i))) ∧
  ∀ (R V : Type) [CommRing R] [Algebra (PadicAlgClosureIntegers₅ l) R] [AddCommGroup V] [Module R V] (ρ : Representation R G V) (u : R), u * (Nat.card G : R) ^ m = 1 →
    Im ρ H (fun i => LinearMap.range (∑ᶠ g, algebraMap _ R (e i g) • ρ g)) ∧ ∀ i, ∀ h ∈ H i, ρ h * ∑ᶠ g, algebraMap _ R (e i g) • ρ g = algebraMap _ R (χ i h) • ∑ᶠ g, algebraMap _ R (e i g) • ρ g
def M0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [Finite G] (V : Type) [AddCommGroup V] [Module (PadicAlgClosure₃ l) V] [Module.Finite (PadicAlgClosure₃ l) V] (ρ : Representation (PadicAlgClosure₃ l) G V), Group.IsNilpotent G →
  ∃ (n : ℕ) (H : Fin n → Subgroup G) (U : Fin n → Submodule (PadicAlgClosure₃ l) V), Im ρ H U ∧ ∀ i, Module.finrank (PadicAlgClosure₃ l) (U i) = 1
def M5 : Prop := ∀ (R G : Type) [CommRing R] [Group G] (H : Subgroup G) d (f : MatrixValuedFunction G R d) (ρ : Representation R H (Fin d → R)) (n : ℕ) (H' : Fin n → Subgroup G) (U : Fin n → Submodule R (Fin d → R))
  (e : Fin n → ℕ) (b : ∀ i, Module.Basis (Fin (e i)) R (U i)) (M : ∀ i, MatrixValuedFunction G R (e i)), (∀ g v, ρ g v = (f g.1).mulVec v) → (∀ i, (H' i).relIndex H ≠ 0) → Im ρ (fun i => (H' i).subgroupOf H) U →
  (∀ i (g : H), g.1 ∈ H' i → ∀ a, ρ g (b i a) = ∑ c, M i g.1 c a • (b i c : Fin d → R)) → ∀ d' (W : MatrixValuedFunction G R d'), IsMultiplicativeOn₄ H W → ∀ g : H, k2 f W g = ∏ i, ik (H' i) H (k2 (M i) W) g
def ImprimitivityImplication : Prop := M0 → M1
def MonomialityImplication : Prop := M1 → M5 → Monomiality
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
