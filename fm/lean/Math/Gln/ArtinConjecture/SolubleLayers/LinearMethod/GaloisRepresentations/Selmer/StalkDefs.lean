import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Defs
noncomputable section
namespace ArtinSoluble.L.Rep
open ArtinSoluble.R TensorProduct Bundle
variable {R ℭ P G ι : Type} [CommRing R] [CommRing ℭ] [Algebra R ℭ] [Group G] [Preorder ι] {u : R} {X Y : Cplx ℭ G ι}
  (loc : X.Hom Y) (L : ι) {E : Type} [AddCommGroup E] [Module ℭ E]

variable (X) in
def IsCob (x : X.C1.obj L ⊗[ℭ] E) : Prop := ∃ y, (X.d0.app L).rTensor E y = x

variable (X) in
def ProdInj : Prop :=
  ∀ (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module ℭ (M n)] (x : X.C1.obj L ⊗[ℭ] ∀ n, M n),
    (X.d1.app L).rTensor _ x = 0 → (∀ n, IsCob X L ((LinearMap.proj n).lTensor _ x)) → IsCob X L x

def Stalk (W Z : Bundle u P G) (N : Subgroup G) (Q : Finset P) (T : Submonoid R) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module R E] [Module ℭ E] [IsScalarTower R ℭ E] m, Lives u m T E →
    Function.Injective ((X.d0.app L).rTensor E) ∧ Function.Injective ((Y.d0.app L).rTensor E) ∧
    ∀ v : P ⊕ P → G → E, W.Mem N Q v → (∀ q g, v (.inl q) g = 0) → ∃ x, (X.d1.app L).rTensor E x = 0 ∧
      (∀ g (σ : E →ₗ[ℭ] E), push σ (act g v) = v → IsCob X L (TensorProduct.map (X.C1.ρ L g) σ x - x)) ∧
      ∀ (E' : Type) [AddCommGroup E'] [Module R E'] [Module ℭ E'] [IsScalarTower R ℭ E'], Lives u m T E' → ∀ φ : E →ₗ[ℭ] E',
        (∀ L' (l : L ≤ L'), IsCob X L' (TensorProduct.map (X.C1.res l) φ x) → push φ v = 0) ∧
        (Z.Mem N Q (push φ v) → IsCob Y L (TensorProduct.map (loc.f1.app L) φ x))

end ArtinSoluble.L.Rep
