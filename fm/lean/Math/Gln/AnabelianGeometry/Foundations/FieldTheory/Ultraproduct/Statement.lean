import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ)

def U1 : Prop :=
  ∀ (k : ℕ → Type) [∀ i, Field (k i)], (∀ i, IsAlgClosed (k i)) → IsAlgClosed (UP U k)

def U1c : Prop :=
  ∀ (k : ℕ → Type) [∀ i, Field (k i)] (p : ℕ), (∀ i, CharP (k i) p) → CharP (UP U k) p

def U2 : Prop :=
  ∀ (k L : ℕ → Type) [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)]
    (V : ∀ i, Submodule (k i) (L i)) (r : ℕ),
    (∀ᶠ i in (U : Filter ℕ), FiniteDimensional (k i) (V i) ∧ Module.finrank (k i) (V i) = r) →
    ∃ W : Submodule (UP U k) (UP U L),
      (W : Set (UP U L)) = {x | ∃ f : ∀ i, L i, mk U f = x ∧ ∀ᶠ i in (U : Filter ℕ), f i ∈ V i} ∧
      FiniteDimensional (UP U k) W ∧ Module.finrank (UP U k) W = r

def U8 : Prop :=
  (U : Filter ℕ) ≤ Filter.cofinite → ∀ (X : ℕ → Type) [∀ i, Nonempty (X i)] (Z : ∀ i, Set (X i)),
    (∀ N : ℕ, ∀ᶠ i in (U : Filter ℕ), (N : ℕ∞) ≤ (Z i).encard) →
    ∀ c : ℕ → ∀ i, X i, ∃ z : ∀ i, X i, (∀ᶠ i in (U : Filter ℕ), z i ∈ Z i) ∧
      ∀ n, ¬ ∀ᶠ i in (U : Filter ℕ), z i = c n i

end UltralimitFunctionField
end G
end PadicSections
