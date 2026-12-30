import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Defs

namespace ArthurParameters.Carrier
open RamanujanBound Variety
variable {k : Type} [Field k] (X : Variety k) (I : Ideal X.A) (H : X.G) (c : ℕ)

structure Flag where
  ι : Type
  s : ι → X.Form
  t : ι → Fin c → X.A
  mem (i j) : t i j ∈ X.deg (H + (s i).deg)
  cover {x} : x ∈ X.zeros I → IsMax x → ∃ i, (s i).val ∉ x.ideal
  cut {i x y} : x ∈ X.zeros I → IsMax x → (s i).val ∉ x.ideal → y ≤ x → (y ∈ X.zeros I ↔ ∀ j, t i j ∈ y.ideal)
  agree {i i' j x y} : x ∈ X.zeros I → IsMax x → (s i).val ∉ x.ideal → (s i').val ∉ x.ideal → y ≤ x → (∀ l < j, t i l ∈ y.ideal) →
    (s i').val * t i j - (s i).val * t i' j ∈ y.ideal

end ArthurParameters.Carrier
