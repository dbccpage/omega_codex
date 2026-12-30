import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y C : SmallScheme₂}
section wt
variable {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem exists_wt (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (x : Sp Ω ⟶ X) : ∃ m, IsWt φ τ x m := exists_wt' hφ τ x
theorem IsWt.unique (hφ : φ.IsPush) {x : Sp Ω ⟶ X} {m m' : (Sp Ω ⟶ C) → Λ} (h : IsWt φ τ x m) (h' : IsWt φ τ x m')
    (z : Sp Ω ⟶ C) (hz : z ≫ c = x) : m z = m' z := IsWt.unique' hφ h h' z hz
theorem IsTr.isWt [Etale c] (h : IsTr φ τ) (x : Sp Ω ⟶ X) : IsWt φ τ x fun _ => 1 := IsTr.isWt' h _
theorem IsWt.bc {X' C' : SmallScheme₂} {g : X' ⟶ X} {g' : C' ⟶ C} {c' : C' ⟶ X'} {P' : D Λ X'} {φ' : DerivedArrowOver c' 0 (done Λ C') P'}
    {χ : DerivedArrowOver g 0 P' P} (hb : IsBC φ' φ (DerivedArrowOver.u g') χ) {τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P'}
    (hτ : τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0) (x : Sp Ω ⟶ X') (m : (Sp Ω ⟶ C) → Λ) :
    IsWt φ τ (x ≫ g) m ↔ IsWt φ' τ' x fun z => m (z ≫ g') := by apply IsWt.bc' <;> assumption
theorem trL_baseChange (hφ : φ.IsPush) {X' C' : SmallScheme₂} {g : X' ⟶ X} {g' : C' ⟶ C} {c' : C' ⟶ X'} {P' : D Λ X'}
    {φ' : DerivedArrowOver c' 0 (done Λ C') P'} (hφ' : φ'.IsPush) {χ : DerivedArrowOver g 0 P' P} (hb : IsBC φ' φ (DerivedArrowOver.u g') χ)
    {τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P'} (hτ : τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0) (n : ℤ) (y : EtaleHypercohomology (done Λ C) n) :
    puL Λ g n (trL hφ τ n y) = trL hφ' τ' n (puL Λ g' n y) := by apply puL_trL_eq_trL_puL <;> assumption
omit [IsFinite c] in
theorem trL_projection_formula (hφ : φ.IsPush) {i j m : ℤ} (h : i + j = m) (y : EtaleHypercohomology (done Λ C) i) (x : EtaleHypercohomology (done Λ X) j) :
    trL hφ τ m (y.comp (puL Λ c j x) (𝟙 C) m) = (trL hφ τ i y).comp x (𝟙 X) m := by apply trL_comp_puL_projection
end wt
theorem puL_comp {Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) (x : EtaleHypercohomology (done Λ Z) n) :
    puL Λ (f ≫ g) n x = puL Λ f n (puL Λ g n x) := by apply puL_comp'
theorem puL_id (n : ℤ) (x : EtaleHypercohomology (done Λ X) n) : puL Λ (𝟙 X) n x = x := by apply puL_id'
theorem puL_mul (f : X ⟶ Y) {i j m : ℤ} (h : i + j = m) (x : EtaleHypercohomology (done Λ Y) i) (y : EtaleHypercohomology (done Λ Y) j) :
    puL Λ f m (x.comp y (𝟙 Y) m) = (puL Λ f i x).comp (puL Λ f j y) (𝟙 X) m := by apply puL_mul'
end EtaleCohomologyTheory
