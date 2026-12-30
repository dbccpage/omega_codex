import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

def R1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p),
    (¬ IsUnit (p : TeichmullerWittSubring k om (Nat.card k)) ∧ ∀ x : TeichmullerWittSubring k om (Nat.card k), IsUnit x ∨ (p : TeichmullerWittSubring k om (Nat.card k)) ∣ x) ∧
    (∃ (f : ℕ) (b : Fin f → TeichmullerWittSubring k om (Nat.card k)), ∀ x : TeichmullerWittSubring k om (Nat.card k),
      ∃! a : Fin f → ℤ_[p], (x : PadicAlgCl p) = ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p)) ∧
    ∃ φ : TeichmullerWittSubring k om (Nat.card k) →+* k, Function.Surjective φ ∧
      RingHom.ker φ = Ideal.span {(p : TeichmullerWittSubring k om (Nat.card k))} ∧
      ∀ ρ : TeichmullerWittSubring k om (Nat.card k), Subring.closure {φ ρ} = ⊤ →
        Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ {(ρ : PadicAlgCl p)}) =
          TeichmullerWittSubring k om (Nat.card k)

end Hzk
end G
end PadicSections
