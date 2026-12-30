import Mathlib
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ Matrix

def ga (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (k : ℕ) : Subgroup F :=
  ((⊤ : Subgroup F).lowerCentralSeries k).topologicalClosure

def DetectedByHeisenbergQuotients (l : ℕ) {F : Type} [Group F] [TopologicalSpace F] (c : F) : Prop :=
  ∀ χ : F → ZMod l, IsLocallyConstant χ → (∀ a b, χ (a * b) = χ a + χ b) → χ ≠ 0 → ∃ χ' z : F → ZMod l, IsLocallyConstant χ' ∧
    IsLocallyConstant z ∧ (∀ a b, χ' (a * b) = χ' a + χ' b ∧ z (a * b) = z a + z b + χ a * χ' b) ∧ z c ≠ 0

def PresentationProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Cv l), twHypS (∅ : Set (HPlace C.k C.L)) → ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F)
  (_ : IsTopologicalGroup F) (d : ℕ) (x : Fin d → F) (c : F) (r : F →* towerGaloisGroup₂ C.k C.L C.A l ∅), 3 ≤ d ∧ IsPresented l F x ∅ ∧ Continuous r ∧
    Function.Surjective r ∧ r.ker = (Subgroup.normalClosure {c}).topologicalClosure ∧ c ∈ ga F 1 ∧ DetectedByHeisenbergQuotients l c

def ClosedLowerCentralSeriesProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (d : ℕ) (x : Fin d → F), IsProP l F →
  Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F) → (⨅ k, ga F k) = ⊥ ∧ ∀ k, ∀ y ∈ ga F (k + 1), ∃ a : Fin d → F,
    (∀ i, a i ∈ ga F k) ∧ y⁻¹ * (List.ofFn fun i => a i * x i * (a i)⁻¹ * (x i)⁻¹).prod ∈ ga F (k + 2)

def LowerCentralSeriesAuxiliary : Prop := ∀ (l : ℕ) [Fact l.Prime] (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ_[l]), Aᵀ = -A → IsUnit A.det → ∃ (g : ℕ) (P : Matrix (Fin d) (Fin g × Bool) ℤ_[l]),
  d = 2 * g ∧ ∀ i j, A i j = ∑ k : Fin g, (P i (k, true) * P j (k, false) - P i (k, false) * P j (k, true))

def DegreeTwoCoordinates : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → F) (R : Set (FreeGroup ι)) (ω : Matrix ι ι ℤ_[l]),
  IsPresented l F x R → (R = ∅ ∧ ω = 0 ∨ ∃ (g : ℕ) (e : Fin g × Bool ≃ ι), R = {FreeGroup.map e (surfaceWord g)} ∧
    ω = ∑ k : Fin g, (single (e (k, true)) (e (k, false)) 1 - single (e (k, false)) (e (k, true)) 1)) →
  ∃ (ab : F → ι → ℤ_[l]) (z : Matrix ι ι ℤ_[l] → F → ℤ_[l]), Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧
    (∀ i, ab (x i) = Pi.single i 1) ∧ Function.Surjective ab ∧ (∀ y, ab y = 0 ↔ y ∈ ga F 1) ∧ (∀ B, (Bᵀ * ω).trace = 0 →
      Continuous (z B) ∧ (∀ i, z B (x i) = 0) ∧ ∀ a b, z B (a * b) = z B a + z B b + ab a ⬝ᵥ B *ᵥ ab b) ∧
    ∀ y ∈ ga F 1, (y ∈ ga F 2 ↔ ∀ B, (Bᵀ * ω).trace = 0 → z B y = 0)

def LowerCentralSeriesProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (d : ℕ) (x : Fin d → F) (c : F), IsPresented l F x ∅ → c ∈ ga F 1 → DetectedByHeisenbergQuotients l c →
  ∃ (g : ℕ) (x' : Fin g × Bool → F), d = 2 * g ∧ IsPresented l F x' ∅ ∧ FreeGroup.lift x' (surfaceWord g) = c

def FreeGroupAuxiliaryProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] g (x : Fin g × Bool → F), IsPresented l F x {surfaceWord g} →
  ∃ (F' : Type) (_ : Group F') (_ : TopologicalSpace F') (_ : IsTopologicalGroup F') (x' : Fin g × Bool → F') (r : F' →* F),
    IsPresented l F' x' ∅ ∧ Continuous r ∧ Function.Surjective r ∧ (∀ i, r (x' i) = x i) ∧
    r.ker = (Subgroup.normalClosure {FreeGroup.lift x' (surfaceWord g)}).topologicalClosure

def CompactLiftGroup : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] g
    (x' : Fin g × Bool → F') (r : F' →* F), IsPresented l F' x' ∅ → Continuous r → Function.Surjective r → r.ker ≤ ga F' 1 →
  ∀ (G₀ : Type) [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀] [CompactSpace G₀] [T2Space G₀] (α : G₀ →* MulAut F),
    (Continuous fun q : G₀ × F => α q.1 q.2) → ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : CompactSpace G) (π : G →* G₀) (β : G →* MulAut F'), Continuous π ∧ Function.Surjective π ∧
      (Continuous fun q : G × F' => β q.1 q.2) ∧ ∀ γ f, r (β γ f) = α (π γ) (r f)

def DegreeTwoCoordinatesImplication : Prop := ClosedLowerCentralSeriesProperty → DegreeTwoCoordinates
def LowerCentralAuxiliaryReduction : Prop := ClosedLowerCentralSeriesProperty → LowerCentralSeriesAuxiliary → DegreeTwoCoordinates → LowerCentralSeriesProperty

end Kal
end G
end PadicSections
