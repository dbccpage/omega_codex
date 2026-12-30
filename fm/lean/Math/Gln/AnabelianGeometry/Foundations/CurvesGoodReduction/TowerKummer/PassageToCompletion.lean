import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.KummerStep

noncomputable section

namespace PadicSections
namespace V

open B

def IsConstExtAlong (K FK E' FE' : Type) [Field K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE') : Prop :=
  (∀ c : K, j (algebraMap K FK c) = algebraMap E' FE' (ι c)) ∧
    IntermediateField.adjoin E' (Set.range j) = ⊤ ∧
    ∀ s : Finset FK, LinearIndependent K (fun x : s => (x : FK)) →
      LinearIndependent E' (fun x : s => j x)

def PadicConstExtExists : Prop :=
  ∀ (K FK : Type) [Field K] [NumberField K] [Field FK] [Algebra K FK], IsFunField K FK →
    ∀ (p : ℕ) [Fact p.Prime],
    ∃ (E' FE' : Type) (_ : Field E') (_ : Algebra ℚ_[p] E') (_ : FiniteDimensional ℚ_[p] E')
      (_ : Field FE') (_ : Algebra E' FE') (ι : K →+* E') (j : FK →+* FE'),
      IsConstExtAlong K FK E' FE' ι j ∧ IsFunField E' FE'

def ConstExtKeepsGenus : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'), IsFunField K FK → IsFunField E' FE' →
    IsConstExtAlong K FK E' FE' ι j → ∀ g : ℤ, IsGenus K FK g → IsGenus E' FE' g

def ConstExtConorm : Prop :=
  ∀ (K FK E' FE' : Type) [Field K] [CharZero K] [Field FK] [Field E'] [Field FE'] [Algebra K FK]
    [Algebra E' FE'] (ι : K →+* E') (j : FK →+* FE'), IsFunField K FK → IsFunField E' FE' →
    IsConstExtAlong K FK E' FE' ι j →
    ∃ (π : HPlace K FK → HPlace E' FE') (φ : HDiv K FK →+ HDiv E' FE'),
      (∀ P : HPlace K FK, P.deg = 1 →
        (π P).deg = 1 ∧ φ (Finsupp.single P 1) = Finsupp.single (π P) 1) ∧
      (∀ P Q : HPlace K FK, P.deg = 1 → Q.deg = 1 → π P = π Q → P = Q) ∧
      (∀ D : HDiv K FK, (φ D).deg = D.deg) ∧ ∀ D ∈ Prin K FK, φ D ∈ Prin E' FE'

theorem completionAtPlaceOverPrime_of_constExt (hE : PadicConstExtExists) (hG : ConstExtKeepsGenus) (hC : ConstExtConorm) :
    CompletionAtPlaceOverPrime := by
  intro K FK _ _ _ _ hF g hg _ p _
  obtain ⟨E', FE', _, _, _, _, _, ι, j, hBC, hFE⟩ := hE K FK hF p
  obtain ⟨π, φ, h1, h2, h3, h4⟩ := hC K FK E' FE' ι j hF hFE hBC
  exact ⟨E', FE', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hFE,
    hG K FK E' FE' ι j hF hFE hBC g hg, π, φ, h1, h2, h3, h4⟩

end V
end PadicSections
