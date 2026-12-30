import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Corollary
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

def ST.subsequenceSelection : Prop := ∀ (C : Const p) (ws : ℕ → ℕ) (Vs : ℕ → PadicHodge.LRep p C.N) (Vinf : PadicHodge.LRep p C.N),
  (∀ n, PadicHodge.IsRepL (UnramifiedQuadraticBase C).fixingSubgroup (Vs n)) → PadicHodge.IsRepL (UnramifiedQuadraticBase C).fixingSubgroup Vinf →
  (∀ n, ∀ g ∈ (UnramifiedQuadraticBase C).fixingSubgroup, ∀ i j, (Vs n g).val i j ∈ UnramifiedQuadraticBase C ∧ ‖(Vs n g).val i j‖ ≤ 1) →
  (∀ g ∈ (UnramifiedQuadraticBase C).fixingSubgroup, ∀ i j, (Vinf g).val i j ∈ UnramifiedQuadraticBase C ∧ ‖(Vinf g).val i j‖ ≤ 1) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ g ∈ (UnramifiedQuadraticBase C).fixingSubgroup, ∀ i j,
    ‖(Vs n g).val i j - (Vinf g).val i j‖ < ε) →
  (∀ n, ∀ g ∈ (UnramifiedQuadraticBase C).fixingSubgroup, (p : ℤ_[p]) ∣ (epsL g : ℤ_[p]) - 1 → ∀ i j,
    ‖((Vs n g).val - 1) i j‖ ≤ ‖(p : PadicAlgCl p)‖ ∧ ‖((Vinf g).val - 1) i j‖ ≤ ‖(p : PadicAlgCl p)‖) →
  (∀ n, p ^ 2 ∣ ws n) → (∀ m : ℕ, ∀ᶠ n in Filter.atTop, p ^ m ∣ ws n) →
  ∀ T : Set ℕ, T.Infinite → ∃ S ⊆ T, S.Infinite ∧ FamilyThroughInfinitelyMany C ws Vs Vinf S

def ST.divisibleWeightExists : Prop := ∀ (C : Const p) (d : ℕ), 0 < d →
  ∃ (ws : ℕ → ℕ) (Vs : ℕ → PadicHodge.LRep p C.N) (Vinf : PadicHodge.LRep p C.N) (S : Set ℕ) (n₁ : ℕ),
    S.Infinite ∧ n₁ ∈ S ∧ d ∣ ws n₁ ∧ 2 * (p ^ 2 - 1) ∣ ws n₁ ∧ 0 < ws n₁ ∧ FamilyThroughInfinitelyMany C ws Vs Vinf S ∧
    (∀ n ∈ S, ∀ m ∈ S, n ≠ m → ws n ≠ ws m) ∧
    (∀ 𝒦 : PField p, FiniteDimensional ℚ_[p] 𝒦 → Big C 𝒦 →
      (∀ n ∈ S, BaseRep C 𝒦 (ws n) (Vs n) ∧ SumAndPoleConditionAt C (ws n) (Vs n)) ∧ BaseRep C 𝒦 0 Vinf ∧ SumAndPoleConditionAt C 0 Vinf ∧
      (∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, j < i → (Vinf s).val i j = 0) ∧
      ∀ (s : 𝒦.fixingSubgroup) (i : Fin C.N), (HasDeg s.1 0 → (Vinf s.1).val i i = toQ (epsL s.1) ^ C.h i) ∧
        (HasDeg s.1 (resDeg 𝒦) → (Vinf s.1).val i i = toQ (epsL s.1) ^ C.h i * basePointMarks C 𝒦 i)) ∧
    ∀ 𝒦 : PField p, FiniteDimensional ℚ_[p] 𝒦 → UnramifiedQuadraticBase C ≤ 𝒦 → Unbroken C (ws n₁) 𝒦 (Vs n₁)


def ST.chi_exists : Prop := ∃ χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ, IsChi χ

def ST.unr_exists : Prop := ∀ z : ℤ_[p], (p : ℤ_[p]) ∣ z - 1 → ∃ u : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ, IsUnr u ((z : ℚ_[p]) : PadicHodge.Qp p)

def ST.k0_eq : Prop := ∀ C : Const p, K0 p = UnramifiedQuadraticBase C

def ST.connects_mono : Prop := ∀ (C : Const p) (w : ℕ) (𝒦 𝒦' : PField p) (U U' : PadicHodge.LRep p C.N),
  FiniteDimensional ℚ_[p] 𝒦 → FiniteDimensional ℚ_[p] 𝒦' → 𝒦 ≤ 𝒦' → Connects 𝒦 (hodge C w) U U' →
    Connects 𝒦' (hodge C w) U U'

def ST.join : Prop := ∀ (C : Const p), (∀ w, PlainPotentiallyDiagonalisable C w) → ∃ w, 2 * (p ^ 2 - 1) ∣ w ∧ ∀ 𝒦₁ V, KPlain 𝒦₁ →
    Unbroken C w 𝒦₁ V → IsLiftQ (fun s : 𝒦₁.fixingSubgroup => (V s).val) →
    ∃ 𝒦₂, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧ ∀ 𝒦 ≥ 𝒦₂, ∀ [FiniteDimensional ℚ_[p] 𝒦], Reaches C 𝒦 w fun s => (V s).val

end ArtinAllFieldsProofs.CrystallinePath
