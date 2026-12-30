import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

def ST.plainTowerTrivializesBoundedOrder : Prop := ∀ (𝒦₁ : PField p), Plain 𝒦₁ → ∀ B : ℕ,
  ∃ 𝒦₂ : PField p, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧
    ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q ≤ B → ∀ f : 𝒦₁.fixingSubgroup →* Q,
      IsOpen (f.ker : Set 𝒦₁.fixingSubgroup) → ∀ s : 𝒦₁.fixingSubgroup, s.1 ∈ 𝒦₂.fixingSubgroup →
        ∃ k : ℕ, f s ^ p ^ k = 1

def ST.compactRepConjugation : Prop := ∀ (n : ℕ) (E : PField p) (H₁ H₂ : Subgroup (PadicHodge.Γ p))
    (ρ : PadicHodge.Γ p → GL (Fin (n + 1)) (PadicAlgCl p)), FiniteDimensional ℚ_[p] E →
  (∀ x ∈ E, ‖x‖ ≤ 1 → ‖x ^ p ^ 2 - x‖ < 1) → IsCompact (H₁ : Set (PadicHodge.Γ p)) → H₂ ≤ H₁ →
  PadicHodge.IsRepL H₁ ρ → (∀ g ∈ H₁, ∀ i j, (ρ g).val i j ∈ E) →
  (∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q ≤ (p ^ 2) ^ ((n + 1) * (n + 1)) → ∀ f : H₁ →* Q,
    IsOpen (f.ker : Set H₁) → ∀ s : H₁, s.1 ∈ H₂ → ∃ k : ℕ, f s ^ p ^ k = 1) →
  ∃ (t : PadicAlgCl p) (k : ℕ) (X : GL (Fin (n + 1)) (PadicAlgCl p)), t ^ 2 ^ k ∈ E ∧
    (∀ i j, X.val i j ∈ E ⊔ IntermediateField.adjoin ℚ_[p] {t} ∧
      (X⁻¹).val i j ∈ E ⊔ IntermediateField.adjoin ℚ_[p] {t}) ∧
    IsLiftQ (fun s : H₂ => (X⁻¹ * ρ s * X).val)

def TameOver (n : ℕ) (𝒦₁ 𝒦₂ : PField p) : Prop :=
  ∀ (E : PField p) (ρ : PadicHodge.Γ p → GL (Fin (n + 1)) (PadicAlgCl p)), FiniteDimensional ℚ_[p] E →
    (∀ x ∈ E, ‖x‖ ≤ 1 → ‖x ^ p ^ 2 - x‖ < 1) → PadicHodge.IsRepL 𝒦₁.fixingSubgroup ρ →
    (∀ g ∈ 𝒦₁.fixingSubgroup, ∀ i j, (ρ g).val i j ∈ E) →
    ∃ (t : PadicAlgCl p) (k : ℕ) (X : GL (Fin (n + 1)) (PadicAlgCl p)), t ^ 2 ^ k ∈ E ∧
      (∀ i j, X.val i j ∈ E ⊔ IntermediateField.adjoin ℚ_[p] {t} ∧
        (X⁻¹).val i j ∈ E ⊔ IntermediateField.adjoin ℚ_[p] {t}) ∧
      IsLiftQ (fun s : 𝒦₂.fixingSubgroup => (X⁻¹ * ρ s * X).val)

def ST.plainTowerTameRescaling : Prop := ∀ (n : ℕ) (𝒦₁ : PField p), Plain 𝒦₁ →
  ∃ 𝒦₂ : PField p, IsGaloisTower₂ 𝒦₁ 𝒦₂ ∧ Plain 𝒦₂ ∧ TameOver n 𝒦₁ 𝒦₂

def ST.twoPowerDegreeOfRoot : Prop := ∀ (F : PField p) (t : PadicAlgCl p) (k : ℕ), FiniteDimensional ℚ_[p] F → t ^ 2 ^ k ∈ F →
  TwoPow F (F ⊔ IntermediateField.adjoin ℚ_[p] {t})

def ST.polynomialRootsGaloisStable : Prop := ∀ (C : Const p) (w : ℕ) (K : PField p) (a : Fin C.N → PadicAlgCl p), (∀ i, a i ∈ K) →
  ∀ β : Fin C.N → PadicAlgCl p, ∏ i, (Polynomial.X - Polynomial.C (β i)) = FrobeniusPolyOfCoeffs C w a → ∀ e : ℕ,
    ∀ σ ∈ K.fixingSubgroup, ∀ i, ∃ i', σ (β i ^ e) = β i' ^ e

def ST.oddTransitiveTwoPowExtension : Prop := ∀ (K L : PField p), TwoPow K L → ∀ (n : ℕ), Odd n → ∀ α : Fin n → PadicAlgCl p,
  Function.Injective α → (∀ i i', ∃ σ ∈ K.fixingSubgroup, σ (α i) = α i') →
  (∀ σ ∈ K.fixingSubgroup, ∀ i, ∃ i', σ (α i) = α i') →
  ∀ i i', ∃ σ ∈ L.fixingSubgroup, σ (α i) = α i'

def ST.pt_liftQ : Prop := ∀ (𝒦 : PField p) {n : ℕ} {E : PField p} {X : Dom E} (ρ : 𝒦.fixingSubgroup → Mat n X),
  IsLift ρ → ∀ x : X.Pt, IsLiftQ (fun s : 𝒦.fixingSubgroup => (toL (pt ρ x) s.1).val)

def ST.pt_field : Prop := ∀ (𝒦 : PField p) {n : ℕ} (m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ) {E : PField p} (X : Dom E)
  (ρ : 𝒦.fixingSubgroup → Mat n X), IsComp 𝒦 m X ρ → ∀ (x : X.Pt) (L : PField p), FiniteDimensional ℚ_[p] L → E ≤ L →
  (∀ s i j, pt ρ x s i j ∈ L) → ∀ c, x.f c ∈ L

end ArtinAllFieldsProofs.CrystallinePath
