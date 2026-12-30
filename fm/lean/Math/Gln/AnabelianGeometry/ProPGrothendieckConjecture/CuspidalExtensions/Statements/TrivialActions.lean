import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
def AddedCusp.Z {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]
    [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E'] {χ : B →* ℤ_[p]ˣ} {M : ProPGrothendieck.CuspidalExtension.Mx χ g n F E} {r : B' →* E}
    (A : AddedCusp M r P E') : Set B' := {x | r x = 1 ∧ ∃ e, A.N.π e = x ∧ A.f e = 1 ∧ ∀ q, Commute e (A.N.j q)}
def FixedCuspFilling : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E']
  (χ : B →* ℤ_[p]ˣ) (N : Mx χ g (n + 1) P E'), 2 < 2 * g + n → Continuous χ →
  (∀ e, ∃ q, e * N.j (N.S.c (Fin.last n) (ofAdd 1)) * e⁻¹ = N.j (q * N.S.c (Fin.last n) (ofAdd (χ (N.π e) : ℤ_[p])) * q⁻¹)) →
  ∃ (F E : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (M : Mx χ g n F E) (r : B →* E) (A : AddedCusp M r P E'),
    Continuous r ∧ (∀ x, M.π (r x) = x) ∧ A.N.S = N.S ∧ A.N.j = N.j ∧ A.N.π = N.π
def CuspDescentAlongSurjection : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (A : AddedCusp M r P E'),
  2 < 2 * g + n → Continuous r → Function.Surjective r → (∀ x, r x = 1 → x ∈ A.Z) → ∃ (E'' : Type) (_ : Group E'') (_ : TopologicalSpace E'') (_ : Pf E''), Nonempty (AddedCusp M (MonoidHom.id E) P E'')
def KernelActsThroughProPGroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (A : AddedCusp M r P E'),
  2 < 2 * g + n → Continuous χ → Continuous r → (∃ Z : Subgroup B', (Z : Set B') = A.Z ∧ Z.Normal ∧ IsClosed A.Z ∧
    ∀ V : Subgroup B', IsOpen (V : Set B') → Z ≤ V → ∃ a, V.relIndex r.ker = p ^ a) ∧
  ∀ x y, r x = 1 → ¬ IsOfFinOrder (χ (M.π (r y))) → (∀ (V : Subgroup B') (a : ℕ), IsOpen (V : Set B') → V.Normal → x ^ p ^ a ∈ V →
    y * x * y⁻¹ * (x ^ (PadicInt.toZModPow a (χ (M.π (r y)) : ℤ_[p])).val)⁻¹ ∈ V) → x ∈ A.Z
def ExistsExtensionWithFixedCusp : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ∃ (F E P E' : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
  (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (M : Mx (cy p ℚ (AlgebraicClosure ℚ)) 0 (n + 3) F E)
  (d : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* E), Continuous d ∧ (∀ x, M.π (d x) = x) ∧ Nonempty (AddedCusp M d P E')
def ExistsExtensionWithMovingCusp : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ∃ (F E P E' : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
  (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (M : Mx (cy p ℚ (AlgebraicClosure ℚ)) 0 (n + 3) F E), Nonempty (AddedCusp M (MonoidHom.id E) P E')
def CuspPullbackLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (A : AddedCusp M r P E')
  (C : Type) [Group C] [TopologicalSpace C] [Pf C] (i : C →* B'), Continuous i → ∃ (E'' : Type) (_ : Group E'') (_ : TopologicalSpace E'') (_ : Pf E'') (A' : AddedCusp M (r.comp i) P E''), IsAddedCuspEquivariantIso A' A i ⊤ (.refl P)
end ProPGrothendieck.CuspidalExtension
