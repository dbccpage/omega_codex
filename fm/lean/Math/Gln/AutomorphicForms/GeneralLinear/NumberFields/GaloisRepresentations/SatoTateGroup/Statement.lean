import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Statement

open NumberField Filter RamanujanSelberg Matrix
open ModelCorollaries.Statement (HasMean CuspFormAnyRank)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.SatoTateGroupIdentification
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Twisted (UnitaryMatrixGroup₂)
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ LawIn Spread)
open GeneralLinearForms.Link.SatoTateComponents (Lacunary)

variable {K : Type} [Field K] [NumberField K] {d : ℕ} (a : Sys K) (P : Subgroup (UnitaryMatrixGroup₂ d))

def Simple : Prop := HasMean (fun v => (‖(a v).sum‖ : ℂ) ^ 2) 1
def Ratios (b : Multiset ℂ) : Prop := ∀ i j k l : b, i ≠ j → (i : ℂ) * l = k * j → i = k ∧ j = l
def HasDistinctDifferences₂ (b : Multiset ℂ) : Prop := ∀ i j k l : b, i ≠ j → (i : ℂ) + l = k + j → i = k ∧ j = l

def Full : Prop := ∀ s : UnitaryMatrixGroup₂ d, s.1.det = 1 → s ∈ P
def Monomial : Prop := ∃ V : UnitaryMatrixGroup₂ d, (∀ s ∈ P, ∃ σ : Equiv.Perm (Fin d), ∀ i j, i ≠ σ j → (V⁻¹ * s * V).1 i j = 0) ∧
  ∀ s : UnitaryMatrixGroup₂ d, s.1.IsDiag → s.1.det = 1 → V * s * V⁻¹ ∈ P
def Holds (B : UnitaryMatrixGroup₂ d) (ε : ℂ) : Prop := ∀ s : UnitaryMatrixGroup₂ d, s.1ᵀ * B.1 * s.1 = B.1 → (ε = 1 → s.1.det = 1) → s ∈ P

def avg (e : ℕ) (h : ℝ → ℂ) : ℂ :=
  if e = 0 then ∫ t in (0 : ℝ)..1, h ‖1 + Complex.exp (2 * Real.pi * t * Complex.I)‖ else (∑ j ∈ Finset.range e, h ‖1 + Complex.exp (2 * Real.pi * j / e * Complex.I)‖) / e
def Triangle (p q : ℕ) : Prop := ∀ h : ℝ → ℂ, Continuous h → HasMean (fun v => h ‖(a v).sum‖) ((avg 2 h + avg p h + avg q h - h 2) / 2)
def Klein (Q : Type) [Group Q] (p q : ℕ) : Prop := (p = 2 ∧ 2 ≤ q ∧ Nonempty (Q ≃* DihedralGroup q)) ∨ p = 3 ∧
  ((q = 3 ∧ Nonempty (Q ≃* alternatingGroup (Fin 4))) ∨ (q = 4 ∧ Nonempty (Q ≃* Equiv.Perm (Fin 4))) ∨ q = 5 ∧ Nonempty (Q ≃* alternatingGroup (Fin 5)))

structure SatoTateGroupProperties : Prop where
  irr : ModelCorollaries.Statement.IsIrreducible fun s : P => s.1.1
  finite : ¬Spread a ↔ Finite (P ⧸ Subgroup.center P)
  full : Full P ↔ ¬Lacunary a ∧ ∃ᶠ v in cofinite, Ratios (a v)
  one : ¬Lacunary a → (∃ s ∈ P, Ratios s.1.charpoly.roots) → Full P
  prime : d.Prime → Lacunary a → Spread a → Monomial P
  two : d = 2 → (¬Lacunary a → Full P) ∧ (Lacunary a → Spread a → Triangle a 2 0) ∧ (¬Spread a → ∃ p q, Klein (P ⧸ Subgroup.center P) p q ∧ Triangle a p q)
  three : d = 3 → ¬Lacunary a → Full P ∨ ∃ B : UnitaryMatrixGroup₂ d, B.1ᵀ = B.1 ∧ Holds P B 1 ∧ ∀ s ∈ P, ∃ c : ℂ, s.1ᵀ * B.1 * s.1 = c • B.1

variable (K)
def Groups : Prop := ∀ (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (G : Subgroup (UnitaryGroupProduct₂ n)) (i : J), LawIn n α G → Simple (α i) →
  SatoTateGroupProperties (α i) (G.map (Pi.evalMonoidHom _ i)) ∧ ∀ k : J → ℤ, (∀ᶠ v in cofinite, (α i v).sum = conj (α i v).sum * ∏ j, (α j v).prod ^ k j) →
    ∃ (B : UnitaryMatrixGroup₂ (n i)) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ B.1ᵀ = ε • B.1 ∧ (∀ x ∈ G, (x i).1ᵀ * B.1 * (x i).1 = (∏ j, (x j).1.det ^ k j) • B.1) ∧
      HasMean (fun v => FunctorialLifts₂.ps 2 (α i v) / ∏ j, (α j v).prod ^ k j) ε ∧
      (3 ≤ n i → Spread (α i) → HasMean (fun v => (‖(α i v).sum‖ : ℂ) ^ 4) 3 → Holds (G.map (Pi.evalMonoidHom _ i)) B ε)

def Criteria : Prop := ∀ π : CuspFormAnyRank K, SatoTateComponents.Normal π.params → ¬Lacunary π.params →
  ((∃ Y v b, Has Y π.params ∧ Y.HasIsobaricSatakeParameters v b ∧ Ratios b) ∨ (∃ l τ, ExactTransfers.HasIsobaricInfinitesimalCharacter₂ π.params l ∧ HasDistinctDifferences₂ (l τ)) ∨
    π.n = 3 ∧ ∃ᶠ v in cofinite, ∀ c : ℂ, π.params v ≠ (π.params v).map (conj · * c)) → ST.IsHaarEquidistributed (fun _ : Unit => π.n) fun _ => π.params

structure End : Prop where
  groups (K : Type) [Field K] [NumberField K] : Groups K ∧ ∀ (f : RankTwoForms.Statement.Eigenform K) t, Simple (ST.tw (FiniteCoverTheory.Statement.satake f) t)
  ranks (K : Type) [Field K] [NumberField K] : AdelicTransferComparison.Transfers → Criteria K ∧ ∀ (π : CuspFormAnyRank K) t, Simple (ST.tw π.params t)
  levelOne : AdelicTransferComparison.Transfers → ∀ π : CuspFormAnyRank ℚ, SatoTateComponents.Normal π.params → π.form.S = ∅ → ¬Lacunary π.params

end GeneralLinearForms.Link.SatoTateGroupIdentification
