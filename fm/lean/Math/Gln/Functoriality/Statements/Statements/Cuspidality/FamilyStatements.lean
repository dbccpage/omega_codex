import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
def CompositeAdmissible₂ : Prop := Ext fun F K _ _ _ _ _ => SolubleTowers.Admissible K → ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M),
  i.fieldRange ⊔ j.fieldRange = ⊤ → SolubleTowers.Admissible M
def TensorGL2GL2EqualAdjoint : Prop := ForAllBasedRings fun _ _ B => B.Lem → ∀ π ∈ B.C, ∀ p ∈ B.C, ∀ A ∈ B.Pos, ∀ ω, B.rk π = 2 → B.rk p = 2 → B.Char ω →
  B.θ π * ω = π → π * B.θ π = 1 + A → p * B.θ p = 1 + A →
  (∀ x ∈ B.C, ∀ y ∈ B.C, B.rk x = 2 → B.rk y = 2 → π * p = x + y → ∃ δ δ' ψ, B.Char δ ∧ B.Char δ' ∧ B.Char ψ ∧
    B.θ x * δ = x ∧ (x = y → δ = δ') ∧ ψ * (A + A) = δ + (δ' + x * y)) → ∃ c, B.Char c ∧ p = c * π
def AdjointTracePolynomial : Prop := GL2 fun _ _ _ _ α β => let A := ad (two α β); let A2 := tensorSatake A A; let A3 := tensorSatake A2 A; let A4 := tensorSatake A3 A
  IsTemperedAutomorphic A ∧ (¬ IsDihedral₂ α β → homPoleOrder triv A = 0 ∧ homPoleOrder triv A2 = 1) ∧
  (IsTetrahedral α β → Iso A3 (A2 + A2 + (A + A + A))) ∧
  (IsOctahedral α β → Iso (A4 + (A + A + A)) (A3 + A3 + A3 + A2) ∧ homPoleOrder triv A3 = 1) ∧
  (IsQuasiIcosahedral α β → Iso (tensorSatake A4 A + (A2 + A2 + A2 + A2 + A2 + (A + A + A))) (A4 + A4 + A4 + (A3 + A3)) ∧ homPoleOrder triv A4 = 3)
def ChebotarevFamilyDeterminesCharacter : Prop := ForAllGaloisExtensions fun F L _ _ _ _ _ => ∀ (N N' : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (ρ' : Gal(L/F) →* GL (Fin N') ℂ) (b : Fam F),
  Aut b → MatchesFrobeniusPowers (trc ρ) b → MatchesFrobeniusPowers (trc ρ') b → trc ρ = trc ρ'
def GaloisDihedralCriterion : Prop := GL2 fun F _ _ _ α β => ∀ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) →
  (IsDihedral₂ α β ↔ ∃ H : Subgroup ρ.range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
def GalOrd : Prop := GL2 fun F _ _ _ α β => ∀ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin 2) ℂ, OfGal ρ (two α β) →
  (IsTetrahedral α β → projCard ρ = 12) ∧ (IsOctahedral α β → projCard ρ = 24) ∧ (IsQuasiIcosahedral α β → projCard ρ = 60)
end TransferCuspidality
