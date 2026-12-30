import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
noncomputable section
namespace ArtinSoluble.C.Loc10
open PadicHodge Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K) {m m' : ℕ}

def den (a b : 𝒢) (χ : Rec.Char p 𝒢) : ℂ_[p] := (χ.toC a - 1) * (χ.toC b - A.eps.toC b)

def IsLoc (χ : Rec.Char p 𝒢) (μ : Γ p → (Qp p)ˣ) : Prop := ∀ g : K.fixingSubgroup, μ g = χ (A.gal g)

structure IsInt (e : Rec.Char p 𝒢 → Γ p → Qp p) : Prop where
  memCocyclesOfIsLoc : ∀ {χ μ}, IsLoc A χ μ → e χ ∈ P.Z1 K.fixingSubgroup (P.ofChar μ)
  mem : ∀ g, (fun χ => (e χ g : ℂ_[p])) ∈ iwasawaFunctionRing₂ 𝒢 (CompletedUnramifiedIntegers p K)

structure Crit (s : Fin m → Γ p) (s' : Fin m' → Γ p) (χ : Rec.Char p 𝒢) (k : Emb p K → ℤ) (h : Fin m → Γ p → ℂ_[p]) (γ : ℂ_[p]) : Prop where
  exps : A.IsExps z χ k s h
  off : ∀ i, k (Rec.emb K (s' i)) ≤ 0
  smooth : ∃ a ≠ 0, smooth (χ.on A.art) k a ≠ 1
  eq : γ = (-1) ^ (∑ i, k (Rec.emb K (s' i))) * gammaStar z U (χ.on A.art) k
  ne : γ ≠ 0

end ArtinSoluble.C.Loc10
