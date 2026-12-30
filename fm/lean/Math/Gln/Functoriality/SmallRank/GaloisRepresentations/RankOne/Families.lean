import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.PotentialAutomorphy
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
open NumberField Matrix
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
def PolarizedGaloisRepFamily (n : ℕ) (C : FC n → Prop) : Prop :=
  ∀ (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι, C π →
  0 < n → π.π.IsRegularAlgebraic → IsPolarizedPair₂ π F χ → ∃ ρ ν, IsGaloisCharacterOfHecke ι χ ν ∧ IsGal0 π l ι ρ ∧
    IsTotallyOddPolarized π.k (gen ρ) fun g => eps l g ^ (1 - (n : ℤ)) * ν g
def PolarizedGaloisRepRankFamily (n : ℕ) (C : FC n → Prop) : Prop :=
  ∀ (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι a ρ, C π →
  0 < n → π.π.Wt a → IsConjugateDualPair π F χ → IsShinRegular a → IsLatticeInAttachedGaloisRep π l ι ρ →
  ∀ P hP, (l : Zb) ∈ P → WDl ι (π.pt P hP) ρ (π.normalizedTwistParameter P hP)
theorem polarizedGaloisRepExistence_iff_forall_family : PolarizedGaloisRepExistenceWtDivFour ↔ ∀ n, PolarizedGaloisRepFamily n fun _ => True :=
  ⟨fun h n π F _ χ l _ ι _ => h n π F χ l ι, fun h n π F _ χ l _ ι => h n π F χ l ι trivial⟩
theorem BA_iff_forall_rank : LocalGlobalCompatibilityAtLCuspidal ↔ ∀ n, PolarizedGaloisRepRankFamily n fun _ => True :=
  ⟨fun h n π F _ χ l _ ι a ρ _ => h n π F χ l ι a ρ, fun h n π F _ χ l _ ι a ρ => h n π F χ l ι a ρ trivial⟩
theorem polarizedGaloisRepFamily_of_existence (h : PolarizedGaloisRepExistenceWtDivFour) (n C) : PolarizedGaloisRepFamily n C := fun π F _ χ l _ ι _ => h n π F χ l ι
theorem rank_fixed_family_of_BA (h : LocalGlobalCompatibilityAtLCuspidal) (n C) : PolarizedGaloisRepRankFamily n C := fun π F _ χ l _ ι a ρ _ => h n π F χ l ι a ρ
def TRe {n : ℕ} (π : FC n) : Prop := IsTotallyReal π.k
def HasParallelWeight {n : ℕ} (π : FC n) : Prop := ∃ a : Fin n → ℤ, π.π.Wt fun _ => a
abbrev PolarizedGaloisRepAllRankOne : Prop := PolarizedGaloisRepFamily 1 fun _ => True
abbrev BARankOne : Prop := PolarizedGaloisRepRankFamily 1 fun _ => True
def Alg {k : Type} [Field k] [NumberField k] (χ : Hecke k) (a : (k →+* ℂ) → ℤ) : Prop :=
  ∀ x : IdeleGroup₃ k, x.2 = 1 → (∀ w, 0 < (x.1.1 w : ℝ)) → χ.χ x = ∏ τ, R.archimedeanComponentAt τ x ^ (-a τ)
structure IsRChar {k : Fld} [NumberField k] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (χ : Hecke k)
    (a : (k →+* ℂ) → ℤ) (ν : G → (Ol l)ˣ) : Prop where
  ch : TensorProductLifting.IsCh (Gal k) ν
  rc : IsGaloisCharacterOfHecke ι χ fun g => ((ν g : Ol l) : Ql l)
  loc : ∀ P hP (w : (ptk k P hP).W), ((ν w : Ol l) : Ql l) = ι.symm (χ.loc _ (weilReciprocityMap (ptk k P hP) w)) *
    ∏ τ : k →+* ℂ, (R.lAt (ι.symm.toRingHom.comp τ) (localIdeleEmbedding₂ _ (weilReciprocityMap (ptk k P hP) w)) : Ql l) ^ (-a τ)
  re : ∀ (v : RP k) c, IsConjAt k v.1 c → ι ((ν c : Ol l) : Ql l) = χ.re v (-1) * (-1) ^ a v.1.embedding
end LocalCoefficients
