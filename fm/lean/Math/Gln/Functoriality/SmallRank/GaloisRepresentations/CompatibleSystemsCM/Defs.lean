import Gln.Functoriality.SmallRank.Statements.CompatibleSystemsCM.NonInducedModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.Statements.CMFields.CrystallineFontaineMazur
import Gln.Functoriality.SmallRank.Statements.CompatibleSystemsCM.PureModularity
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularityLemmas
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
noncomputable section
namespace DerivedPatching.K
structure Dat (k M N : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ) : Prop where
  cm : ModularityOverCMFields.IsCMNumberField₃ k
  fM : FiniteDimensional ℚ M
  fN : FiniteDimensional ℚ N
  int : ∀ P, IsIntegral ℤ (a P)
  pure : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a P) * α + (normOfPlaceUnder k P : ℂ) = 0 →
    ‖α‖ = √(normOfPlaceUnder k P)
  mem : ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → SplC l N → ∃ ρ, CrystallineSystemMemberOddWeight 1 k M a B lam ρ
def MemberResiduallyReducible (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) : Prop :=
  ∃ ρ, CrystallineSystemMemberOddWeight 1 k M a B lam ρ ∧ ∃ X : GL (Fin 2) (kl l), ∀ g ∈ Gal k, (X * red (repOverIntegralClosure ρ) g * X⁻¹).val 1 0 = 0
structure IsAlgebraicFrobeniusRootCharacter (k M : Fld) [NumberField k] (a : Ideal Zb → M) (B : Finset ℕ) (Φ : Finset (k →+* Qb))
    (μ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ) : Prop where
  opn : ∃ U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1
  principalValue : ∀ x : kˣ, (μ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹
  good : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → Off B P →
    ∀ b : (v.adicCompletion k)ˣ, (Valued.v (b : v.adicCompletion k) = 1 → μ (WeilDeligneTheory.R.atF v b) = 1) ∧
      (Valued.v (b : v.adicCompletion k) = WithZero.exp (-1 : ℤ) →
        (μ (WeilDeligneTheory.R.atF v b) : Qb)⁻¹ ^ 2 - (a P : Qb) * (μ (WeilDeligneTheory.R.atF v b) : Qb)⁻¹ + normOfPlaceUnder k P = 0)
def FullOrReducibleImageDichotomy : Prop := ∀ (k M N : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), Dat k M N a B b →
  (¬ ∃ K, IsQuadraticExtensionFld k K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0) →
  ∃ b' : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b' < l → SplC l k → ∀ ρ, CrystallineSystemMemberOddWeight 1 k M a B lam ρ →
    (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal k, md ρ g = s) ∨ MemberResiduallyReducible k M a B l lam
def MuS : Prop := ∀ (k M N : Fld) [NumberField k] (a : Ideal Zb → M) (B : Finset ℕ) (b c : ℕ), Dat k M N a B b →
  (∀ b' : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]), b' < l ∧ SplC l k ∧
    (∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) ∧ MemberResiduallyReducible k M a B l lam) → ∃ B' Φ μ, IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ
def AlgebraicCharacterGivesHeckePair : Prop := ∀ (k M N : Fld) [NumberField k] [IsCMField k] (a : Ideal Zb → M) (B B' : Finset ℕ) (b : ℕ) Φ μ,
  Dat k M N a B b → IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ → ∀ σ : M →+* ℂ, CompatibleSystemModularity.CharsFor k fun P => σ (a P)
def PurityGivesGenericity : Prop := ∀ (k M N : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), Dat k M N a B b →
  ∃ b' : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b' < l → ∀ ρ, CrystallineSystemMemberOddWeight 1 k M a B lam ρ →
    ModularityOverCMFields.WithoutGenericity.Generic k (AutomorphyLifting.LiftingStatements.red (repOverIntegralClosure ρ))
def SysOf : Prop := ModularityOverCMFields.WithoutGenericity.FontaineMazurOfRamanujanBound → FullOrReducibleImageDichotomy → MuS → AlgebraicCharacterGivesHeckePair → PurityGivesGenericity → CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM
end DerivedPatching.K
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
noncomputable section
namespace DerivedPatching.K
def aK (k K M : Fld) (a : Ideal Zb → M) (P : Ideal Zb) : M := if loc k P ≤ Gal K then a P else -2 * (normOfPlaceUnder k P : M)
def MuG : Prop := ∀ (k M : Fld) [NumberField k] (a : Ideal Zb → M) (B : Finset ℕ) (c : ℕ), FiniteDimensional ℚ M →
  (∀ P, IsIntegral ℤ (a P)) → (∀ b' : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]), b' < l ∧ SplC l k ∧
    (∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) ∧ MemberResiduallyReducible k M a B l lam) → ∃ B' Φ μ, IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ
def ResiduallyReducibleOverQuadratic : Prop := ∀ (k K M : Fld) (a : Ideal Zb → M) (B B' : Finset ℕ), FiniteDimensional ℚ k → IsQuadraticExtensionFld k K →
  (∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0) → ∃ B₁ : Finset ℕ, B ⊆ B₁ ∧ B' ⊆ B₁ ∧
  (∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → Ine P ⊓ Gal k ≤ Gal K) ∧
  ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) ρ, l ≠ 2 → CrystallineSystemMemberOddWeight 1 k M a B lam ρ → MemberResiduallyReducible K M (aK k K M a) B₁ l lam
def IsoFor (k : Fld) [NumberField k] (t : Ideal Zb → ℂ) : Prop := ∃ A : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧
  (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt k P hP).v ∧
    ∃ α β : ℂ, AutomorphicTensorProduct.satI A (PolarisedDeformation.pt k P hP).v = {α, β} ∧ α * β = 1 ∧ (√(normOfPlaceUnder k P) : ℝ) * (α + β) = t P
def CharacterMulConjugateEqNorm : Prop := ∀ (k K M : Fld) [NumberField k] [NumberField K] (a : Ideal Zb → M) (B : Finset ℕ) Φ μ, IsQuadraticExtensionFld k K →
  IsAlgebraicFrobeniusRootCharacter K M (aK k K M a) B Φ μ →
  (∀ τ τ' : K →+* Qb, (∀ x : K, (x : Qb) ∈ k → τ x = τ' x) → τ ≠ τ' → (τ ∈ Φ ↔ τ' ∉ Φ)) ∧
  ∃ B₂ : Finset ℕ, ∀ (P : Ideal Zb) (s : G) (v v' : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ)
    (x' : (v'.adicCompletion K)ˣ), P.IsMaximal → Off B₂ P → s ∈ Gal k → s ∉ Gal K → P.under (𝓞 K) = v.asIdeal →
    (s • P).under (𝓞 K) = v'.asIdeal → Valued.v (x : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
    Valued.v (x' : v'.adicCompletion K) = WithZero.exp (-1 : ℤ) →
    (μ (WeilDeligneTheory.R.atF v x) : Qb) * μ (WeilDeligneTheory.R.atF v' x') * normOfPlaceUnder K P = 1
def SystemAutomorphicInduction : Prop := ∀ (k K M N : Fld) [NumberField k] [IsCMField k] [NumberField K] (a : Ideal Zb → M) (B B' B₁ : Finset ℕ)
  (b : ℕ) Φ μ, Dat k M N a B b → IsQuadraticExtensionFld k K → (∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0) →
  IsAlgebraicFrobeniusRootCharacter K M (aK k K M a) B₁ Φ μ → ∀ σ : M →+* ℂ, IsoFor k fun P => σ (a P)
def IsobaricSumCuspidalOrCharacters : Prop := ∀ (k : Fld) [NumberField k] (t : Ideal Zb → ℂ), IsoFor k t → CompatibleSystemModularity.CuspFor k t ∨ CompatibleSystemModularity.CharsFor k t
def AllOf : Prop := CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM → MuG → ResiduallyReducibleOverQuadratic → SystemAutomorphicInduction → IsobaricSumCuspidalOrCharacters → CompatibleSystemModularity.SysAll
end DerivedPatching.K
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
open GaloisComparison (qq)
noncomputable section
namespace DerivedPatching.CompatibleSystemQuadratic
variable {l : ℕ} [Fact l.Prime] {k K : Fld} {P : Ideal Zb} {φ ψ : G}

theorem q_spl (fk : FiniteDimensional ℚ k) (q : IsQuadraticExtensionFld k K) (hP : P.IsMaximal) (h : IsFrob k P ψ) (m : ψ ∈ Gal K) :
    qq K P = qq k P ∧ IsFrob K P ψ := by
  have := q.fd
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ q.le P
  have w : ψ ∈ WeilDeligneTheory.WW K P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) q.le ▸ Subgroup.mem_inf.2 ⟨WeilDeligneTheory.mem_weilGroup_of_isFrob h, m⟩
  have d := WeilDeligneTheory.deg_sub q.le hf w
  rw [WeilDeligneTheory.deg_frob h] at d
  obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) d.symm
  exact ⟨by simpa using hf, (WeilDeligneTheory.deg_eq_one w).1 (by simpa using d.symm)⟩

theorem q_in (fk : FiniteDimensional ℚ k) (q : IsQuadraticExtensionFld k K) (hP : P.IsMaximal) (hu : Ine P ⊓ Gal k ≤ Gal K) (h : IsFrob k P ψ)
    (m : ψ ∉ Gal K) : qq K P = qq k P ^ 2 ∧ IsFrob K P (ψ * ψ) := by
  have := q.fd
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ q.le P
  have w0 := WeilDeligneTheory.mem_weilGroup_of_isFrob h
  have w : ψ * ψ ∈ WeilDeligneTheory.WW K P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) q.le ▸ Subgroup.mem_inf.2 ⟨mul_mem w0 w0, q.two _ h.1 _ h.1 m m⟩
  have d := WeilDeligneTheory.deg_sub q.le hf w
  rw [WeilDeligneTheory.deg_mul w0 w0, WeilDeligneTheory.deg_frob h] at d
  have f1 : f ≠ 1 := by
    rintro rfl
    obtain ⟨χ, hχ⟩ := WeilDeligneTheory.ex_frob K P
    have d' := WeilDeligneTheory.deg_sub q.le hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hχ)
    rw [WeilDeligneTheory.deg_frob hχ] at d'
    have := hu (WeilDeligneTheory.frob_dec h (WeilDeligneTheory.weilGroup_le_of_le q.le (WeilDeligneTheory.mem_weilGroup_of_isFrob hχ)))
    rw [d', mul_mem_cancel_right hχ.1] at this
    exact m (by simpa using this)
  obtain rfl : f = 2 := ((Nat.dvd_prime Nat.prime_two).1 (Int.natCast_dvd_natCast.1 ⟨_, d⟩)).resolve_left f1
  exact ⟨hf, (WeilDeligneTheory.deg_eq_one w).1 (by push_cast at d; omega)⟩

theorem frob_down (fk : FiniteDimensional ℚ k) (q : IsQuadraticExtensionFld k K) (hP : P.IsMaximal) (h : loc k P ≤ Gal K) (hφ : IsFrob K P φ) :
    IsFrob k P φ := by
  have := q.fd
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob k P
  have e := (q_spl fk q hP hψ (h (WeilDeligneTheory.weilGroup_le_loc (WeilDeligneTheory.mem_weilGroup_of_isFrob hψ)))).1
  exact ⟨Gal_anti q.le hφ.1, fun x => by have := hφ.2 x; rwa [show Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = Nat.card (𝓞 k ⧸ P.under (𝓞 k)) from e] at this⟩

theorem frob_out (fk : FiniteDimensional ℚ k) (q : IsQuadraticExtensionFld k K) (hP : P.IsMaximal) (hu : Ine P ⊓ Gal k ≤ Gal K)
    (h : ¬ loc k P ≤ Gal K) (hψ : IsFrob k P ψ) : ψ ∉ Gal K := fun m => h fun d hd => by
  have := q.fd
  have := nf k
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc K q.le hψ hd.2 hd.1
  exact mul_mem (mul_mem (pow_mem m j) (hu hi)) hn
end DerivedPatching.CompatibleSystemQuadratic
end
end
