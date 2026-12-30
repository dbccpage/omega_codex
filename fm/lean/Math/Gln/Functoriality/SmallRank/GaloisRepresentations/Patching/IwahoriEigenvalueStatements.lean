import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 U2 bc)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace RankTwoModularityLifting
def IsIwahoriHeckeEigenvector {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {M : Type} [AddCommGroup M] [Module ℂ M]
    (ρ : Representation ℂ (Gv v 2) M) (ϖ : (Fv v)ˣ) (y : M) (c : ℂ) : Prop :=
  hkR ρ (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) y = c • y
namespace T
def UEig : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (𝒰 : DefiniteUnitaryDatum₂ 2 K)
  (r : 𝒰.X → Rep 2 (Ol l)) (S : Finset (TameTaylorWilesSystems.Pl K)) (R : Rep 2 (Ol l)) (B : Finset ℕ) (Φ : 𝒰.Γ → ℂ) (w : TameTaylorWilesSystems.Pl K) ϖ c,
  PolarisedDeformation.CM (PolarisedDeformation.kp K) K → PolarisedDeformation.Lrg 4 l K → IsGal 𝒰 ι r → Triv S (red R) → IsRep (Gal K) R →
  Φ ∈ ParahoricCharacterForms 𝒰.D 𝒰.Δ S (iwahoriLevelType K 2) 1 → Φ ≠ 0 → (∀ w' P φ, Fr S w' → Ov w' P → Off B P → IsFrob K P φ →
    IsSphericalHeckeEigenform 𝒰 Φ w' (ι (gen R φ⁻¹).val.trace)) → w ∈ S → Unif ϖ → IsIwahoriHeckeEigenvector (tr 𝒰.D w) ϖ Φ c → ‖ι.symm c - 1‖ < 1
def D1U : Prop := BaseChangeAndInduction.Glob → QuaternionJacquetLanglands.GL2ToQuaternionTransfer → ∀ (K : Fld) [NumberField K] (Q : Quat K) (U : Set (Ideal Zb)) (π : Cusp K (Fin 2))
  (v : TameTaylorWilesSystems.Pl K) ϖ c (y : (π.loc v).Y), TR K → 1 < Module.finrank ℚ K → Soft Q → (PlacesUnder K U).Finite →
  (∀ P ∈ U, ∀ g ∈ Gal K, g • P ∈ U) → TotallyRealModularity.Lev U π → v ∈ PlacesUnder K U → y ≠ 0 → y ∈ Iso (π.loc v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 →
  IsIwahoriHeckeEigenvector (π.loc v).π ϖ y c → ∃ f, f ≠ 0 ∧ IsQuaternionicFormOfLevel Q (PlacesUnder K U) f ∧ IsIwahoriHeckeEigenvector (jr v) ϖ f c ∧
    ∀ P hP, P ∉ U → IsHeckeEigenform₃ f (TotallyRealModularity.pl K P hP) (-(TotallyRealModularity.hp2 π P hP).coeff 1)
def U1U : Prop := ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C) (f : FiniteAdelicGL2 K → ℂ) (Φ : U2 C → ℂ)
  (w : TameTaylorWilesSystems.Pl L) (v : TameTaylorWilesSystems.Pl K) P ϖ c, Dec Q C → (∀ (g : U2 C) d z, g.1 = bc K L d * sc z → Φ g = f d) → Ov w P → Ov v P →
  Gd (PolarisedDeformation.kp L) ∅ w → f ∈ Iso (jr v) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 → Unif ϖ → IsIwahoriHeckeEigenvector (jr v) ϖ f c →
  ∃ ϖ', Unif ϖ' ∧ IsIwahoriHeckeEigenvector (tr 𝒟.D w) ϖ' Φ c
end T
end RankTwoModularityLifting
