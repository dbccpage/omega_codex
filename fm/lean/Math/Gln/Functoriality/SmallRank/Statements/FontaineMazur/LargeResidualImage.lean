import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace RankTwoAutomorphy

def residuePrimeField (p : ℕ) [Fact p.Prime] : Subring (ladicResidueField p) := (Int.castRingHom (ladicResidueField p)).range

def HasBigResidualImage {p : ℕ} [Fact p.Prime] (F : Fld) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) : Prop :=
  ∃ Y : GL (Fin 2) (ladicResidueField p),
    (∀ g ∈ Gal F, ∀ i j, (Y * red r g * Y⁻¹).val i j ∈ residuePrimeField p) ∧
    ∀ M : GL (Fin 2) (ladicResidueField p), (∀ i j, M.val i j ∈ residuePrimeField p) → M.val.det = 1 →
      ∃ g ∈ Gal F, Y * red r g * Y⁻¹ = M

def satakeHeckePolynomialNat {F : Fld} [NumberField F] (u : ℕ) (v : HeightOneSpectrum (𝓞 F)) (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ u * z)).prod

def AutomorphyBigResidualImage : Prop := ∀ (p u : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsTotallyReal F]
  (ι : Ql p ≃+* ℂ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), 7 ≤ p → Odd u → ¬ p ∣ u →
  IsRep F (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal F, r g = 1) →
  (∀ (ψ : Qb →+* ℂ) (c : AbsGaloisRat), (∀ x, ψ (c x) = starRingEnd ℂ (ψ x)) → (gen r c).val.det = -1) →
  (∃ N : ℕ, 0 < N ∧ ∀ g ∈ Gal F, ((gen r g).val.det * eps p g ^ u) ^ N = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
    (∃ F' : Fld, F ≤ F' ∧ FiniteDimensional ℚ F' ∧ ∀ j, Ind j P → IsCrystallineRep (localGaloisSubgroup j F' P) (pullbackToLocalGalois j (gen r))) ∧
    ∀ j, Ind j P → HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (gen r)) 1 ({0, (u : ℤ)} : Multiset ℤ)) →
  HasBigResidualImage F r →
  ∃ φ : RamanujanSelberg.G F 2 → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ ({(u : ℂ) / 2, -((u : ℂ) / 2)} : Multiset ℂ)) ∧
    ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P →
      v.asIdeal = P.under (𝓞 F) → ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ s, IsFrob F P s →
        (gen r s⁻¹).val.charpoly.map ι.toRingHom = satakeHeckePolynomialNat u v a

end RankTwoAutomorphy
