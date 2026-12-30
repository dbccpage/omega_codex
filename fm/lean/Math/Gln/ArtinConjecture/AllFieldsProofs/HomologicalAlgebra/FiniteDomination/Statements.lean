import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Defs
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Lemmas

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsProofs.Dim

open CategoryTheory Limits Matrix ArtinSoluble.L.Op.FiniteDomination ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad

def MinkowskiLevelThreeTorsionFree : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R], Prime (3 : R) →
    (∀ x : R, (∀ k : ℕ, (3 : R) ^ k ∣ x) → x = 0) →
    ∀ (N m : ℕ) (A : Matrix (Fin N) (Fin N) R), 0 < m → (1 + (3 : R) • A) ^ m = 1 → A = 0

def U3Free : Prop :=
  ∀ (N : ℕ) (γ : GL (Fin N) ℚ) (b : GL (Fin N) (Af ℚ)),
    b⁻¹ * GeneralLinearGroup.map (algebraMap ℚ (Af ℚ)) γ * b ∈ U3 N → IsOfFinOrder γ → γ = 1

def FreeActionOfMinkowskiThree : Prop := MinkowskiLevelThreeTorsionFree → U3Free

def U3Open : Prop := ∀ N : ℕ, IsOpen (U3 N : Set (GL (Fin N) (Af ℚ)))

def U3Compact : Prop := ∀ N : ℕ, IsCompact (U3 N : Set (GL (Fin N) (Af ℚ)))

def LevelThreeFiniteDomination : Prop :=
  ∀ N : ℕ, letI := levelThreeCosetAction N; Nonempty (Dominated (GL (Fin N) ℚ) (GL (Fin N) (Af ℚ) ⧸ U3 N))

def Dom3Join : Prop := U3Open → U3Compact → U3Free → LevelThreeFiniteDomination

def LevelThreeFixesBasePoint : Prop :=
  ∀ (N : ℕ) (γ : GL (Fin N) ℤ), γ ∈ Gamma3 N →
    letI := levelThreeCosetAction N; GeneralLinearGroup.map (Int.castRingHom ℚ) γ • levelThreeBasePoint N = levelThreeBasePoint N

def DomList : Prop :=
  ∀ (G 𝒜 Γ : Type) [Group G] [MulAction G 𝒜] [Group Γ] (_ : Dominated G 𝒜) (a : 𝒜) (ι : Γ →* G),
    Function.Injective ι → (∀ γ : Γ, ι γ • a = a) →
    ∃ (L : ℕ) (F : Ch Γ →ₗ[ℤ] Ch Γ), ListEndo Γ F L

def ListStd : Prop :=
  ∀ (Γ : Type) [Group Γ] (F : Ch Γ →ₗ[ℤ] Ch Γ) (L : ℕ), ListEndo Γ F L →
    ∃ φ : (Rep.standardResolution ℤ Γ).complex ⟶ (Rep.standardResolution ℤ Γ).complex,
      φ ≫ (Rep.standardResolution ℤ Γ).π = (Rep.standardResolution ℤ Γ).π ∧
      ∀ n : ℕ, L ≤ n → φ.f n = 0

def ResBound : Prop :=
  ∀ (Γ : Type) [Group Γ] (P : ProjectiveResolution (Rep.trivial ℤ Γ ℤ)) (φ : P.complex ⟶ P.complex)
    (L : ℕ), φ ≫ P.π = P.π → (∀ n : ℕ, L ≤ n → φ.f n = 0) → HomologicalDimensionLE Γ L

def DominationHomologyBound : Prop :=
  ∀ (G 𝒜 Γ : Type) [Group G] [MulAction G 𝒜] [Group Γ], Nonempty (Dominated G 𝒜) →
    ∀ (a : 𝒜) (ι : Γ →* G), Function.Injective ι → (∀ γ : Γ, ι γ • a = a) → ∃ b0 : ℕ, HomologicalDimensionLE Γ b0

def DomHDJoin : Prop := DomList → ListStd → ResBound → DominationHomologyBound

def BridgeJoin : Prop := LevelThreeFiniteDomination → LevelThreeFixesBasePoint → DominationHomologyBound → Bridge

end ArtinAllFieldsProofs.Dim

end
