import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.KernelFactor
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Matrix NumberField IsDedekindDomain TensorProduct
open scoped Classical
namespace ArtinGalois.KernelFactor
open ArtinGalois.HermitianSpaceCohomology ArtinGalois.MiddleSpaceCells ArtinGalois.TSpace ArtinGalois.SmoothComplexQuotients
open ArtinGalois.CyclicTateCohomology (Sp hG)
open ArtinSoluble.Z.K (CMTypeData)

def SdY : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (A : Matrix (Fin N) (Fin N) K), Laws 𝒰 A ∧
  (∀ (g : U B.X A × 𝒰) a d (t : Fin (d + 1) → RealMajorant B N),
    straightSimplexSubdivision A (actF g.1.1 g.2.1 a) (majorantAction₂ g.1.1 ∘ t) = (straightSimplexSubdivision A a t).mapDomain (g • ·)) ∧
  (∀ a d (t : Fin (d + 1) → RealMajorant B N), Valid A a → (∀ j, t j ∈ cone) → ∀ y, straightSimplexSubdivision A a t y ≠ 0 →
    y ∈ (listBase (SmallY A)).ok ∧ (listBase (SmallY A)).dim y = d ∧ (∀ v ∈ (y : List _), v.1 = a) ∧
    (Bd A 1 a.1 (Set.range t) → ∀ v ∈ (y : List _), VertexShortVectorSpan v ≠ ⊥)) ∧
  ∀ a d (t : Fin (d + 2) → RealMajorant B N), (straightSimplexSubdivision A a t).sum (fun y e => e • (listBase (SmallY A)).bd y) =
    ∑ j : Fin (d + 2), (-1 : ℤ) ^ j.val • straightSimplexSubdivision A a (t ∘ j.succAbove)

def SdZ : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) (C : Type) [Group C] (Cl : Type) [MulAction C Cl]
  (Xc : EquivariantCellComplex C Cl) (ofC : C → Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ) (kk : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
  (Z : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂),
  (∀ (g : EqualDetSubgroup 𝒰 Cg kk) y, Z.bd (g • y) = (Z.bd y).mapDomain (g • ·)) ∧
  (∀ (g : EqualDetSubgroup 𝒰 Cg kk) e y, Z.sd e (g • y) = (Z.sd e y).mapDomain (g • ·)) ∧
  (∀ y x, Z.bd y x ≠ 0 → Z.face x y ∧ Z.bd y x = Xc.inc (Z.proj y) (Z.proj x)) ∧
  (∀ y s, Z.sd (Xc.dim (Z.proj y)) y s ≠ 0 → List.length s = Xc.dim (Z.proj y) + 1 ∧ List.Pairwise Z.face s ∧
    ∀ x ∈ (s : List _), Z.face x y) ∧
  ∀ y e, Xc.dim (Z.proj y) = e + 1 → (Z.sd (e + 1) y).sum (fun s c => c • (listBase fun s : List Z.Ct => s.Pairwise Z.face).bd s) =
    (Z.bd y).sum fun x c => c • Z.sd e x

def SysEx : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) (C : Type) [Group C] (Cl : Type) [MulAction C Cl]
  (Xc : EquivariantCellComplex C Cl) (ofC : C → Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ) (kk : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
  (Z : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂)
  (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : EqualDetSubgroup 𝒰 Cg kk → M →ₗ[R] M),
  ρ 1 = LinearMap.id → (∀ g h, ρ (g * h) = ρ g ∘ₗ ρ h) → ∃ F : EquivariantLocalSystem Xc R M, Z.IsSysOf F.toSys ρ

def FreeActionOnSmallLists : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) [Fact p.Prime] (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (A : Matrix (Fin N) (Fin N) K),
  p ≠ 2 → IsLevel B N 𝒰 → Positive B.X A → (listBase (SmallY (B := B) A)).Free (U B.X A × 𝒰)

def SettingsFreeWithSections : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) (C : Type) [Group C] (Cl : Type) [MulAction C Cl]
  (Xc : EquivariantCellComplex C Cl) (ofC : C → Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ) (kk : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
  (Z : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂) [Fact p.Prime]
  (k₁ k₂ : Type) [Field k₁] [NumberField k₁] [Algebra k₁ K] [Field k₂] [NumberField k₂] [Algebra k₂ K] (X₁ : CMTypeData k₁ p) (X₂ : CMTypeData k₂ p)
  (n₁ n₂ : Type) [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (W₁ : ArtinGalois.T.Herm n₁ X₁) (W₂ : ArtinGalois.T.Herm n₂ X₂)
  (V₁ : Sp W₁ B.X (Fin (N + 1) × Fin N)) (V₂ : Sp W₂ B.X (Fin N × Fin (N + 1))) (A' : Matrix (Fin N) (Fin N) K)
  (R : Type) [CommRing R] [Algebra (O X₁) R] [Algebra (O X₂) R] (l : ℕ) (D : KerData Z V₁ V₂ A' R l), KernelStandingHypotheses V₁ V₂ A' l (𝒰 := 𝒰) →
  ((setup₁ Z V₁ R l).IsEquivariantIsotropicSystem ∧ (setup₁ Z V₁ R l).𝔹.Free (Z.G 1) ∧ (setup₁ Z V₁ R l).IsHomOmegaCocycle D.R₁ 0 D.sec₁) ∧
  ((setup₂ Z V₂ A' R l).IsEquivariantIsotropicSystem ∧ (setup₂ Z V₂ A' R l).𝔹.Free (Z.G A') ∧ (setup₂ Z V₂ A' R l).IsHomOmegaCocycle D.R₂ 0 D.sec₂)

def KernelFactorActionWellDefined : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) (C : Type) [Group C] (Cl : Type) [MulAction C Cl]
  (Xc : EquivariantCellComplex C Cl) (ofC : C → Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ) (kk : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
  (Z : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂) [Fact p.Prime]
  (k₁ k₂ : Type) [Field k₁] [NumberField k₁] [Algebra k₁ K] [Field k₂] [NumberField k₂] [Algebra k₂ K] (X₁ : CMTypeData k₁ p) (X₂ : CMTypeData k₂ p)
  (n₁ n₂ : Type) [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (W₁ : ArtinGalois.T.Herm n₁ X₁) (W₂ : ArtinGalois.T.Herm n₂ X₂)
  (V₁ : Sp W₁ B.X (Fin (N + 1) × Fin N)) (V₂ : Sp W₂ B.X (Fin N × Fin (N + 1))) (A' : Matrix (Fin N) (Fin N) K)
  (R : Type) [CommRing R] [Algebra (O X₁) R] [Algebra (O X₂) R] (l : ℕ) (D : KerData Z V₁ V₂ A' R l)
  (M : Type) [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M),
  D.actDual ρ 1 = LinearMap.id ∧ (∀ g h, D.actDual ρ (g * h) = D.actDual ρ g ∘ₗ D.actDual ρ h) ∧
  ∀ g, ∀ x ∈ D.Inv ρ, D.actBig g x ∈ D.Inv ρ

def KernelFactorCocycle : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) (C : Type) [Group C] (Cl : Type) [MulAction C Cl]
  (Xc : EquivariantCellComplex C Cl) (ofC : C → Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ) (kk : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
  (Z : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂) [Fact p.Prime]
  (k₁ k₂ : Type) [Field k₁] [NumberField k₁] [Algebra k₁ K] [Field k₂] [NumberField k₂] [Algebra k₂ K] (X₁ : CMTypeData k₁ p) (X₂ : CMTypeData k₂ p)
  (n₁ n₂ : Type) [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (W₁ : ArtinGalois.T.Herm n₁ X₁) (W₂ : ArtinGalois.T.Herm n₂ X₂)
  (V₁ : Sp W₁ B.X (Fin (N + 1) × Fin N)) (V₂ : Sp W₂ B.X (Fin N × Fin (N + 1))) (A' : Matrix (Fin N) (Fin N) K)
  (R : Type) [CommRing R] [Algebra (O X₁) R] [Algebra (O X₂) R] (l : ℕ) (D : KerData Z V₁ V₂ A' R l)
  (M : Type) [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
  (o : Fin (dimY B N) ≃ B.Cx × Fin N × Fin N) (ch : Chain B N) (t : Test A' ρ) (β₁ : Z.S 1 → D.B₁ →ₗ[O X₁] R)
  (β₂ : Z.S A' → D.B₂ →ₗ[O X₂] R) (F₂ : Sys Xc R (Module.Dual R (D.Inv ρ))), KernelStandingHypotheses V₁ V₂ A' l (𝒰 := 𝒰) → IsFund 1 𝒰 o 1 ch →
  Z.IsSysOf F₂ (D.actDual ρ) → D.IsTheta β₁ β₂ →
  ECocycle (cochains F₂) compactSupp ((W₁.index : ℤ) + W₂.index - dimY B N) (D.ker ch t β₁ β₂ F₂)

def KerUniq : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) (C : Type) [Group C] (Cl : Type) [MulAction C Cl]
  (Xc : EquivariantCellComplex C Cl) (ofC : C → Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ) (kk : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
  (Z : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂) [Fact p.Prime]
  (k₁ k₂ : Type) [Field k₁] [NumberField k₁] [Algebra k₁ K] [Field k₂] [NumberField k₂] [Algebra k₂ K] (X₁ : CMTypeData k₁ p) (X₂ : CMTypeData k₂ p)
  (n₁ n₂ : Type) [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (W₁ : ArtinGalois.T.Herm n₁ X₁) (W₂ : ArtinGalois.T.Herm n₂ X₂)
  (V₁ : Sp W₁ B.X (Fin (N + 1) × Fin N)) (V₂ : Sp W₂ B.X (Fin N × Fin (N + 1))) (A' : Matrix (Fin N) (Fin N) K)
  (R : Type) [CommRing R] [Algebra (O X₁) R] [Algebra (O X₂) R] (l : ℕ) (D : KerData Z V₁ V₂ A' R l)
  (M : Type) [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
  (o : Fin (dimY B N) ≃ B.Cx × Fin N × Fin N) (ch : Chain B N) (t : Test A' ρ) (β₁ β₁' : Z.S 1 → D.B₁ →ₗ[O X₁] R)
  (β₂ β₂' : Z.S A' → D.B₂ →ₗ[O X₂] R) (F₂ : Sys Xc R (Module.Dual R (D.Inv ρ))), KernelStandingHypotheses V₁ V₂ A' l (𝒰 := 𝒰) → IsFund 1 𝒰 o 1 ch →
  Z.IsSysOf F₂ (D.actDual ρ) → D.IsTheta β₁ β₂ → D.IsTheta β₁' β₂' →
  IsEquivariantCoboundary (cochains F₂) compactSupp ((W₁.index : ℤ) + W₂.index - dimY B N) (D.ker ch t β₁ β₂ F₂ - D.ker ch t β₁' β₂' F₂)

def KerEx : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : HermitianSpaceCohomology.Base K p) (N : ℕ) (C : Type) [Group C] (Cl : Type) [MulAction C Cl]
  (Xc : EquivariantCellComplex C Cl) (ofC : C → Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ) (kk : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
  (Z : Cov C Xc ofC 𝒰 Cg kk Q₀ good₂) [Fact p.Prime]
  (k₁ k₂ : Type) [Field k₁] [NumberField k₁] [Algebra k₁ K] [Field k₂] [NumberField k₂] [Algebra k₂ K] (X₁ : CMTypeData k₁ p) (X₂ : CMTypeData k₂ p)
  (n₁ n₂ : Type) [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (W₁ : ArtinGalois.T.Herm n₁ X₁) (W₂ : ArtinGalois.T.Herm n₂ X₂)
  (V₁ : Sp W₁ B.X (Fin (N + 1) × Fin N)) (V₂ : Sp W₂ B.X (Fin N × Fin (N + 1))) (A' : Matrix (Fin N) (Fin N) K)
  (R : Type) [CommRing R] [Algebra (O X₁) R] [Algebra (O X₂) R] (l : ℕ) (D : KerData Z V₁ V₂ A' R l)
  (M : Type) [AddCommGroup M] [Module R M] (ρ : Representation R 𝒰 M)
  (o : Fin (dimY B N) ≃ B.Cx × Fin N × Fin N) (ch : Chain B N) (T : Type) (test : T → Test A' ρ),
  KernelStandingHypotheses V₁ V₂ A' l (𝒰 := 𝒰) → IsFund 1 𝒰 o 1 ch → ∃ (F₂ : Sys Xc R (Module.Dual R (D.Inv ρ))) (Ker : T → EquivariantCochain F₂),
    D.RealKer ch F₂ test Ker ∧ ∀ τ, ECocycle (cochains F₂) compactSupp ((W₁.index : ℤ) + W₂.index - dimY B N) (Ker τ)

def FreeActionOfSubdivision : Prop := SdY → FreeActionOnSmallLists
def SettingsFreeOfParts : Prop := ListBase → Coinv → CoinvariantCovariance → PullC → SubquotientMapSpec → SdY → FreeActionOnSmallLists → SettingsFreeWithSections
def KernelFactorCocycleOfParts : Prop := ListBase → HomValuedCocycle → SdY → SdZ → SettingsFreeWithSections → KernelFactorActionWellDefined → KernelFactorCocycle
def N_KerUniq : Prop := ListBase → HomValuedCocycle → HomValuedCoboundary → SdY → SdZ → SettingsFreeWithSections → KernelFactorActionWellDefined → KerUniq
def N_KerEx : Prop := LExists → SysEx → SettingsFreeWithSections → KernelFactorActionWellDefined → KernelFactorCocycle → KerEx

end ArtinGalois.KernelFactor
