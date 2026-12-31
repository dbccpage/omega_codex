import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Zeros
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂
variable {p n h : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O k : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [Field k]

def RegAt [Algebra O k] (T : F.Lev) (Z : ZetaOperators h F O) (Em : Matrix (Fin h) (Fin h) k) (χ' : F.G →* Oˣ) : Prop :=
  ∀ (A : Type) [CommRing A] (j : k →+* A) (x : Iwasawa O (ClassGroupModTorsion T) →+* A), (∀ a, x (algebraMap O _ a) = j (algebraMap O k a)) →
    (∀ b, der χ' b 1 ≠ 0 → IsUnit (x b)) → Em.map j * (Z T).map x * Em.map j ∣ Em.map j * (Z T).map x

def lets [Algebra O k] (Z : ZetaOperators h F O) (c : k) : Name S → Matrix (Fin h) (Fin h) k := fun ν => c • Z.at_ (algebraMap O k) ν.l

structure Hyp [IsDomain O] [IsDiscreteValuationRing O] [Algebra O k] [IsFractionRing O k] (S : F.Lev) (ρ : MatRep F.G (Fin n) O) (χ : F.G →* Oˣ) (g : F.G)
    (Z : ZetaOperators h F O) (c : k) (μ : ∀ T : F.Lev, Iwasawa O (ClassGroupModTorsion T)) (e : List (Name S) →₀ k) : Prop where
  f1 : F.F1
  large : S.Large
  deep : S.IsDeep
  pair : IsPair S ρ χ
  reg : IsReg S ρ χ g
  sp : (ρ g).charpoly.Splits
  zero : der χ (xi S ρ) 1 = 0
  sm : Smooth χ (xi S ρ)
  fib : IsFibre S Z (algebraMap O k)
  hc : c ≠ 0
  hμ : ∀ T, IsDeepModulus S T → Associated (μ T) (xi T ρ)
  idem : IsIdem p (lets Z c) (fun ν : Name S => algebraMap O k (integral (μ ν.T) ν.l)) {ν | IsGood S ν.T ρ χ} e

end ArtinAllFieldsProofs.NoPoleAtZeros
