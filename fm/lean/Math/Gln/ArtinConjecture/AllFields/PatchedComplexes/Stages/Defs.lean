import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Defs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinAllFields.CyclicPatchedModules Zeta
open ArtinAllFields.Cx (Af Pl Side Pos Ker IsClassFn IsLev IsChar part princ unif IsSUnit)
variable {p N r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]

variable (K R) in
structure StChains where
  Y : CyclicPatchedModules.Cx R
  Z : Set (Pl K) → ((Af K)ˣ → R) → (Y ⟶ Y)
  T : Pl K → ℕ → (Y ⟶ Y)

@[reducible] def ord (X : Side p K) (S : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Rˣ) (A : Set (Pos K)) (c : Ker N N K R) : StChains K R :=
  ⟨ordinaryComplex X S δ A, fun T => ordinaryZetaOperator X S δ A T c, ordinaryHeckeOperator X S δ A⟩

variable (p R) in
inductive StName (S S' : Set (Pl K)) : Type
  | zeta (T : Set (Pl K)) (le : S' ⊆ T) (lev : IsLev p T) (la : (Af K)ˣ → R) (h : IsClassFn T la)
  | hecke (v : Pl K) (h : v ∉ S) (k : ℕ)

def StChains.op (C : StChains K R) {S S' : Set (Pl K)} : StName p R S S' → (C.Y ⟶ C.Y)
  | .zeta T _ _ la _ => C.Z T la
  | .hecke v _ k => C.T v k

variable {X : Side p K} (κ : X.KroneckerData R) (S : Set (Pl K)) (χ : (Af K)ˣ →* Rˣ)

def down (la : (Af K)ˣ → R) (x : (Af K)ˣ) : R := zetaOne κ S fun h => la (x * h) * χ h

def StKills (𝔟 : Ideal R) (la : (Af K)ˣ → R) : Prop := IsClassFn S la ∧ RankOneChains.IsPolar p S fun x => Ideal.Quotient.mk 𝔟 (la x * χ x)

variable (p)

variable {S} in
def IsRaise {v : Pl K} (hv : v ∉ S) (x : Fin N → R) (𝔡 : Ideal R) (k : ℕ) (C C' : StChains K R) : Prop :=
  let 𝔟 := Ideal.span {(p : R)} ⊔ 𝔡
  let Δ := ∏ a ∈ (Finset.univ : Finset (Fin N)).offDiag, (x a.1 - x a.2)
  ∃ (L : OperatorComplex R (StName p R S (insert v S))) (α : Mat L.X C'.Y) (β : Mat C'.Y L.X),
    OperatorComplex.IsKoszul ((List.range N).map fun i =>
      (.hecke v hv (i + 1), (∏ j, (1 - Polynomial.C (x j) * Polynomial.X)).coeff (i + 1))) ⟨C.Y, C.op⟩ L ∧
    IsChainMapMod 𝔡 0 α ∧ (∀ a, (∀ i, a ≠ .hecke v hv i) → Inter 𝔡 0 α (L.op a) (C'.op a)) ∧
    IsChainMapMod 𝔟 0 β ∧ Null 𝔟 0 (β ∘[0] α - Δ ^ k • mat (𝟙 L.X)) ∧ Null 𝔟 0 (α ∘[0] β - Δ ^ k • mat (𝟙 C'.Y))

def StageLevel (N k : ℕ) : Prop :=
  ∀ (K R : Type) [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K)) (v : Pl K) (hv : v ∉ S)
    (δ : Fin N → (Af K)ˣ →* Rˣ) (A : Set (Pos K)) (c : Ker N N K R), IsLev p S → IsChar p (insert v S) δ → X.IsSupp S A → X.IsKernel c →
    IsRaise p hv (fun i => (δ i (unif v) : R)) (.span {r | ∃ x i, IsSUnit ∅ x ∧ r = (δ i (part {v} x) : R) - 1}) k
      (ord X S δ A c) (ord X (insert v S) δ A c)

def IsSame (C' C : StChains K R) : Prop := ∃ f : HomotopyEquiv C'.Y C.Y, ∀ a : StName p R S S, Inter ⊥ 0 (mat f.hom) (C'.op a) (C.op a)

def StageSwap (N a b : ℕ) : Prop :=
  ∀ (K R : Type) [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K)) (v : Pl K)
    (δ δ' : Fin N → (Af K)ˣ →* Rˣ) (A : Set (Pos K)) (c : Ker N N K R) (s : Equiv.Perm (Fin N)), IsChar p S δ → IsChar p S δ' → v ∈ S →
    X.IsSupp (S \ {v}) A → X.IsKernel c → (p : R) ^ a = 0 → (∀ i, δ i ^ p ^ a = 1) → Ideal.absNorm v.asIdeal ≡ 1 [MOD p ^ b] →
    (∀ i x, δ' i (part S x) = δ i (part (S \ {v}) x) * δ (s i) (part {v} x)) → IsSame p S (ord X S δ' A c) (ord X S δ A c)

end ArtinAllFields.Pat
