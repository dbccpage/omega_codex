import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalSpaces
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ExchangeFrameAlgebra
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ}

def exchangeIntervals (c m i : ℕ) : ℕ := if c ≤ i ∧ i ≤ c + m then i + m + 1 else if c + m + 1 ≤ i ∧ i ≤ c + 2 * m + 1 then i - m - 1 else i
def exchangeIndexMap (c m : ℕ) (i : Fin (n + 1)) : Fin (n + 1) := Fin.ofNat _ (exchangeIntervals c m i.1)

section
variable {R : Type} [CommRing R]
def xMat (c m : ℕ) (W : Set (WildPrime F)) (ζ : R) (t : Fin n → R) (v : WildPrime F) : Mat n R :=
  let N : Mat n R := .of fun i k => if c ≤ k.1 ∧ k.1 ≤ c + m ∧ i.1 = k.1 + m + 1 then
    ζ * ∏ j : Fin n with (c ≤ j.1 ∧ j.1 ≤ c + 2 * m) ∧ ¬ (k.1 ≤ j.1 ∧ j.1 < i.1), t j else 0
  1 + if v ∈ W then if up v.1 then N else N.transpose else 0
def xPar (c m : ℕ) (W : Set (WildPrime F)) (P : Par F n R) : Par F n R := ⟨P.w, fun v g i => P.δ v g (if v ∈ W then exchangeIndexMap c m i else i)⟩
def xLoc (c m : ℕ) (W : Set (WildPrime F)) (ζ : R) (P : Loc F n R) : Loc F n R :=
  ⟨xPar c m W P.toPar, P.t, fun v g => unipotentConj P.t (xMat c m W ζ P.t v) (P.c v g)⟩
end

variable (O n) in
def localExchangeSubstitution (c m : ℕ) (W : Set (WildPrime F)) (ζ : O) : 𝕃 O F n →ₐ[O] 𝕃 O F n := (xLoc c m W (algebraMap O (𝕃 O F n) ζ) (uL O F n)).hom O

def xCond (𝔠 : Cond F) (c m : ℕ) (W : Set (WildPrime F)) : Cond F := { 𝔠 with wt := fun v i => if v ∈ W then 𝔠.wt v (exchangeIntervals c m i) else 𝔠.wt v i }

variable (O n) in
def twoFlagLocalIdeal (𝔠 : Cond F) (c m : ℕ) (W : Set (WildPrime F)) (ζ : O) : Ideal (𝕃 O F n) :=
  𝔠.loc O n ⊔ ((xCond 𝔠 c m W).loc O n).map (localExchangeSubstitution O n c m W ζ)

variable (O n) in
def xUnit (c m : ℕ) (ζ : O) : 𝕃 O F n := algebraMap O (𝕃 O F n) ζ * ∏ j : Fin n with c ≤ j.1 ∧ j.1 ≤ c + 2 * m, (uL O F n).t j

def SmoothXHead : Prop :=
  ∀ (𝔠 : Cond F) (_ : 𝔠.Valid n) (_ : F.F1) (c m : ℕ) (_ : c + 2 * m + 1 ≤ n) (W : Set (WildPrime F)) (_ : ∀ v ∈ W, v ∉ 𝔠.tie)
    (_ : ∀ v ∈ W, ∀ j ∈ 𝔠.cut v, j < c ∨ c + 2 * m < j) (ζ : O) (𝔭 : Ideal (𝕃 O F n)) (_ : 𝔭.IsPrime)
    (_ : twoFlagLocalIdeal O n 𝔠 c m W ζ ≤ 𝔭) (_ : (uL O F n).Avoids O 1 𝔭) (_ : xUnit O n c m ζ ∉ 𝔭),
    SmoothAt (Algebra.ofId O _) (𝔠.coef O) (twoFlagLocalIdeal O n 𝔠 c m W ζ) 𝔭

end ArtinAllFieldsProofs.ExchangeFrameAlgebra
