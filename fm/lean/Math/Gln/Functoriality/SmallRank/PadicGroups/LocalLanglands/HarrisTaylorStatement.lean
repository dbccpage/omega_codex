import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.LocalLanglands
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open AdelicSymplecticBasics (Pl Fv)
open SymmetricPowerDeduction.Loc WeilDeligneTheory
section defs
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def LF (ρ : Rp (GLv (Fin n) v)) (ρ' : Rp (GLv (Fin m) v)) (ψ : AddChar (Fv K v) Circle) (P : Polynomial ℂ) : Prop :=
  (m < n ∧ GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, Ψ = PsiJ ψ 0 W W'} P) ∨
  (n < m ∧ GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ' ψ, ∃ W' ∈ Wh ρ ψ⁻¹, Ψ = PsiJ ψ 0 W W'} P) ∨
  ∃ h : m = n, GeneratesLFactorIdeal v {Ψ | ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh (h ▸ ρ' : Rp (GLv (Fin n) v)) ψ⁻¹, ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v,
    Ψ = PsiE W W' Φ} P
def evq (v : Pl K) (P : Polynomial ℂ) (s : ℂ) : ℂ := P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))
def reindexToFin (ρ : Rp (GLv ι v)) : Rp (GLv (Fin (Fintype.card ι)) v) := reidx (Fintype.equivFin ι).symm ρ
def parabolicProduct (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) : Rp (GLv (Fin n) v) :=
  AutomorphicComparison.invariantSubrepresentation (ParabolicInducedSpace β π 0) (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0)
def SC (σ : Rp (GLv (Fin n) v)) : Prop := 0 < n ∧ σ.Good ∧ SCusp σ
def IsSeg (σ : Rp (GLv (Fin m) v)) (k : ℕ) (Δ : Rp (GLv (Fin n) v)) : Prop := SC σ ∧ Δ.Good ∧
  ∃ (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)), β.r = k + 1 ∧ (∀ i, ∃ e, π i = reidx e σ) ∧
    Quo (ParabolicInducedSpace β π fun i => -rhoB β.r i) Δ
def HasCentralExponent₄ (ρ : Rp (GLv (Fin n) v)) (t : ℝ) : Prop :=
  ∀ ω, IsLocalCentralCharacter ρ ω → ∀ z, ‖(ω z : ℂ)‖ = ‖(z : Fv K v)‖ ^ (n * t)
def AreSegments (β : SymplecticTransfer.Blocks n) (Δ : ∀ i, Rp (GLv (β.B i) v)) : Prop :=
  ∀ i, ∃ (m : ℕ) (σ : Rp (GLv (Fin m) v)) (k : ℕ), IsSeg σ k (reindexToFin (Δ i))
def IsLanglandsType (β : SymplecticTransfer.Blocks n) (Δ : ∀ i, Rp (GLv (β.B i) v)) : Prop := ∃ t : Fin β.r → ℝ, Antitone t ∧
  ∀ i, ∃ (m : ℕ) (σ : Rp (GLv (Fin m) v)) (k : ℕ), IsSeg σ k (reindexToFin (Δ i)) ∧ HasCentralExponent₄ σ (t i)
def WhF (ρ : Rp (GLv (Fin n) v)) (ψ : AddChar (Fv K v) Circle) (Λ : ρ.Y →ₗ[ℂ] ℂ) : Prop :=
  ∀ u, SymplecticTransfer.UniT u → ∀ y, Λ (ρ.π u y) = (ψ (SymplecticTransfer.supA u.val) : ℂ) * Λ y
def GamMul {I : Type} [Fintype I] (v : Pl K) (P Pd : Polynomial ℂ) (ε : ℂ → ℂ) (Q Qd : I → Polynomial ℂ)
    (η : I → ℂ → ℂ) : Prop := ∀ s, ε s * evq v P s * ∏ i, evq v (Qd i) (1 - s) =
      (∏ i, η i s * evq v (Q i) s) * evq v Pd (1 - s)
end defs
structure IsRec' (x : Pt) (r : RecFun x) : Prop where
  iso : ∀ ι [Fintype ι] [DecidableEq ι] ι' [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) ρ ρ',
    Rp.Good ρ → IsIsomorphicRep (reidx e ρ) ρ' → r ι ρ = r ι' ρ'
  inj : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → r ι ρ = r ι ρ' → IsIsomorphicRep ρ ρ'
  dim : ∀ ι [Fintype ι] [DecidableEq ι] ρ, Rp.Good ρ → parameterDim (r ι ρ) = Fintype.card ι
  surj : ∀ ι [Fintype ι] [DecidableEq ι] (φ : Par x), parameterDim φ = Fintype.card ι →
    ∃ ρ, Rp.Good ρ ∧ r ι ρ = φ
  gl1 : ∀ χ : x.Kˣ →* ℂˣ, Continuous χ →
    r (Fin 1) (twC (triv _) (χ.comp GeneralLinearGroup.det)) = parameterOfQuasicharacter x χ
  pairL : ∀ (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ P, SC ρ → SC ρ' →
    GoodPsi x ψ → LF ρ ρ' ψ P → ∀ s, evq x.v P s = ParameterLFactorInv (tenP (r _ ρ) (r _ ρ')) s
  pairE : ∀ (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ P Pd ε, SC ρ → SC ρ' →
    GoodPsi x ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ∀ s, ε s = epsPsi x ψ (tenP (r _ ρ) (r _ ρ')) s
  tw : ∀ ι [Fintype ι] [DecidableEq ι] ρ (χ : x.Kˣ →* ℂˣ), Rp.Good ρ → Continuous χ →
    r ι (twC ρ (χ.comp GeneralLinearGroup.det)) = tenP (r ι ρ) (parameterOfQuasicharacter x χ)
  cc : ∀ ι [Fintype ι] [DecidableEq ι] ρ ω (n : ℕ) (σ : x.W →* Mat n ℂ), Rp.Good ρ → IsLocalCentralCharacter ρ ω →
    Smooth σ → ch σ = chP x (r ι ρ) → ∀ w, (σ w).det = ω (weilReciprocityMap x w)
  dual : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → IsDual ρ ρ' →
    r ι ρ' = dualP (r ι ρ)
  sc : ∀ ι [Fintype ι] [DecidableEq ι] [LinearOrder ι] ρ, Nonempty ι → Rp.Good ρ →
    (SCusp ρ ↔ ∃ a t, r ι ρ = {((a, 0), t)})
  seg : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) a (t : ℝ) ρ, 0 < n →
    (∀ i, (π i).Good ∧ r _ (π i) = {((a, 0), t)}) → Rp.Good ρ →
    Quo (ParabolicInducedSpace β π fun i => -rhoB β.r i) ρ → r _ ρ = {((a, β.r - 1), t)}
  lang : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (a : Fin β.r → IrrF x × ℝ) ρ,
    (∀ i, (π i).Good ∧ r _ (π i) = {a i}) → (∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j)) →
    Rp.Good ρ → Quo (ParabolicInducedSpace β π 0) ρ → r _ ρ = ∑ i, {a i}
def LocalLanglandsExistsPerField : Prop := ∀ x : Pt, ∃ r, IsRec' x r
def HenniartLocalConverseTheorem : Prop := ∀ (x : Pt) (n : ℕ) (π π' : Rp (GLv (Fin n) x.v)) ψ, 2 ≤ n → SC π → SC π' → GoodPsi x ψ →
  (∀ (r : ℕ) (τ : Rp (GLv (Fin r) x.v)), r < n → SC τ → ∀ P Pd ε P' Pd' ε', HasPairLAndEpsilonFactors π τ ψ P Pd ε →
    HasPairLAndEpsilonFactors π' τ ψ P' Pd' ε' → ε = ε') → IsIsomorphicRep π π'
def RankinSelbergEpsilonMonomial : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ P Pd ε,
  0 < n → 0 < m → ρ.Good → ρ'.Good → GoodPsi x ψ → Generic ρ ψ → Generic ρ' ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε →
  ∃ (c : ℂ) (f : ℤ), ∀ s, ε s = c * (SymplecticTransfer.qv x.v : ℂ) ^ (-(f * s))
def RankinSelbergGammaMultiplicative : Prop := ∀ (x : Pt) (n m : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v))
  (ρ : Rp (GLv (Fin m) x.v)) ψ P Pd ε Q Qd η, 0 < n → 0 < m → GoodPsi x ψ →
  (∀ i, (π i).Good ∧ Generic (reindexToFin (π i)) ψ) → ρ.Good → Generic ρ ψ →
  (HasPairLAndEpsilonFactors (parabolicProduct β π) ρ ψ P Pd ε → (∀ i, HasPairLAndEpsilonFactors (reindexToFin (π i)) ρ ψ (Q i) (Qd i) (η i)) → GamMul x.v P Pd ε Q Qd η) ∧
  (HasPairLAndEpsilonFactors ρ (parabolicProduct β π) ψ P Pd ε → (∀ i, HasPairLAndEpsilonFactors ρ (reindexToFin (π i)) ψ (Q i) (Qd i) (η i)) → GamMul x.v P Pd ε Q Qd η)
def RankinSelbergLFactorOfSegments : Prop := ∀ (x : Pt) (n n' m m' : ℕ) (σ : Rp (GLv (Fin m) x.v)) (σ' : Rp (GLv (Fin m') x.v)) k k'
  (Δ : Rp (GLv (Fin n) x.v)) (Δ' : Rp (GLv (Fin n') x.v)) ψ P Q, GoodPsi x ψ → IsSeg σ k Δ → IsSeg σ' k' Δ' →
  HasCentralExponent₄ σ 0 → HasCentralExponent₄ σ' 0 → LF Δ Δ' ψ P → LF σ σ' ψ Q →
  ∀ s, evq x.v P s = ∏ i ∈ Finset.range (min k k' + 1), evq x.v Q (s + ((k + k' : ℂ) / 2 - i))
def RankinSelbergLFactorOfInduced : Prop := ∀ (x : Pt) (n n' : ℕ) (β : SymplecticTransfer.Blocks n) (β' : SymplecticTransfer.Blocks n') (Δ : ∀ i, Rp (GLv (β.B i) x.v))
  (Δ' : ∀ i, Rp (GLv (β'.B i) x.v)) ψ P (Q : Fin β.r → Fin β'.r → Polynomial ℂ), 0 < n → 0 < n' →
  GoodPsi x ψ → IsLanglandsType β Δ → IsLanglandsType β' Δ' → LF (parabolicProduct β Δ) (parabolicProduct β' Δ') ψ P →
  (∀ i j, LF (reindexToFin (Δ i)) (reindexToFin (Δ' j)) ψ (Q i j)) → P = ∏ i, ∏ j, Q i j
def SegmentProductWhittakerType : Prop := ∀ (x : Pt) (n : ℕ) (β : SymplecticTransfer.Blocks n) (Δ : ∀ i, Rp (GLv (β.B i) x.v)) ψ, GoodPsi x ψ →
  AreSegments β Δ → ∃ Λ ≠ 0, WhF (parabolicProduct β Δ) ψ Λ ∧ ∀ Λ', WhF (parabolicProduct β Δ) ψ Λ' → ∃ c : ℂ, Λ' = c • Λ
end AutomorphicRepresentationsGL
