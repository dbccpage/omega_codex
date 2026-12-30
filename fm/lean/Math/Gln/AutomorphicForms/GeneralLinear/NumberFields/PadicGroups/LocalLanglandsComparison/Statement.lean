import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Statement
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.Statement
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs

open NumberField

noncomputable section
namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open LocalLanglandsTheory (Qb GQ SU2)
open WeilDeligneTheory (Pt Par)
open GeneralLinearForms.Local (CompletionLanglandsSubgroup PlaceOf)
open GeneralLinearForms.LocalBijection (Irr Map IsCorrespondence)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

def FiniteCompatibility (D : LocalLanglandsTheory.Datum) : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (A : AutomorphicTensorProduct.Isob k) (n : ℕ) (ρ : D.Z → LocalLanglandsTheory.Mat n), Copy.IsParameterAlmostEverywhere A D ρ →
  Copy.TemperedFin A ∧ ∀ p x c, ∀ σ ∈ WeilDeligneTheory.WW k (D.prime p x), (ρ (D.loc p x σ c)).trace = Copy.trF A (D.prime p x) σ c
structure Given : Prop where
  transfers : AdelicTransferComparison.Transfers
  recs : AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec'
  compatibility : ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → FiniteCompatibility D
  down : RamanujanSelberg.Down
  hkL : RamanujanSelberg.HkL
  satU : RamanujanSelberg.SatakeLocalComponentProperties
  locD : RamanujanSelberg.LinkedFormLocalComparison

variable (x : Pt) {p : Nat.Primes} (i : Qb →+* PadicAlgCl p)
def character (φ : Par x) (σ : GQ) (c : SU2) : ℂ := (φ.map fun a => a.1.1.1 σ * WeilDeligneTheory.nrm x.k x.P a.2 σ * (TotallyRealAndCMFunctoriality.symPowerMatrix a.1.2 c.val).trace).sum
def Induces : Prop := ∀ a : 𝓞 Qb, a ∈ x.P ↔ ‖i a‖ < 1
abbrev emb : x.k →+* PadicAlgCl p := i.comp (algebraMap x.k Qb)
def Over (w : QuaternionForms.WeilGroup p) (σ : GQ) : Prop := ∀ a, i (σ a) = w • i a
variable {x} in
def underlyingRep {n : ℕ} (π : Irr x.v n) : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v) := ⟨π.V, π.ρ⟩
variable {x} in
def DualOf (θ : CompletionLanglandsSubgroup (emb x i) → ℂ) (φ : Par x) : Prop := ∀ g σ, Over i g.1.1 σ → θ g⁻¹ = character x φ σ (GaussianFoundations.Lie.S3.equivSU2 g.1.2)

structure TiedAlong : Prop where
  place : PlaceOf (emb x i) x.v
  weil : (∀ w : Weil (emb x i), ∃! σ : x.W, Over i w σ) ∧ ∀ σ : x.W, ∃! w : Weil (emb x i), Over i w σ
  ex : ∃ a, ∃ (ε : Constants) (par : Map x.v (emb x i)), IsArtinMap (emb x i) x.v a ∧ IsDeligneLanglands ε ∧ IsCorrespondence a ε par
  artin a : IsArtinMap (emb x i) x.v a → ∀ (w : Weil (emb x i)) (σ : x.W), Over i w σ → WeilDeligneTheory.weilReciprocityMap x σ = (a w)⁻¹
  dual a (ε : Constants) (par : Map x.v (emb x i)) : IsArtinMap (emb x i) x.v a → IsDeligneLanglands ε → IsCorrespondence a ε par →
    ∀ n (π : Irr x.v n) φ, DualOf i (par π) φ ↔ φ = AutomorphicRepresentationsGL.rec' x (Fin n) (underlyingRep π)

def Result : Prop := ∀ x : Pt, (∀ n > 0, ∀ ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v), ρ.Good ↔ ∃ π : Irr x.v n, underlyingRep π = ρ) ∧
  (∃ (p : Nat.Primes) (i : Qb →+* PadicAlgCl p), Induces x i) ∧ ∀ (p : Nat.Primes) (i : Qb →+* PadicAlgCl p), Induces x i → TiedAlong x i

end GeneralLinearForms.LocalLanglandsComparisonSteps
