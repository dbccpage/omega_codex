import Gln.ArtinConjecture.AllFields.Lifts.HeckeEigensystems.Defs
import Gln.ArtinConjecture.AllFields.Lifts.Patterns.LiftDefs
import Gln.ArtinConjecture.AllFields.Lifts.Sheets.Defs
noncomputable section
namespace ArtinAllFields.GaloisLifts.FlatEigensystems
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules
open WordAlgebraLifts (form mon chg)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S₁ S : F.Lev} {N n : ℕ} {O Γ B R K : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [CommRing R] [Field K] {Pa : Patched E O} {o : Pt O Γ B}
open Gal
open LiftingRing (𝒴 pt)
variable {b : LiftingRing.Base F} {D : Type} [CommRing D] {m : ℕ}

variable (S₁ S b) in
structure Std : Prop where
  field : IsFixedField F.G
  f1 : F.F1
  polar : S.Polar
  polar₁ : S₁.Polar
  deep : S₁.IsDeep
  primes : S₁.primes = S.primes \ b.null
  lev : b.lev ≤ S
  ram : b.ram = b.null
  loose : b.loose = ∅
  fixed : ∀ v ∈ b.null, v.place.IsFixed
  hasDeep : ∃ w ∈ S₁, w.IsDeep F.G

variable (S₁) in
structure Fam [IsLocalRing D] (f : 𝒴 n b S →+* D) (x : Pt O (S.Tor (n + 1)) D) : Prop extends Std S₁ S b where
  big : ∀ v ∈ b.null, 2 * (n + 1) ^ 2 < LiftingRing.Δ v
  char : (p : D) = 0
  null : LiftingRing.IsNull S₁ ((residue D).comp f)
  unob : ∃ Γ S₀, LiftingRing.IsUnobstructed₄ Γ S₀ ((residue D).comp f)
  isOver : LiftSheets.IsOver f x
  flat : ∀ v ∈ b.null, ((pt f).x (tau v)).y = 1 ∧ (pt f).x (LiftingRing.sigma v) = 1

def loc (f : 𝒴 n b S →+* D) (x : Pt O (S.Tor (n + 1)) D) : LiftPatterns.Loc b.null n D :=
  ⟨(pt f).t, fun w => ((pt f).x (frob w.1)).y, fun w i => x.chr (S.emb i (S.loc w.1.place (frob w.1))), 0⟩

variable (S₁) in
structure IsFlat [IsLocalRing D] (δ : S.Tor (n + 1) →ₜ* Γ) (o : Pt O Γ B) (f : 𝒴 n b S →+* D) (ξ : B →+* D) (c : D →+* K) (𝔵 : Ideal B) : Prop where
  isLocal : IsLocalHom ξ
  fam : Fam S₁ f ((o.map ξ).pull δ)
  reg : ∃ π, ((loc f ((o.map ξ).pull δ)).map c).IsReg π (.last n)
  inner : LiftPatterns.Inner S₁ (pt (c.comp f))
  ker : RingHom.ker (c.comp ξ) = 𝔵

variable (S₁) in
def Ram (δ : S.Tor N →ₜ* Γ) (s : FreeMonoid (Letter S O Γ) → B) (𝔵 : Ideal B) : Prop :=
  ∃ (m : ℕ) (V : Slots S₁ m δ), ∀ w i, ∃ a : Letter S O Γ, a.1 = divBy O (V.χ w i) (fun g => (V.η w g).val) ∧ s (.of a) ∉ 𝔵

inductive IsBlock (f' : 𝒴 m b S →+* D) : ∀ {n}, (𝒴 n b S →+* D) → Prop
  | refl : IsBlock f' f'
  | step {n : ℕ} {f : 𝒴 (n + 1) b S →+* D} {g} : LiftingRing.IsTrunc f g → IsBlock f' g → IsBlock f' f

def Unip (f : 𝒴 n b S →+* D) : Prop := ∀ v ∈ b.null, IsNilpotent ((pt f).mat (tau v) - 1)

def tIdeal (f : 𝒴 n b S →+* D) (j : ℕ) : Ideal D := .span ((pt f).t '' {i | j ≤ i.1})

structure Padded {Λ : Type} [CommRing Λ] (st : 𝒴 n b S →+* Λ) (π : LiftPatterns.Pattern b.null n) (m : ℕ) (f : Λ →+* D) (ρ : D →+* R) (y : LiftPatterns.AmbientPatternRing n b.null Λ →+* R) : Prop where
  cnl : IsCNL D
  char : (p : R) = 0
  comm : y.comp MvPolynomial.C = ρ.comp f
  unip : Unip (f.comp st)
  prime : ∀ j ≥ m, (tIdeal (f.comp st) j).IsPrime ∧ ((tIdeal (f.comp st) j).map ρ).IsPrime
  generic : ∀ j : Fin (n + 1), m ≤ j.1 → ((tIdeal (f.comp st) j).map ρ).comap y = (LiftPatterns.base b (frob ·.1) (pt st)).zIdeal p π j false
  centre : ∀ a, ρ a ∉ (tIdeal (f.comp st) m).map ρ → IsUnit a
  surj : Function.Surjective ρ
  ff : FFinite p D

end ArtinAllFields.GaloisLifts.FlatEigensystems
