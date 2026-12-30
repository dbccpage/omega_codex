import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SystemDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Primitivity
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
open Fam
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Coef p} {ι : O.WW →+* C}

variable (V 𝔏 ι) in
structure Point extends Fields p C where
  K_eq : K = D.K
  Kω_eq : Kω = D.Kω
  S₀_eq : S₀ = D.pR
  admissible_K : Ok D.K.toSubgroup
  laws : V.Laws
  mu : ∃ ζ : O.WW, IsPrimitiveRoot ζ p
  ι_eq : ∀ (a : O.WW) (z : ℂ_[p]), a.1 = algebraMap _ _ z → ι a = algebraMap _ C z
  π : LimitField p → ℕ → Z.Form
  lim : ∀ {L : LimitField p}, Ok L.toSubgroup → IsLim D.B D.basic L (π L) D.pR O
  bc : ∀ {L N : LimitField p}, Ok L.toSubgroup → Ok N.toSubgroup → N ≤ L → ∀ᶠ m in NatHyperfilter, (π L m).IsBC (π N m)
  prim : Prim D V (lim admissible_K).forms
  wide : ∀ {L : LimitField p} {S}, Ok L.toSubgroup → IsLevel L.toSubgroup S → D.pR ⊆ S → Wide L.toSubgroup S → Multivectors.Wide D.B D.pR (1 : Ch L) S
  η : ∀ L : LimitField p, BlockCharacters D.basic.N D.B L C
  c : Cocycle D.basic.N D.B D.K C
  isBlk : ∀ {L : LimitField p}, Ok L.toSubgroup → c.IsBlk 1 (Multivectors.base D.basic 1 (η L))
  E : Space c
  mv : ∀ {L : LimitField p} [D.B.Over L.toSubgroup] (h : Ok L.toSubgroup) (b : Bool),
    Multivectors.Multivector C V 𝔏 (lim h).forms (Ch.res (br D b) (isBlk h).le) ι (η L)

variable {L : LimitField p} {S : Set (Place p)}

variable (D) in
structure IsTwistOnBranch (χ : 𝔾 p → Cˣ) (b : Bool) (χ₀ : Chars (Cl L.toSubgroup S) C) : Prop where
  branch : L ≤ D.Kω → b = false
  eq : ∀ g : L.toSubgroup, (χ g : C) = ((cond b (D.ω g) 1 : ℤˣ) : ℤ) * χ₀ (toCl _ S g)

namespace Point
variable (P : Point V 𝔏 ι)

theorem le (h : P.Ok L.toSubgroup) : L ≤ D.K := (P.isBlk h).le
theorem isOver (h : P.Ok L.toSubgroup) : D.B.Over L.toSubgroup := D.isOver ((P.le h).trans D.K_le_kF)

abbrev blk (h : P.Ok L.toSubgroup) (b : Bool) (χ₀ : Chars (Cl L.toSubgroup S) C) : BlockCharacters D.basic.N D.B L C :=
  Multivectors.blk (Multivectors.base D.basic (Ch.res (br D b) (P.le h)) (P.η L)) (Multivectors.localToClassGroup D.B L S) χ₀

open Classical in
def form (h : P.Ok L.toSubgroup) (b : Bool) (χ₀ : Chars (Cl L.toSubgroup S) C) (x : Row p D.basic.N → P.E.V) : C :=
  haveI := P.isOver h
  if ∀ v, Multivectors.Good (P.blk h b χ₀ v) then (P.mv h b).z S χ₀ _ (P.E.pos (P.blk h b χ₀) x) else 0

def z (M : Subgroup (𝔾 p)) (S : Set (Place p)) (χ : 𝔾 p → Cˣ) : (Row p D.basic.N → P.E.V) → C :=
  Classical.epsilon fun f => ∀ L : LimitField p, L.toSubgroup = M → ∀ h b (χ₀ : Chars (Cl L.toSubgroup S) C), IsTwistOnBranch D χ b χ₀ → f = P.form h b χ₀

def H (M : Subgroup (𝔾 p)) (w : Place p) : Polynomial O.WW :=
  Classical.epsilon fun Q => Q.coeff 0 = 1 ∧ ∀ L : LimitField p, L.toSubgroup = M → ∀ h : P.Ok L.toSubgroup, w ∉ D.pR → (P.lim h).forms.Euler 1 w Q

@[reducible] def pre : PreSys p C where
  toFields := P.toFields
  B := P.E.blocks
  place := Site.v
  place_mem := Site.mem
  place_smul _ _ := rfl
  smul_eq _ _ := ⟨congrArg Site.v, fun h => Site.ext h rfl⟩
  z := P.z
  H L w := (P.H L w).map ι

end Point
end ArtinSoluble.L.Purity₂.Mod
