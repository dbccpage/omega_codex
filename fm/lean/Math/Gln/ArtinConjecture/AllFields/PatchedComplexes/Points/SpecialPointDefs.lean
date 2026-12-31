import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

variable (Pa Th) in
structure IsReal : Prop where
  imports : Pa.Imports
  gives : Pa.toEnds.Gives Th
  partI : Th.ComplexesTheorems
  partII : Th.BaseChangeTheorems

def sat {R : Type} [CommRing R] (I 𝔟 : Ideal R) : Ideal R := ⨆ m : ℕ, I.colon (𝔟 ^ m : Ideal R)

open Classical in
variable (S O) in
def bdryAll (N : ℕ) : Ideal (S.𝔸 O N) := ∏ I : S.Fam N with S.IsFamily I, S.famIdeal O I

variable (σ) in
abbrev specialPointMeasure : Iwasawa σ.B S.LevelClassGroup := σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))

variable (Pa σ 𝔤 c) in
structure At where
  y : (ℕ → S.𝔸 O (n + 2)) →+* σ.B
  z : List (S.LevelClassGroup → S.𝔸 O (j + 1))
  R : Type
  [ring : CommRing R]
  [cnl : IsCNL R]
  [complete : PComplete p R]
  [closed : IsAlgClosed (ResidueField R)]
  f : σ.B →+* R
  base_eq : base y = σ.δ
  ultra : IsUltra σ.δ.centre y
  word : Pa.IsSeedWord (.id _) (σ.δ.pull (head S (j + 1) _)).centre z
  sec : ∀ g, S.art (c g) = g
  through : Through c z
  stalk : IsStalk p f (residue R)
  centre : (maximalIdeal R).comap f = 𝔤.comap σ.π
  good : ∀ e, Pa.IsGoodPt z e (.id _) (f.comp y)
attribute [instance] At.ring At.cnl At.complete At.closed

namespace At
variable (a : At Pa σ 𝔤 c)

abbrev pt : (ℕ → S.𝔸 O (n + 2)) →+* a.R := a.f.comp a.y
def T (e : ℕ → Bool) (i : ℕ) : Ideal a.R := Pa.movedModuleIdeal a.z e (head S i (n + 2)) a.pt
def T₀ (e : ℕ → Bool) (i : ℕ) : Ideal a.R := a.T e i ⊔ (tors O _).map (σ.δ.map a.f)
def bdry (i : ℕ) : Ideal a.R := (bdryAll S O i).map ((σ.δ.map a.f).pull (head S i _))
def X (i : ℕ) : Ideal a.R := sat (a.T₀ (fun _ => true) i) (a.bdry i)
def 𝔧 : Ideal a.R := (eisFrom S _ O (j + 1)).map (σ.δ.map a.f)

def IsNextZetaMeasure (e : ℕ → Bool) (i : Fin (n + 1)) (ν : Iwasawa a.R S.LevelClassGroup) : Prop :=
  ∃ μ, Associated μ (((σ.δ.map a.f).pull (S.glob i.castSucc / S.glob i.succ)).zp.taylor S.zeta) ∧ ∀ f, S.IsFn f →
    S.int ν f - S.int μ f ∈ a.T e (i + 1) ⊔ (eisFrom S (i + 1) O (j + 1)).map ((σ.δ.map a.f).pull (head S (i + 1) _))

structure Smooth (s : σ.Seed) : Prop where
  regular : ∀ i, j.1 + 1 ≤ i → i ≤ n + 2 → IsRegularLocalRing (a.R ⧸ a.X i) ∧ (p : a.R) ∉ a.X i
  off : ∀ i ≥ j, ¬ (S.GlobalCharacterIdeal O i.succ).map (σ.δ.map a.f) ≤ a.X (i + 2)
  later : ∀ i > j, ∃ ν, a.IsNextZetaMeasure (fun _ => true) i ν ∧ a.X (i + 2) ⊔ (S.GlobalCharacterIdeal O i.succ).map (σ.δ.map a.f) =
    a.X (i + 1) ⊔ (S.GlobalCharacterIdeal O i.succ).map (σ.δ.map a.f) ⊔ Ideal.span {S.int ν 1, S.int ν F.dε}
  eis : a.X (n + 2) ⊔ a.𝔧 = (s.𝔢.comap σ.π).map a.f
  eis_regular : IsRegularLocalRing (a.R ⧸ a.X (n + 2) ⊔ a.𝔧)

def Continues (s : σ.Seed) (x : s.X) (r : a.R) : Prop :=
  ∀ m : ℕ, ∃ d ∉ 𝔤.comap σ.π, ∃ b, s.φ d * x - s.φ b ∈ s.𝔪 ^ m ∧ a.f d * r - a.f b ∈ a.X (n + 2) ⊔ a.𝔧 ^ m

end At
end ArtinAllFields.CyclicPatchedModules
