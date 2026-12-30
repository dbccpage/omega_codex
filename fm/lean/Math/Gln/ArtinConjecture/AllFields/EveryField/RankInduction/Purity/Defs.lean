import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.LetterModulesDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {D : Setting p} {n : ℕ}

structure LevelAlphabet (𝔱 : ComplexChoices W D) (S : D.K.Lev) where
  L : Type
  op : ∀ n, L → (𝔱.fr n S).Ops 𝔱.𝔫
  letter : ∀ n l, (𝔱.fr n S).IsLetter (op n l)

abbrev HIx (S : D.K.Lev) : Type := {v : TamePrime D.K // v.1 ∉ S.primes} × ℕ

def GeometricPointModule.full {L : Type} (M : GeometricPointModule (𝕋 (OO W) D.K n) L) (S : D.K.Lev) : L ⊕ HIx S → Module.End M.k M.V :=
  Sum.elim M.ρ fun a => M.g ((uT _ _ n).rev a.1.1 a.2) • 1

def tower (𝔱 : ComplexChoices W D) (o : Bool) (n b : ℕ) (S : D.K.Lev) : (𝔱.fr n S).Tower 𝔱.𝔫 := bif o then (𝔱.fr n S).ord 𝔱.𝔫 else 𝔱.comp n b S

namespace LevelAlphabet
variable {𝔱 : ComplexChoices W D} {S : D.K.Lev} (𝔞 : LevelAlphabet 𝔱 S)

abbrev set (n : ℕ) : Set ((𝔱.fr n S).Ops 𝔱.𝔫) := Set.range (𝔞.op n)
def ops (n : ℕ) : 𝔞.L ⊕ HIx S → (𝔱.fr n S).Ops 𝔱.𝔫 := Sum.elim (𝔞.op n) fun a => 𝔱.𝔫.hecke _ S _ a.1.1.1 a.2

def HasKatz {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] (𝒪 : OrdTh D.E W₀) (T : D.K.Lev) : Prop :=
  ∀ (U : OpenSubgroup T.LevelClassGroup) (g : T.LevelClassGroup), ∃ l, ∀ n, ∃ la, 𝔱.𝔫.Approx (Sh.lim (𝔱.fr n S).Λ) (fun h : T.LevelClassGroup => if h / g ∈ U then 1 else 0) la ∧
    ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃, 𝔞.op n l i = 𝔱.𝔫.katz (n + 1) S (𝔱.𝔫.kr 𝒪) T la i

structure Occurs (o : Bool) (b : ℕ) (M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L) : Prop where
  simple : M.Simple
  ker : fixed (OO W) n b S ≤ RingHom.ker M.g
  sub : Sub ((𝔱.fr n S).cx (tower 𝔱 o n b S) M.g) (fun l => (𝔱.fr n S).op _ M.g (𝔞.ops n l)) (M.full S)

def Con (o : Bool) (b : ℕ) (P : Ideal (Pol (𝕋 (OO W) D.K n) 𝔞.L)) : Prop := ∃ M, 𝔞.Occurs o b M ∧ M.ker = P

variable (𝔶 : Ideal (𝒰 (OO W) D.K n))

def val (s : 𝒰 (OO W) D.K n →+* R) (l : 𝔞.L) : R :=
  Classical.epsilon fun x => ∃ a b, IsUnit (s b) ∧ (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) (𝔞.op n l) a b ∧ s b * x = s a

def P (𝔭 : Ideal (𝒰 (OO W) D.K n)) : Ideal (Pol (𝕋 (OO W) D.K n) 𝔞.L) := kerOf ((gen 𝔭).comp (data (OO W) D.K n).toRingHom) (𝔞.val 𝔶 (gen 𝔭))

def Bad (b : ℕ) (𝔭 : Ideal (𝒰 (OO W) D.K n)) : Prop := 𝔞.Con false b (𝔞.P 𝔶 𝔭)

def Alone (b : ℕ) (𝔭 : Ideal (𝒰 (OO W) D.K n)) : Prop := ∀ P, 𝔞.Con true b P → P ≤ 𝔞.P 𝔶 𝔭 → 𝔞.P 𝔶 (Cond.locus {} 𝔶 S) ≤ P

structure AtSeeds (b : ℕ) : Prop where
  alone : ∀ 𝔰 𝔭 P, Seed b 𝔶 S 𝔰 → Inner (Cond.locus {} 𝔶 S) 𝔭 𝔶 → 𝔞.Con true b P → P ≤ 𝔞.P 𝔶 𝔰 → centre P ≤ hecke 𝔭 → 𝔞.P 𝔶 (Cond.locus {} 𝔶 S) ≤ P
  pure : ∀ 𝔰 𝔭, Seed b 𝔶 S 𝔰 → Btw (Cond.all (OO W) n {} S) 𝔭 𝔰 → (p : 𝒰 (OO W) D.K n) ∉ 𝔭 → (∀ j, (uS _ _ n).t j ∉ 𝔭) →
    (𝔱.fr n S).OrdPure (𝔞.set n) (hecke (Cond.locus {} 𝔶 S)) (hecke 𝔭)

variable (C : Cut n) (d : 𝔞.L → 𝔞.L →₀ C.𝕋₃ (OO W) D.K)

def prodVal (𝔵 : Ideal (𝒰 (OO W) D.K n)) : 𝔞.L → FractionRing (𝒰 (OO W) D.K n ⧸ 𝔵) :=
  subst d ((gen 𝔵).comp (C.data₃ (OO W) D.K).toRingHom) (𝔞.val (summand 𝔶 C.c C.k) ((gen 𝔵).comp (C.constituentSubMap (OO W) D.K).toRingHom))

def Q (𝔵 : Ideal (𝒰 (OO W) D.K n)) : Ideal (Pol (𝕋 (OO W) D.K n) 𝔞.L) := kerOf ((gen 𝔵).comp (data (OO W) D.K n).toRingHom) (𝔞.prodVal 𝔶 C d 𝔵)

def OnEnd (o : Bool) (b : ℕ) (M : GeometricPointModule (𝕋 (OO W) D.K n) 𝔞.L) : Prop := ∃ (g : C.𝕋₃ (OO W) D.K →+* M.k) (ρ : _), g.comp (C.in₀ _ _).toRingHom = M.g ∧
  ends₃ (OO W) C S ≤ RingHom.ker g ∧ 𝔞.Occurs o b (M.on (g.comp (C.in₁ _ _).toRingHom) ρ) ∧ M.ρ = subst d g ρ

def BlockStep (o : Bool) (b : ℕ) : Prop := ∀ 𝔰 𝔵, Clear (C.c + b) 𝔶 S 𝔰 → Btw (sums (OO W) C (C.c + b) S) 𝔵 (sum C 𝔰) → Easy C S 𝔵 ∨ Simple C S 𝔵 →
  ∃ t, C.in₀ (OO W) D.K t ∈ ends₃ (OO W) C S ∧
    ∀ M, 𝔞.Occurs o (C.c + b) M → M.ker ≤ 𝔞.Q 𝔶 C d 𝔵 → Easy C S 𝔵 ∨ M.g t = 0 → 𝔞.OnEnd C d o b M

def Cancels (b : ℕ) : Prop := ∃ (c : 𝔞.L → ℕ) (d' : 𝔞.L → 𝔞.L →₀ C.𝕋₃ (OO W) D.K), ∀ o (M : GeometricPointModule (C.𝕋₃ (OO W) D.K) 𝔞.L), ends₃ (OO W) C S ≤ RingHom.ker M.g →
  𝔞.Occurs o b (M.on (M.g.comp (C.in₁ _ _).toRingHom) M.ρ) → ∀ l, subst d' M.g (subst d M.g M.ρ) l = p ^ c l • M.ρ l

structure IsStep (b : ℕ) : Prop where
  prod : ∀ x, Nice (Cond.locus { zero := {C.edge} } 𝔶 S) x 𝔶 → 𝔞.val 𝔶 (gen x) = 𝔞.prodVal 𝔶 C d x
  cancel : 𝔞.Cancels C d b
  ord : C.first → 𝔞.BlockStep 𝔶 C d true b
  comp : b + 2 * D.b ≤ C.k → 𝔞.BlockStep 𝔶 C d false b

end LevelAlphabet

structure Ready (𝔱 : ComplexChoices W D) (A : D.Cls) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (S : D.K.Lev) : Prop where
  base : IsBase A 𝔶
  level : D.IsLevel A.set S
  large : S.Large
  unob : IsUnobstructed₃ 𝔶 S
  line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke (Cond.locus {} 𝔶 S))
  unram : ∀ 𝔭, Inner (Cond.all (OO W) n {} S) 𝔭 𝔶 → ∀ d ∈ Tan (Ideal.Quotient.mkₐ (OO W) (hecke 𝔭)) (rels (OO W) D n S),
    (∀ c : TCo D.K n, (∀ v i, c = .a v i → v.1 ∈ S.primes) → d (Ser.X _ c) = 0) → d = 0

structure LevelAlphabet.Generic {𝔱 : ComplexChoices W D} {S : D.K.Lev} (𝔞 : LevelAlphabet 𝔱 S) (A : D.Cls) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (b : ℕ) : Prop extends Ready 𝔱 A 𝔶 S where
  fits : b + 2 * D.b ≤ n
  lineY : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke ((blk D b).locus 𝔶 S))
  pure : (𝔱.fr n S).OrdPure (𝔞.set n) (hecke (Cond.locus {} 𝔶 S)) (hecke ((blk D b).locus 𝔶 S))
  good : ¬ 𝔞.Bad 𝔶 b ((blk D b).locus 𝔶 S)

end ArtinAllFields.EF.RankInduction₂.Purity₃
