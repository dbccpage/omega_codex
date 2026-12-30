import Gln.ArtinConjecture.AllFields.EveryField.Compressions.SeparationDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Statement
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

variable (W A) in
structure Ctx where
  𝔱 : ComplexChoices W D
  Z : ∀ n S, Set ((𝔱.fr n S).Ops 𝔱.𝔫)
  B : Bases (OO W) A
  𝔜 : Chain (OO W) A
  V : ℕ → Ideal (𝔹 (OO W) D)

abbrev overK (𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)) := 𝔭.comap (toK (OO W) D Empty n)
def Near (𝔷 : Ideal (PlainUniversalRingEmpty (OO W) D n)) (Φ : ∀ E : LocalAtP.Scal (OO W), (PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] E.Λ) → Prop) : Prop :=
  ∃ f ∉ 𝔷, ∀ E z, IsLocalHom z → 𝔷 ≤ RingHom.ker z → z f ≠ 0 → Φ E z
def FrameFree (r : PlainUniversalRingEmpty (OO W) D n) : Prop := Pl.hom (OO W) { uP (OO W) D Empty n with c := fun _ _ => ⟨1, 0⟩, j := fun _ => ⟨1, 0⟩ } r = r

def Prim (k : Kind (OO W) D) (T : D.K.Lev) : Prop := Iwasawa.IsPrimitive (MC.Xi D.B k.t k.j (1 : MatRep D.K.G (Fin 1) (OO W)) T)

namespace Ctx
variable (X : Ctx W A) (S m n b)
abbrev Ops := (X.𝔱.fr n S).Ops X.𝔱.𝔫
abbrev polys := (X.𝔱.fr n S).polys (X.Z n S)
abbrev Poly := MonoidAlgebra (PlainUniversalRingEmpty (OO W) D n) (X.polys n S)
abbrev OperatorForm := X.Ops n S → PlainUniversalRingEmpty (OO W) D n
abbrev Y := (RankInduction₂.blk D b).locus (X.𝔜.pt 0 n) S
def PlainLocus := (X.Y n b S).comap (plainToLadder (OO W) D n)
def C := sat (onC X.V S m n b) (X.PlainLocus n b S)

structure Gen where
  R : Type
  [ring : CommRing R] [loc : IsLocalRing R]
  x : PlainUniversalRingEmpty (OO W) D n →+* R
  val : X.Ops n S → R
  pt : (maximalIdeal R).comap x = X.PlainLocus n b S
  ker : RingHom.ker x = X.C n b m S
  comp : IsComp X.𝔱 n b S (X.Z n S) (x.comp (plainDataHom (OO W) D n).toRingHom) val
attribute [instance] Gen.ring Gen.loc

def PureAt (𝔮 : Ideal (𝒰 (OO W) D.K n)) : Prop := ∀ m > 0, ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (g : 𝒰 (OO W) D.K n →+* R) (val : _),
  (maximalIdeal R).comap g = X.Y n b S ∧ RingHom.ker g = galois X.V (X.𝔜.pt 0 n) b S m ∧
    IsComp X.𝔱 n b S (X.Z n S) (g.comp (RankInduction₂.data (OO W) D.K n).toRingHom) val ∧
    ∀ T ∈ X.polys n S, ∃ a, ∃ u ∉ 𝔮, g u * val T = g a
def IsRegularParallelLift (𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)) : Prop := ∃ 𝔮, RankInduction₂.Nice (X.Y n b S) 𝔮 (X.𝔜.pt 0 n) ∧ LocalAtP.Lifts 𝔮 𝔭 ∧
  InCodimOne (X.Y n b S) 𝔮 (X.PureAt n b S) ∧ Rat.Apart X.𝔱 n b S (X.Z n S) (X.Y n b S) 𝔮

variable {X S m n b} in
def Gen.ev (γ : X.Gen n b m S) (F : X.Poly n S) : γ.R := F.coeff.sum fun T a => γ.x a * γ.val T.1
variable {S n} (𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)) (g : X.Poly n S)

def UnitAt : Prop := ∃ u ∉ overK 𝔭, ∃ v ∉ overK 𝔭, ∀ γ : X.Gen n b 1 S, γ.x u * γ.ev g - γ.x v ∈ maximalIdeal γ.R
structure IsThin : Prop where
  unit : X.UnitAt b 𝔭 g
  thin : ∀ (γ : X.Gen n b m S) (F F'), γ.ev (F * g * F') * γ.ev g = γ.ev (F * g) * γ.ev (g * F')
structure IsForm (a : X.OperatorForm n S) : Prop extends X.IsThin b m 𝔭 g where
  one : a 1 ∉ overK 𝔭
  eq : ∀ (γ : X.Gen n b m S) (T : X.polys n S), γ.x (a 1) * γ.ev (g * .single T 1 * g) = γ.x (a T.1) * γ.ev (g * g)
def FormAt (a : X.OperatorForm n S) : Prop := ∃ g, X.IsForm b m 𝔭 g a
def Free (a : X.OperatorForm n S) : Prop := ∃ g, X.IsForm b m (X.B.P 0 n b S) g a ∧ ∀ T, FrameFree (g.coeff T)

variable {E : LocalAtP.Scal (OO W)} {R : ArtinLocalAlgebra E.κ}
variable {X} in
def value (a : X.OperatorForm n S) (x : Tay E (PlainUniversalRingEmpty (OO W) D n) R) (T : X.Ops n S) : R := x.f (a T) * Ring.inverse (x.f (a 1))
def JetAt (z : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] E.Λ) (x : Tay E (PlainUniversalRingEmpty (OO W) D n) R) (S : D.K.Lev) : Prop :=
  x.pt = z.comp (toK _ D Empty n) ∧ onC X.V S m n b ≤ x.ker

def Swaps (a₁ a₂ : X.OperatorForm (n + n + 1) S) : Prop := Near (X.B.Z 0 n b S) fun E z => let P := uP (OO W) D Unit (n + n + 1)
  ∀ (R) (x : Tay E (PlainUniversalRing (OO W) D Unit (n + n + 1)) R), x.pt.comp ((P.toChain 0).hom _) = z.comp (toK _ D Empty _) → IsNilpotent (x.sol.l ()) →
    turnPairClosureIdeal X.V S m n b ≤ x.ker → ∀ T ∈ X.Z _ S, value a₂ (x.comp ((P.turn (P.l ())).hom _)) T = value a₁ (x.comp ((P.toChain 0).hom _)) T

def IsCompressionAtJet (f : X.Ops n S) (x : Tay E (PlainUniversalRingEmpty (OO W) D n) R) (val : X.Ops n S → R) : Prop :=
  IsComp X.𝔱 n 0 S (X.Z n S) (x.f.comp (plainDataHom (OO W) D n)).toRingHom val ∧ ∀ T ∈ X.polys n S, val (f * T) = val f * val T ∧ val (T * f) = val f * val T

structure Ok : Prop where
  under : X.B.Under X.𝔜
  segmentFamilies : LadderSegmentFamilies X.𝔜 (X.𝔱.families X.𝔜)
  loc : RankInduction₂.IsLocal X.V (genericBlockIdeal (OO W) D)
  into : ∀ {a n b}, IsSeg D a n b → ∀ᶠ S in high A, ∀ m, X.𝔱.families X.𝔜 a n b S m ≤ RankInduction₂.hecke (galois X.V (X.𝔜.pt a n) b S m)
  letter : ∀ n, ∀ᶠ S in high A, ∀ T ∈ X.Z n S, (X.𝔱.fr n S).IsLetter T
  line : ∀ a n b, ∀ᶠ S in high A, (X.𝔱.fr n S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke ((RankInduction₂.blk D b).locus (X.𝔜.pt a n) S))
  first : ∀ᶠ S in high A, ∃ 𝔮, RankInduction₂.Nice (X.Y _ 0 S) 𝔮 (X.𝔜.pt 0 _) ∧ LocalAtP.Lifts 𝔮 (X.B.P 0 (2 * D.b) 0 S) ∧
    (X.𝔱.fr _ S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke 𝔮) ∧ X.𝔱.NotBad _ 0 S (X.Z _ S) (X.𝔜.pt 0 _) 𝔮
  calm : ∀ {n b}, IsSeg D 0 n b → ∀ᶠ S in high A, X.IsRegularParallelLift n b S (X.B.P 0 n b S) ∧ ∀ b' ∈ [b, n + 1 + b], X.IsRegularParallelLift _ b' S (X.B.Z 0 n b S)
  exchange : ∀ {n b}, IsSeg D 0 n b → ∀ᶠ S in high A, X.𝔱.Exchange (X.Z _ S) (X.𝔜.pt 0 (n + n + 1)) b

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : MC.OperatorMeasure X.𝔱.𝔫) (k : Kind (OO W) D)
variable (n S) in
def letter (T : D.K.Lev) (c : OpenSubgroup T.LevelClassGroup × T.LevelClassGroup × ℤ) : X.Ops n S :=
  let c₀ : MC.ThetaCoefficientIndex D.K := ⟨T, c.1, c.2.1, 0⟩
  𝔷.seq _ fun m => { @Classical.epsilon (ℕ → MC.ThetaCoefficientIndex D.K) ⟨fun _ => c₀⟩ c₀.Terms m with k := c.2.2 }

section
variable {k} (τ : Line k S) (χ : τ.T.LevelClassGroup →* (OO W)ˣ) (a : X.OperatorForm n S) (x : Tay E (PlainUniversalRingEmpty (OO W) D n) R) (α : E.Λ)
def ratio := τ.ratio χ (value a x ∘ X.letter n S 𝔷 τ.T') (x.sol.dat.Q τ.q) α
def HasUnitDerivative : Prop := IsUnit (τ.der χ (value a x ∘ X.letter n S 𝔷 τ.T') (x.sol.dat.Q τ.q) α τ.lam)
end

def Bounded : Prop := ∀ {n b}, IsSeg D 0 n b → ∀ᶠ S in high A, ∀ T, (k.X ⊔ S).DeepLE T → Prim k T → (∀ c, X.letter n S 𝔷 T c ∈ X.Z n S) ∧
  ∀ m > 0, ∀ (a : X.OperatorForm n S) (B : Type) [CommRing B] [IsCNL B] (x : PlainUniversalRingEmpty (OO W) D n →+* B), X.FormAt b m (X.B.P 0 n b S) a → IsLocalHom x →
    X.C n b m S ≤ RingHom.ker x → ∃ θ : MC.𝔸 B T.LevelClassGroup, LocalAtP.meas θ = x ∘ a ∘ X.letter n S 𝔷 T

def Main : Prop := ∀ {n b}, IsSeg D 0 n b → ∀ᶠ S in high A, ∀ 𝔭 : Ideal _, 𝔭.IsPrime → X.B.P 0 n b S ≤ 𝔭 → 𝔭 ≤ X.B.pt 0 n →
  (uP (OO W) D Empty n).Avoids (OO W) 1 𝔭 → ∀ a : X.OperatorForm n S, X.FormAt b 1 𝔭 a → Near 𝔭 fun E z => ∀ (τ : Line k S) (χ α), Prim k τ.T' → Line.IsSmall χ → τ.Fits χ z α →
    ∀ x : Tay E _ E.pt, x.pt = z.comp (toK _ D Empty n) → X.HasUnitDerivative 𝔷 τ χ a x α ∧ X.ratio 𝔷 τ χ a x α = τ.Γ χ x.sol.mat α

def Face (b' : ℕ) (a : X.OperatorForm n S) (a' : X.OperatorForm (n + n + 1) S) : Prop := Near (X.B.Z 0 n b S) fun E z => ∀ (τ : Line k S) (χ α), Prim k τ.T' → Line.IsSmall χ → τ.Fits χ z α →
  LocalAtP.IsRoot τ.q ((z.comp (subSolutionHom _ D _ 0 n)).comp (plainDataHom _ D n)) α → ∀ (R) (x : Tay E _ R), X.JetAt b' m z x S → x.sol.t ⟨n, by omega⟩ = 0 → X.HasUnitDerivative 𝔷 τ χ a' x α →
    ∀ y, y = (if b' = b then x.comp (subSolutionHom _ D _ 0 n) else (x.comp (subSolutionHom _ D _ 0 n)).comp (noW _ D n)) → onC X.V S m n b ≤ y.ker →
    X.ratio 𝔷 τ χ a' x α = X.ratio 𝔷 τ χ a y α

def Faces : Prop := ∀ {n b}, IsSeg D 0 n b → ∀ m > 0, ∀ᶠ S in high A, ∀ a : X.OperatorForm n S, X.Free b m a →
  (∀ a', X.FormAt (n + 1 + b) m (X.B.Z 0 n b S) a' → X.Face b m 𝔷 k (n + 1 + b) a a') ∧
  ∃ F : X.Poly _ S, (∀ T, FrameFree (F.coeff T)) ∧ X.UnitAt b (X.B.Z 0 n b S) F ∧
    ∀ g a', X.IsForm b m (X.B.Z 0 n b S) (F * g * F) a' → X.Face b m 𝔷 k b a a'
end Ctx

end ArtinAllFields.EF.Rat
