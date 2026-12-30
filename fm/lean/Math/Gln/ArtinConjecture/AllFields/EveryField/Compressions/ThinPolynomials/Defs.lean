import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FormDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.MatrixCoefficientDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {D : Setting p} {A : D.Cls}
  (X : Ctx W A) (n b m : ℕ) (S : D.K.Lev)

abbrev fam := X.𝔱.families X.𝔜 0 n b S m
abbrev HeckePolynomial₂ := MonoidAlgebra (𝕋 (OO W) D.K n) (X.polys n S)
def words : Subring (X.polys n S) := .closure {T | T.1 ∈ X.Z n S ∨ ∃ v k, T.1 = X.𝔱.𝔫.hecke _ S _ v k}

def IsPlainRibbon : Prop := IsRibbon (uP (OO W) D Empty n).w (X.C n b · S) (X.PlainLocus n b S) ∧ ∀ m, IsNoetherianRing (_ ⧸ onC X.V S m n b) ∧
  X.C n b m S = (galois X.V (X.𝔜.pt 0 n) b S m).comap (plainToLadder _ D n) ∧ (X.C n b m S).comap (plainDataHom _ D n) = X.𝔱.families X.𝔜 0 n b S m

structure IsHighLevel : Prop where
  fits : b + 2 * D.b ≤ n
  level : D.IsLevel A.set S
  unob : IsUnobstructed₃ (X.𝔜.pt 0 n) S
  loc : RankInduction₂.IsLocal X.V (genericBlockIdeal (OO W) D)
  letter : ∀ T ∈ X.Z n S, (X.𝔱.fr n S).IsLetter T
  line : (X.𝔱.fr n S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke (X.Y n b S))
  family : RankInduction₂.IsFamily (X.𝔱.families X.𝔜 0 n b S) (X.𝔜.pt 0 n) b S
  ribbonData : IsPlainRibbon X n b S
  pure : X.PureAt n b S (X.Y n b S)

variable {n}
structure Site (𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)) : Prop where
  prime : 𝔭.IsPrime
  ge : X.B.P 0 n b S ≤ 𝔭
  char : (p : PlainUniversalRingEmpty (OO W) D n) ∉ 𝔭
  reg : RegAt (X.PlainLocus n b S) (overK 𝔭)
  flat : FlatAt (uP (OO W) D Empty n).w (X.C n b · S) (overK 𝔭)
  cut : ∀ m, ∃ f ∉ overK 𝔭, ∀ r ∈ X.C n b m S, f * r ∈ onC X.V S m n b
  calm : X.IsRegularParallelLift n b S 𝔭
  pure : InCodimOne (X.PlainLocus n b S) (overK 𝔭) fun 𝔯 => ∃ 𝔮 : Ideal _, RankInduction₂.Nice (X.Y n b S) 𝔮 (X.𝔜.pt 0 n) ∧ 𝔮.comap (plainToLadder _ D n) = 𝔯 ∧ X.PureAt n b S 𝔮
  up : ∀ 𝔮, RankInduction₂.Nice (X.Y n b S) 𝔮 (X.𝔜.pt 0 n) → 𝔮.comap (plainToLadder _ D n) ≤ overK 𝔭 → FlatAt (uS (OO W) D.K n).w (galois X.V (X.𝔜.pt 0 n) b S) 𝔮

variable (𝔥 : Ideal (𝕋 (OO W) D.K n)) (y : 𝕋 (OO W) D.K n →+* R)
structure Reg : Prop where
  prime : 𝔥.IsPrime
  ge : RankInduction₂.hecke (X.Y n b S) ≤ 𝔥
  char : (p : 𝕋 (OO W) D.K n) ∉ 𝔥
  th : ∀ T ∈ X.polys n S, DefAt ((X.𝔱.fr n S).Th (RankInduction₂.hecke (X.Y n b S)) T) 𝔥

variable {S} (val : X.Ops n S → R)
def lin : MonoidAlgebra R (X.polys n S) →ₗ[R] R := ev fun T => val T.1
def IsTh : Prop := ∀ T ∈ X.polys n S, ∀ α β, (X.𝔱.fr n S).Th (RankInduction₂.hecke (X.Y n b S)) T α β → y β * val T = y α
structure Reads [IsLocalRing R] : Prop where
  reg : Reg X b S ((maximalIdeal R).comap y)
  on_ : ∃ e : _ →₀ R, (∀ T ∈ e.support, T ∈ X.polys n S) ∧ (X.𝔱.fr n S).CutsOutRankOneEigenmodule (X.𝔱.crit n b S) y e val
  theta : IsTh X b ((residue R).comp y) (residue R ∘ val)
variable (S) in
def Pure : Prop := ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (y : 𝕋 (OO W) D.K n →+* R) (val : X.Ops n S → R),
  (maximalIdeal R).comap y = 𝔥 ∧ Reads X b y val

variable (g : HeckePolynomial₂ X n S)
def act : (X.𝔱.fr n S).cx (X.𝔱.crit n b S) y ⟶ (X.𝔱.fr n S).cx (X.𝔱.crit n b S) y := g.coeff.sum fun T a => y a • (X.𝔱.fr n S).op (X.𝔱.crit n b S) y T.1
def CutsAt : Prop := ∀ (k : Type) [Field k] (y : 𝕋 (OO W) D.K n →+* k), RingHom.ker y = 𝔥 →
  ArtinAllFields.OperatorCalculus.RankAt (.id k) (act X b y g) (Sh.top (n + 1) X.𝔱.𝔫.K) 1 ∧ ∀ i : ℤ, Sh.top (n + 1) X.𝔱.𝔫.K < i → ArtinAllFields.OperatorCalculus.RankAt (.id k) (act X b y g) i 0
def IsHeckeThetaUnit : Prop := ∃ u ∉ 𝔥, ∃ v ∉ 𝔥, RankInduction₂.gen (RankInduction₂.hecke (X.Y n b S)) u *
  lin X ((X.𝔱.fr n S).theta (RankInduction₂.hecke (X.Y n b S))) (mp (RankInduction₂.gen (RankInduction₂.hecke (X.Y n b S))) g) = RankInduction₂.gen (RankInduction₂.hecke (X.Y n b S)) v
structure IsHeckeThin : Prop where
  unit : IsHeckeThetaUnit X b 𝔥 g
  slim : ∀ γ : X.Gen n b m S, IsRankOneElement (lin X γ.val) (mp (γ.x.comp (plainDataHom (OO W) D n).toRingHom) g)

structure Simple (𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)) (f : X.polys n S) : Prop where
  plain : ∃ Q : Polynomial (PlainUniversalRingEmpty (OO W) D n), X.IsThin b m 𝔭 (Polynomial.aeval (MonoidAlgebra.single f 1 : X.Poly n S) Q)
  hecke : ∀ 𝔯 : Ideal (PlainUniversalRingEmpty (OO W) D n), 𝔯.IsPrime → X.PlainLocus n b S ≤ 𝔯 → 𝔯 ≤ overK 𝔭 → RegAt (RankInduction₂.hecke (X.Y n b S)) (𝔯.comap (plainDataHom (OO W) D n)) →
    ∃ Q : Polynomial (𝕋 (OO W) D.K n), IsHeckeThin X b m (𝔯.comap (plainDataHom (OO W) D n)) (Polynomial.aeval (MonoidAlgebra.single f 1 : HeckePolynomial₂ X n S) Q)

end ArtinAllFields.EF.Rat.ThinPolynomials
