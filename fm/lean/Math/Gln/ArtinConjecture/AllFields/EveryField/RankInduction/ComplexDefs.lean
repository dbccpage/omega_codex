import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂
open CategoryTheory IsLocalRing Gal
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {n : ℕ}

structure Vec (Y : ArtinAllFields.OperatorCalculus.Cx R) (j : ℤ) where
  v : Y.X j
  ℓ : Y.X j →ₗ[R] R
  cyc : (Y.d j (j + 1)).hom v = 0
  cocyc : ℓ ∘ₗ (Y.d (j - 1) j).hom = 0
  one : ℓ v = 1
def Vec.val {Y : ArtinAllFields.OperatorCalculus.Cx R} {j} (c : Vec Y j) (f : Y ⟶ Y) : R := c.ℓ ((f.f j).hom c.v)
structure Vec.IsProj {Y : ArtinAllFields.OperatorCalculus.Cx R} {j} (c : Vec Y j) (e : Y ⟶ Y) : Prop where
  above : ∀ i > j, ArtinAllFields.OperatorCalculus.RankAt (.id R) e i 0
  eq : ∃ a b, e.f j = ModuleCat.ofHom (c.ℓ.smulRight c.v) + a ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ b

def Dat.rev (P : Dat F n R) (v : TamePrime F) (i : ℕ) : R := (((P.Q v).comp (.X - 1)).reflect (n + 1)).coeff i

variable (W n) in
structure Frame (S : F.Lev) where
  r : ℕ
  y : Sh.Datum (n + 1) (MvPowerSeries (Fin r) W) S
  small : y.Small
  tors : ∀ i a, IsOfFinOrder a → y.δ i a = 1
  ι : OO (MvPowerSeries (Fin r) W) →+* 𝕋 (OO W) F n
  scalar : ∀ c : StageIndex₂ → W, ι (ultraLimitHom _ (MvPowerSeries.C ∘ c)) = algebraMap _ _ (ultraLimitHom W c)
  var : Fin r → TCo F n
  ι_X : ∀ k, ι (ultraLimitHom _ fun _ => .X k) = Ser.X _ (var k)
  mem : ∀ k v i, var k = .a v i → v.1 ∈ S.primes
  inj : (rel₀ (OO W) n S).comap ι = ⊥
  w : Fin r
  var_w : var w = .par .w
  δ : ∀ (v : WildPrime F) (g : Dec v.1) i, ι (ultraLimitHom _ fun _ => (y.δ i (S.loc v.1.place g.1)).1) - (uT (OO W) F n).δ v g i ∈ rel₀ (OO W) n S
  η : ∀ (v : Sh.Tame S) i, ι (ultraLimitHom _ fun _ => y.η v i) = (uT (OO W) F n).η ⟨v.1.1, v.2⟩ i
  s : ∀ (v : Sh.Tame S) i, ι (ultraLimitHom _ fun _ => y.s v i) = (-1) ^ (i.1 + 1) * (uT (OO W) F n).rev ⟨v.1.1, v.2⟩ (i + 1)

namespace Frame
section
variable {S : F.Lev} (𝔣 : Frame W n S) (𝔫 : Sh.Num F)
abbrev Λ : Type := MvPowerSeries (Fin 𝔣.r) W
abbrev Ops := 𝔫.Ops (n + 1) S (Sh.TruncatedStageRing 𝔣.Λ)
abbrev Tower := Sh.Tower (n + 1) 𝔫.K (Sh.TruncatedStageRing 𝔣.Λ)
def x : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ) →+* 𝕋 (OO W) F n := 𝔣.ι.comp (Sh.lim _)
def ord [Algebra ℤ_[p] W] : 𝔣.Tower 𝔫 := 𝔫.ordWild 𝔣.y.st

variable {𝔫} (τ : 𝔣.Tower 𝔫) (g : 𝕋 (OO W) F n →+* R)
def cx : ArtinAllFields.OperatorCalculus.Cx R := (𝔫.cx S (g.comp 𝔣.x) ⊥).obj ((𝔫.sharp 𝔣.y.st).obj τ)
def op (T : 𝔣.Ops 𝔫) : 𝔣.cx τ g ⟶ 𝔣.cx τ g := (𝔫.op _ ⊥ T).app _
def act (e : 𝔣.Ops 𝔫 →₀ R) : 𝔣.cx τ g ⟶ 𝔣.cx τ g := Finsupp.linearCombination R (𝔣.op τ g) e

def Eigen (val : 𝔣.Ops 𝔫 → R) : Prop := ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ i T,
  val (T * 𝔫.hecke _ S _ v.1 i) = g ((uT _ F n).rev v i) * val T ∧ val (𝔫.hecke _ S _ v.1 i * T) = g ((uT _ F n).rev v i) * val T
def Has (val : 𝔣.Ops 𝔫 → R) : Prop := 𝔣.Eigen g val ∧ ∃ c : Vec (𝔣.cx τ g) (Sh.top (n + 1) 𝔫.K), ∀ T, c.val (𝔣.op τ g T) = val T
def CutsOutRankOneEigenmodule (e : 𝔣.Ops 𝔫 →₀ R) (val : 𝔣.Ops 𝔫 → R) : Prop :=
  𝔣.Eigen g val ∧ ∃ c : Vec (𝔣.cx τ g) (Sh.top (n + 1) 𝔫.K), c.IsProj (𝔣.act τ g e) ∧ ∀ T, c.val (𝔣.op τ g T) = val T
def Occurs (j : ℤ) : Prop := ∃ h : (𝔣.cx τ g).homology j, h ≠ 0 ∧ ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ i,
  (HomologicalComplex.homologyMap (𝔣.op τ g (𝔫.hecke _ S _ v.1 i)) j).hom h = g ((uT _ F n).rev v i) • h
end
end Frame

variable (W) in
structure ComplexChoices (D : Setting p) where
  𝔫 : Sh.Num D.K
  V : An.Block D 𝔫
  j : ∀ u, An.NormalClosureIntegers (V.𝒦 u) →+* W
  agree : ∀ u u' a a', a.1 = a'.1 → j u a = j u' a'
  fr : ∀ n (S : D.K.Lev), Frame W n S

namespace ComplexChoices
variable [Algebra ℤ_[p] W] {D : Setting p} (𝔱 : ComplexChoices W D) (n b : ℕ) (S : D.K.Lev)

def roots (i : StageIndex₂) : 𝔱.V.ι → Fin D.N → Sh.TruncatedStageRing (𝔱.fr n S).Λ i.1 := 𝔱.V.ordRoots 𝔱.V.𝒱 fun u k =>
  let v := (𝔱.V.idx u).1.1
  (((𝔱.fr n S).y.st.at_ i).δ (sh b k) (S.loc v.place (frob v)) ^ cond (𝔱.V.s u) (1 : ℤ) (-1))⁻¹ *
    Units.map (algebraMap ℤ_[p] _).toMonoidHom (D.K.ε (frob v) ^ D.h k)
def onBlock (π : Sh.Tower D.N 𝔱.𝔫.K (Sh.TruncatedStageRing (𝔱.fr n S).Λ)) : (𝔱.fr n S).Tower 𝔱.𝔫 :=
  if h : b + D.N ≤ n + 1 then (𝔱.𝔫.blkWild (𝔱.fr n S).y.st ⟨𝔱.V.set, fun _ => b, fun _ => h⟩).obj π else (𝔱.fr n S).ord _
def crit := 𝔱.onBlock n b S fun i => 𝔱.V.critTest (fun u => (algebraMap W _).comp (𝔱.j u))
  (algebraMap (𝔱.fr n S).Λ _ (.X (𝔱.fr n S).w)) 0 (𝔱.roots n b S i)
def comp := 𝔱.onBlock n b S fun i => CochainComplex.mappingCone
  (𝔱.V.toCrit 0 (fun u k => 𝔱.roots n b S i u (k - 1)) 𝔱.V.𝒱 𝔱.V.k fun u => (algebraMap W _).comp (𝔱.j u))

variable [IsScal p (OO W)]
structure IsPt [IsLocalRing R] (g : 𝕋 (OO W) D.K n →+* R) : Prop where
  art : IsArtinianRing R
  ker : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g
  has : ∃ val, (𝔱.fr n S).Has (𝔱.crit n b S) g val ∧ (𝔱.fr n S).Has ((𝔱.fr n S).ord _) ((residue R).comp g) (residue R ∘ val)

def family (J : Ideal (𝕋 (OO W) D.K n)) (m : ℕ) : Ideal (𝕋 (OO W) D.K n) :=
  ⨅ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (g : 𝕋 _ _ n →+* R) (_ : 𝔱.IsPt n b S g) (_ : IsNoetherianRing g.range)
    (_ : (maximalIdeal R).comap g = J) (_ : g (uT _ _ n).w ^ m = 0), RingHom.ker g

def families {A : D.Cls} (𝔜 : Chain (OO W) A) (a n b : ℕ) (S : D.K.Lev) := 𝔱.family n b S (hecke ((blk D b).locus (𝔜.pt a n) S))

end ComplexChoices
end ArtinAllFields.EF.RankInduction₂
