import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishingDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} (Th : Theory E O) {𝔰 : Ideal (S.𝔸 O (n + 1))}

def Reduces (θ : S.BoundedMeasures 𝔰) : Prop :=
  ∀ T (h : S.DeepLE T), ∃ c : (Iwasawa O (S.Tor (n + 1) × T.LevelClassGroup))ˣ, ∀ {R : Type} [CommRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R),
    S.Over 𝔰 y.fst → θ.val T y - y c * ∏ i, (y.pull (mulTw h.le i)).zp T.zeta ∈ (S.eis O _).map y.fst

variable {Th} in
theorem _root_.ArtinAllFields.Theory.IsKatz.reduces {θ : S.BoundedMeasures 𝔰} (h : Th.IsKatz θ) : Reduces θ := fun T hT =>
  (h.reduce T hT).imp fun _ H _ _ y hy => Ideal.map_mono le_sup_right (H y hy)

structure IsSelmer (Ξ : S.BoundedMeasures 𝔰) : Prop where
  seed : IsChainPt 𝔰
  reduces : Reduces Ξ
  spec : ∀ T, S.DeepLE T → ∀ (A : Type) [CommRing A] [CA.IsCNL A] {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    [Algebra A R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (P : GPt F n R), Th.IsPointOfSheet y.fst → y.fst.centre ≤ 𝔰 → y.ContOver A →
    IsFlagged S A P → P.Above y.fst → ∀ ρ : MatRep F.G (Fin (n + 1)) R, (∀ g, ρ g = (y.snd.chr (T.toCl g) : R) • P.mat g) →
    Ideal.span {Ξ.val T y} = ρ.selmerDetIdeal A T.set (T.set \ E.P)

variable (T) (γ : 𝔾 p → ℤ_[p]) (j : ℕ) (f : 𝔾 p → ℤ)

def AgreeMod (θ Ξ : S.BoundedMeasures 𝔰) (x : Pt O (S.Tor (n + 1)) R) (d : R) : Prop :=
  ∀ {R' : Type} [CommRing R'] [IsLocalRing R'] [IsArtinianRing R'] (g : R →+* R') (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R'),
    g d = 0 → y.fst = x.map g → S.Over 𝔰 y.fst → tors O _ ≤ RingHom.ker y.snd → Associated (θ.val T y) (Ξ.val T y)

structure AxisBy (c : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) : Prop where
  axis : T.IsAxis c
  eq : ∀ g : F.G, (c (T.toCl g)).toAdd = γ g
def Axis : Prop := ∃ c, AxisBy T γ c

structure TestBy (U : OpenSubgroup T.LevelClassGroup) : Prop where
  tors : CommGroup.torsion T.LevelClassGroup ≤ U.toSubgroup
  eq : ∀ g h : F.G, T.toCl h ∈ U → f (g * h) = f g
def IsTestFn : Prop := ∃ U, TestBy T f U

def psum (W : Polynomial R) : R := newton W.natDegree W.reverse.coeff j

def mass (θ : S.BoundedMeasures 𝔰) (x : Pt O (S.Tor (n + 1)) R) : R :=
  Classical.epsilon fun r => ∃ c U, AxisBy T γ c ∧ TestBy T f U ∧
    r = (psum j (θ.weier c (x.fin U))).coeff.sum fun a m => f (T.out a.out) • m

def nu [IsLocalRing R] (x : Pt O (S.Tor (n + 1)) R) : R :=
  Classical.epsilon fun r => ∃ θ Ξ : S.BoundedMeasures x.centre, Th.IsKatz θ ∧ IsSelmer Th Ξ ∧ r = mass S γ j f θ x - mass S γ j f Ξ x

variable (F n) in
abbrev nuFam : Fam F O n := fun _ _ _ _ x => nu Th γ j f x

variable (𝔰) in
def KatzAt : Prop := ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor (n + 1)) R), Th.IsPointOfSheet x → x.centre ≤ 𝔰 →
  ∀ γ j f, Axis S γ → IsTestFn S f → nu Th γ j f x = 0

variable (n) in
def NuOrd (m : ℕ) : Prop := ∀ {F : Fld E} {A} {S : F.Lev} (σ : Site Th n A S) (γ j f), Axis S γ → IsTestFn S f →
  σ.Ord m (nuFam F n Th γ j f)

variable (S) in
structure IsCross (Z : F.Prime → Finset F.G) (V : F.Lev) (γ' : F.G → ℤ_[p]) : Prop where
  le : S.DeepLE V
  le' : V.DeepLE T
  large : T.Large
  axis : Axis V γ
  live : T.set ⊆ nonvanishingPlaces γ F
  kills : ∀ v, Wild v → ∀ g ∈ Z v, γ g = 0
  van : ∀ w ∈ S, ∀ g ∈ w.D ⊓ F.G, (p : ℤ_[p]) ∣ γ g
  hom : γ' ∈ T.homs ℤ_[p]
  van' : ∀ w ∈ V, BaseChange₃.Van γ' w
  fresh : BaseChange₃.bar γ' ∉ V.homs (ZMod p)

def MassesSupportedOnKernel (Z : F.Prime → Finset F.G) (θ Ξ : S.BoundedMeasures 𝔰) (x : Pt O (S.Tor (n + 1)) R) (d : R) : Prop :=
  ∀ T γ V γ' (h : IsCross S T γ Z V γ'), T.IsSeedPt (BaseChange₃.upSeed (h.le.le.trans h.le'.le) 𝔰) → ∀ j, ¬ p ∣ j →
    ∀ f, IsTestFn T f → (∀ g : F.G, BaseChange₃.bar γ' g = 0 → f g = 0) → d ∣ mass T γ j f θ x - mass T γ j f Ξ x

end ArtinAllFields.EisensteinLadder
