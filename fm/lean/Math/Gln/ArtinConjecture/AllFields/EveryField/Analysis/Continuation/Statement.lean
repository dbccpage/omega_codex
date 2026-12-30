import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.TwoVariableDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
noncomputable section
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R C : Type} [CommRing R] [IsCNL R]
  [Algebra (Z2 p) R] [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C]

scoped instance (priority := low) : Algebra (Z2 p) (𝕆 R) := Algebra.compHom _ (algebraMap (Z2 p) R)
scoped instance : IsLocalHom (algebraMap R (𝕆 R)) := ((local_hom_TFAE _).out 1 3).2 MC.𝕆.maximalIdeal_eq.ge

variable (K) in
structure Torus where
  G : Type
  [group : CommGroup G] [top : TopologicalSpace G] [fin : IsFiniteZpModule p G] [free : IsMulTorsionFree G]
  E : Edge p G
  S : Vec.Site K E
  alone : IsAlone S
  d : G →* Multiplicative ℤ_[p]
  d_eq : ∀ g, ((d g).toAdd : ℚ_[p]) = (E.ℓ g).toAdd
  d_loc : ∀ w : Blk.weil K, d (S.π (Blk.recip w)) = MC.unitLog₂ (MC.fixingCyclotomicCharacter (Blk.weilToGalois w))

attribute [instance] Torus.group Torus.top Torus.fin Torus.free

structure Torus.IsGlobalTwistAt {E : ImagQuad p} {F : Fld E} {B : Base p} {v : B.PrimesAboveP F.K} (𝒯 : Torus v.K) (S : F.Lev) (π : S.LevelClassGroup →ₜ* 𝒯.G) : Prop where
  here : ∀ w : Blk.weil v.K, π (cl F.G S.set (B.dec v.emb (Blk.weilToGalois w))) = 𝒯.S.π (Blk.recip w)
  away : ∀ v' ≠ v, ∀ g ∈ (B.place v'.emb).I ⊓ F.G, π (cl F.G S.set g) = 1

variable (p R C) in
structure BanachAlgebraPoint where
  A : Type
  [i₁ : NormedCommRing A] [i₂ : NormedAlgebra C A] [i₃ : NormedAlgebra ℂ_[p] A] [i₄ : IsScalarTower ℂ_[p] C A] [i₅ : CompleteSpace A] [i₆ : IsUltrametricDist A]
  ι : 𝕆 R →+* A
  pt : IsPt p ι

attribute [instance] BanachAlgebraPoint.i₁ BanachAlgebraPoint.i₂ BanachAlgebraPoint.i₃ BanachAlgebraPoint.i₄ BanachAlgebraPoint.i₅ BanachAlgebraPoint.i₆

abbrev BanachAlgebraPoint.baseRingHom₂ (x : BanachAlgebraPoint p R C) : R →+* x.A := x.ι.comp (algebraMap R _)

def bound (h : Fin N → ℤ) : ℤ := 4 * (N + 1) * ∑ i, (|h i| + 1)

namespace Torus
variable [Fact (7 ≤ p)] [PComplete p R] (𝒯 : Torus K) (F : Model 𝔈 K) (s : Bool) (b : ℤ)

variable (C) in
def dom : Set (Chars 𝒯.G C) := {χ | ∃ m, (∀ σ ∈ cmType K s, b ≤ m σ) ∧ χ ∈ hyp C 𝒯.S.π (cmType K s) m}

def atInf {Y : Type} [TopologicalSpace Y] (m : Two.Maps 𝒯.E R 𝒯.d) (μ : Set Y → 𝒯.E.𝔸 R) (φ : Y → R) (z : Y → Kˣ) : MC.𝔸 R 𝒯.G :=
  EF.Op.adic (maximalIdeal _) (fun U => algebraMap (𝕆 R) (MC.𝔸 R 𝒯.G) (MC.evAt 1 (m.mc (m.here (μ U))))) fun y => φ y • Iwasawa.of (𝕆 R) (𝒯.S.π (z y))⁻¹

structure Ext (φ : GL (Fin N) K → R) (Θ : MC.𝔸 R 𝒯.G) where
  m : Two.Maps 𝒯.E R 𝒯.d
  θ : Two 𝒯.E R
  u : MC.𝔸 R 𝒯.G
  unit : IsUnit u
  supp : MC.Supp 𝒯.E.D u
  vec : ∀ α, 𝒯.atInf m (EF.Op.meas F s 𝒯.S R α) φ (·.det) = u * m.mc (m.here (EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ φ) α))
  eq : Θ = u * m.mc θ

def Continues (φ : GL (Fin N) K → R) (ω : Rˣ) (Θ : MC.𝔸 R 𝒯.G) (x : BanachAlgebraPoint p R C) (f : Chars 𝒯.G C → x.A) : Prop :=
  ∃ (e : 𝒯.Ext F s φ Θ) (α : _) (z : Kˣ), (z : K) = p ∧ IsUnit (EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ φ) α) ∧
    let l := 𝒯.E.spec (algebraMap R (𝕆 R)) (Ring.inverse (EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ φ) α))
    let c y := tn F s (x.baseRingHom₂ ∘ φ) y α
    IsScal C F 𝒯.S s b x.ι l c (algebraMap R _ ∘ φ) ∧ Cont 𝔈 𝒯.S s b x.ι l c (ω.val • Iwasawa.of (𝕆 R) (𝒯.S.π z ^ N)) (e.m.edge e.θ) f

def Collides (h : Fin N → ℤ) (k : ℤ) (δ : K.fixingSubgroup → R) (x : BanachAlgebraPoint p R C) (χ : Chars 𝒯.G C) : Prop := ∃ m : Emb p K → ℤ,
  (∀ σ ∈ cmType K s, bound h ≤ m σ) ∧ (∀ σ ∈ cmType K !s, ∀ i, m σ + h i ≤ 0) ∧
    ∀ w : Blk.weil K, (χ (𝒯.S.π (Blk.recip w)) : C) • x.baseRingHom₂ (δ (Blk.weilToGalois w)) = algebraMap ℂ_[p] _ (Blk.mono (m · + k) (Blk.recip w))

end Torus
end ArtinAllFields.EF.An
