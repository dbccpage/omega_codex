import Gln.GaussianModel.Cohomology.Lifting.Defs
import Gln.GaussianModel.Cohomology.GenericFibre.Main

noncomputable section

@[simps] def RamanujanBound.Variety.System.line {k σ : Type} [Field k] [Unique σ] {X : RamanujanBound.Variety k} (x : X.System (Option σ)) : X.System (Fin 2) :=
  ⟨x.deg, ![x.val none, x.val (some default)], Fin.forall_fin_two.2 ⟨x.mem _, x.mem _⟩, x.irr_le.trans <| Ideal.radical_mono <| Ideal.span_mono <|
    Set.range_subset_iff.2 (Option.forall.2 ⟨⟨0, rfl⟩, Unique.forall_iff.2 ⟨1, rfl⟩⟩)⟩

namespace GaussianCohomology.Lift
open RamanujanBound Variety ClassSpace GaussianFoundations.Laurent
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Unique σ] {t : σ → K} {R : Type} [OpField R] [Algebra k R]

variable (k t) in
structure Family where
  {X : Variety k}
  {Y : Variety K}
  [total : X.Projective]
  [projective : Y.Projective]
  {j : Map Y X}
  [linear : j.Linear]
  {x : X.System (Option σ)}
  generic : j.GenericFibre x t
  flat : x.line.Flat X.A

attribute [instance] Family.total Family.projective Family.linear

namespace Family

abbrev P (𝒳 : Family k t) : Variety k := 𝒳.x.line.special

abbrev fromSpecial (𝒳 : Family k t) : Map 𝒳.P 𝒳.X := 𝒳.x.line.fromSpecial

structure Hom (𝒱 𝒳 : Family k t) where
  total : Map 𝒱.X 𝒳.X
  gen : Map 𝒱.Y 𝒳.Y
  [linear : total.Linear]
  [linear' : gen.Linear]
  comm : total.comp 𝒱.j = 𝒳.j.comp gen
  val (a) : total.ring (𝒳.x.val a) = 𝒱.x.val a

attribute [instance] Hom.linear Hom.linear'

variable {𝒱 𝒳 : Family k t} (p : 𝒱.Hom 𝒳)

def Hom.special : Map 𝒱.P 𝒳.P := (p.total.comp 𝒱.fromSpecial).toCut _ <| (Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 <|
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (p.val _))

instance : p.special.Linear := ⟨Map.Linear.commutes (f := p.total.comp 𝒱.fromSpecial)⟩

theorem Hom.comp_special : 𝒳.fromSpecial.comp p.special = p.total.comp 𝒱.fromSpecial := rfl

end Family

variable {P V : Variety k}

variable (P) in
structure Component where
  (I J : Ideal P.A)
  [homog : P.Homog I]
  [homog' : P.Homog J]
  null : I * J ≤ P.torsion P.A
  {B : Variety k}
  [projective : B.Projective]
  [smooth : B.IsSmooth]
  g : Map (P.cut I) B
  [linear : g.Linear]

attribute [instance] Component.homog Component.homog' Component.projective Component.smooth Component.linear

namespace Component
variable [P.Projective] [V.Projective] (Z : Component P) (q : ClassSpace Z.B R)

def Vanishes : Prop := ∀ (W : Variety k) [W.Projective] (c : Map W (P.cut Z.I)) [c.Linear], Z.J ≤ RingHom.ker ((P.cutMap Z.I).comp c).ring →
  ∀ (Λ : Wild k R) (y : ClassSpace W Λ), chi (cap Λ.pair (Z.g.comp c) q y) = 0

structure IsProduct (μ : ClassSpace P R →L[ℝ] ℝ) : Prop where
  inside (z) : μ (push (P.cutMap Z.I) z) = chi (act Z.g q z)
  outside (z) : μ (push (P.cutMap Z.J) z) = 0

structure IsSquare (p₁ p₂ : Map V P) (ν : ClassSpace V R →L[ℝ] ℝ) : Prop where
  inside {W : Variety k} [W.Projective] (a : Map W V) (b₁ b₂ : Map W (P.cut Z.I)) [a.Linear] [b₁.Linear] [b₂.Linear] :
    (P.cutMap Z.I).comp b₁ = p₁.comp a → (P.cutMap Z.I).comp b₂ = p₂.comp a → ∀ z, ν (push a z) = chi (act (Z.g.comp b₁) q (act (Z.g.comp b₂) q z))
  outside {W : Variety k} [W.Projective] (a : Map W V) [a.Linear] :
    (∀ y, (p₁.comp a).pt y ∈ P.zeros Z.J ∨ (p₂.comp a).pt y ∈ P.zeros Z.J) → ∀ z, ν (push a z) = 0

end Component

structure IsLift (𝒳 : Family k t) (Z : Component 𝒳.P) (q : ClassSpace Z.B R) {F : Type} [OpField F] [Algebra k F] [Algebra K F] (i : R →ₒ[k] F)
    (E : Ext K F) (q' : ClassSpace 𝒳.Y E) : Prop where
  one {𝒱 : Family k t} (p : 𝒱.Hom 𝒳) : ∃ μ, Z.IsProduct q μ ∧
    ∀ a, chi (act p.gen q' (ClassSpace.map E.emb.alg (ClassSpace.generic 𝒱.j i.alg a))) = μ (push p.special (pull 𝒱.fromSpecial a))
  two {𝒱 : Family k t} (p₁ p₂ : 𝒱.Hom 𝒳) : ∃ ν, Z.IsSquare q p₁.special p₂.special ν ∧
    ∀ a, chi (act p₁.gen q' (act p₂.gen q' (ClassSpace.map E.emb.alg (ClassSpace.generic 𝒱.j i.alg a)))) = ν (pull 𝒱.fromSpecial a)

end GaussianCohomology.Lift
