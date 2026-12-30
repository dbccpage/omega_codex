import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Defs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {R : Type} [CommRing R]
namespace LevelAlphabet
variable (𝔞 : LevelAlphabet 𝔱 S) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (b : ℕ)

def IsTheta (s : 𝒰 (OO W) D.K n →+* R) (val : (𝔱.fr n S).Ops 𝔱.𝔫 → R) : Prop :=
  ∀ T ∈ (𝔱.fr n S).polys (𝔞.set n), ∀ a c, (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) T a c → s c * val T = s a

structure Deforms [IsLocalRing R] (τ : (𝔱.fr n S).Tower 𝔱.𝔫) (s : 𝒰 (OO W) D.K n →+* ResidueField R) (g : 𝕋 (OO W) D.K n →+* R)
    (val : (𝔱.fr n S).Ops 𝔱.𝔫 → R) : Prop where
  ov : ∀ r, residue R (g r) = s (data _ _ n r)
  ker : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g
  has : (𝔱.fr n S).Has τ g val
  theta : 𝔞.IsTheta 𝔶 s (residue R ∘ val)

def Cuts (τ : (𝔱.fr n S).Tower 𝔱.𝔫) (g : 𝕋 (OO W) D.K n →+* R) (val : (𝔱.fr n S).Ops 𝔱.𝔫 → R) : Prop :=
  ∃ e, (𝔱.fr n S).CutsOutRankOneEigenmodule τ g e val ∧ ∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys (𝔞.set n)

variable (C : Cut n) (𝔦 : Ideal (𝒰 (OO W) D.K n))

structure AtEdge : Prop where
  line : ∃ val, 𝔞.Cuts ((𝔱.fr n S).ord _) ((gen 𝔦).comp (data (OO W) D.K n).toRingHom) val ∧ 𝔞.IsTheta 𝔶 (gen 𝔦) val
  values : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] s (g : _ →+* R) val, RingHom.ker s = 𝔦 →
    𝔞.Deforms 𝔶 (C.c + b) ((𝔱.fr n S).ord _) s g val → g (uT _ _ n).w = 0 →
    (𝔞.Cuts ((𝔱.fr n S).ord _) g val → ∀ T ∈ (𝔱.fr n S).polys (𝔞.set n), (𝔱.fr n S).theta (hecke ((blk D (C.c + b)).locus 𝔶 S)) T = 0 → val T = 0) ∧
    ∀ g₃ : C.𝕋₃ (OO W) D.K →+* R, g₃.comp (C.in₀ _ _).toRingHom = g → (∀ r, residue R (g₃ r) = s (C.data₃ _ _ r)) →
      ends₃ (OO W) C S ≤ RingHom.ker g₃ → hecke 𝔦 ≤ RingHom.ker g

structure Arc where
  R : Type
  [ring : CommRing R] [cnl : ArtinSoluble.CA.IsCNL R] [dom : IsDomain R]
  s : 𝒰 (OO W) D.K n →+* ResidueField R
  g : C.𝕋₃ (OO W) D.K →+* R
  ker_s : RingHom.ker s = 𝔦
  ov : ∀ r, residue R (g r) = s (C.data₃ _ _ r)
  w : g (C.in₀ _ _ (uT _ _ n).w) ≠ 0
  prod : C.prod ⊥ (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S)) ≤ RingHom.ker g
  val : (𝔱.fr n S).Ops 𝔱.𝔫 → R
  val₁ : (𝔱.fr C.k S).Ops 𝔱.𝔫 → R
  whole : 𝔞.Deforms 𝔶 (C.c + b) (𝔱.crit n (C.c + b) S) s (g.comp (C.in₀ _ _).toRingHom) val
  ours : 𝔞.Deforms (summand 𝔶 C.c C.k) b (𝔱.crit C.k b S) (s.comp (C.constituentSubMap _ _).toRingHom) (g.comp (C.in₁ _ _).toRingHom) val₁
  cuts : 𝔞.Cuts (𝔱.crit n (C.c + b) S) (g.comp (C.in₀ _ _).toRingHom) val ∧ 𝔞.Cuts (𝔱.crit C.k b S) (g.comp (C.in₁ _ _).toRingHom) val₁
attribute [instance] Arc.ring Arc.cnl Arc.dom

variable (A) in
structure Edge : Prop where
  eq : 𝔦 = (edgeDivisor D (C.c + b) C.edge).locus 𝔶 S
  whole : 𝔞.Generic A 𝔶 (C.c + b)
  ours : 𝔞.Generic A (summand 𝔶 C.c C.k) b
  other : Ready 𝔱 A (summand 𝔶 C.c' C.k') S
  comap_eq_locus : 𝔦.comap (C.constituentSubMap _ _) = (blk D b).locus (summand 𝔶 C.c C.k) S
  other_eq : 𝔦.comap (C.other _ _) = Cond.locus {} (summand 𝔶 C.c' C.k') S
  good : ¬ 𝔞.Bad 𝔶 (C.c + b) 𝔦

end LevelAlphabet
end ArtinAllFields.EF.RankInduction₂.Purity₃
