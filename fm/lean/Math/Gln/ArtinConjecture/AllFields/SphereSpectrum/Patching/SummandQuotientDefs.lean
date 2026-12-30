import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.IntegralDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
variable {p j : ℕ} [StableData p] [Stable p] [ChainData p] {ι κ J K : Type} {A B α : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod p) (A i)]
  [∀ i, CommGroup (B i)] [Field κ] [Algebra (ZMod p) κ] [SmallCategory J] [SmallCategory K] {β : ∀ i, B i →* A i}

structure Shows (ξ : (∀ i, A i) →+* κ) (Y : ∀ i, Layer p (β i) J (α i)) (w : ∀ i, List (α i)) (v : K ⥤ J) (E : Cx (p ^ j) (K × SingleObj κˣ)) where
  C : ∀ i, Cx (p ^ j) (K × SingleObj (B i))
  r : ∀ i c, (C i).M c →+ (Y i).X.obj (v.obj c.1)
  integral : ∀ i, Integral ((Y i).X.lift.comap (ix (B i) v)) (C i) (((Y i).X.comap v).cx p (β i)) (r i) fun _ x => x
  q : ∀ c, ℤ → (∀ i, (C i).M (c, .star _)) →+ E.M (c, .star _)
  ultra : IsUltraMap β (Units.coeHom κ) ξ C E q
  N : Cx p (K × SingleObj κˣ)
  scalar : Scalar (Units.coeHom κ) N
  ρ : ∀ c, E.M c →+ N.M c
  red : IsRed E N ρ
  f : ∀ c : K × SingleObj κˣ, (Patched ξ fun i => (Y i).X.obj (v.obj c.1)) → N.M c
  isMap : IsMap (𝟭 _) (patchedComplex p (Units.coeHom κ) ξ fun i => (Y i).X.comap v) N 0 f
  square : ∀ c n (x : ∀ i, (C i).M (c, .star _)), (∀ i, x i ∈ DifferentialGrading.X n) → ρ _ (q c n x) = f (c, .star _) (pat.mk ξ _ n fun i => r i (c, .star _) (x i))
  localises : ∀ c, Localises (patchedOperator₂ ξ Y w (v.obj c.1)) (f c)

end ArtinAllFields.SphereSpectrum.Pat
