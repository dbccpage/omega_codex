import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.TensorPatching
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FiniteToriDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.WeightTwistDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
variable {p N : ℕ} (j : ℕ) [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W J K A A' B α : Type} [CommRing W] [SmallCategory J]
  [SmallCategory K] [CommRing A] [CommRing A'] [CommGroup B]

structure Near.At {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {G : Grid Γ J} {Q : J → Type} {pr : ∀ c, G.Q c → Q c} {l : ℕ}
    {Y : OperatorCalculus.Cx (StageRing W Γ l)} {X : LinearComplexDiagram A J} (s : Near G pr Y X) (w : W → A) (χ : Γ → A) : Prop where
  const : ∀ c a f, s.ρ c (algebraMap W _ a) f = w a • f
  of : ∀ c (t : Γ) f x, s.ρ c (ArtinAllFields.Pat.StageRing.of W (t : Qt Γ l)) f (pr c x) = χ t * f (pr c (G.q c t * x))

variable [Algebra ℤ_[p] W] (κ : ArtinAllFields.Pat.KroneckerClassFamily E W) [StableData p] [Stable p] [Pat.ChainData p] [Algebra (ZMod p) A] [Algebra (ZMod (p ^ j)) A']

structure StageModel (G : Grid (S.Tor N) J) (v : J ⥤ K) (lev : J → ℕ) (a : StageIndex₂) {D : Type} (la : α → D → ArtinAllFields.Pat.StageIdeles F a → StageRing W (S.Tor N) a.1)
    (sc : D → A) (π : A' →+* A) (β' : B →* A') (w : W → A') (χ : S.Tor N → A') {β : B →* A} (L : Pat.Layer p β K α) where
  Q : J → Type
  pr : ∀ c, G.Q c → Q c
  bij : ∀ c, lev c ≤ a.1 → Function.Bijective (pr c)
  C : LinearComplexDiagram A' J
  up : Near G pr (ArtinAllFields.Pat.stY W (.id (S.Tor N)) .univ a) C
  dn : Near G pr (ArtinAllFields.Pat.stY W (.id (S.Tor N)) .univ a) (L.X.comap v)
  up_at : up.At w χ
  dn_at : dn.At (π ∘ w) (π ∘ χ)
  r : ∀ c, C.obj c →ₛₗ[π] L.X.obj (v.obj c)
  r_b : ∀ c n y f, r c (up.b c n y f) = dn.b c n y (π ∘ f)
  op : ∀ x c n y f, L.z x (v.obj c) (dn.b c n y f) =
    ∑ᶠ d, sc d • dn.b c n (((ArtinAllFields.Pat.ordinaryZetaOperator _ _ _ _ (S.st a.2) (κ.ker F _ N a.2) (la x d)).f n).hom y) f
  integral : Pat.Integral (L.X.lift.comap (Pat.ix B v)) (C.cx (p ^ j) β') ((L.X.comap v).cx p β) (fun c => (r c.1).toAddMonoidHom) fun _ x => x

end ArtinAllFields.SphereSpectrum.Lim
