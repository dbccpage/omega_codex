import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.ZZ
open ArtinGalois.Z
section tower
variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {Mx : Set QPlace} (G : Geo B star Mx)
instance : Algebra G.O (WittExtendedSubring G.O) := (Subring.inclusion le_sup_left).toAlgebra
structure Tower where
  D : ℕ → Lev G
  tr : ∀ j, (D (j + 1)).R →ₐ[G.O] (D j).R
  surj : ∀ j, Function.Surjective (tr j)
  hd : ∀ j i, ((D (j + 1)).C.d i).map (tr j) = (D j).C.d i
  hT : ∀ j w n i, ((D (j + 1)).Tm w n i).map (tr j) = (D j).Tm w n i
variable {G} (𝒯 : Tower G)
def Tower.Lim : Subring (∀ j, WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R) := ⨅ j, RingHom.eqLocus
  ((Algebra.TensorProduct.map (AlgHom.id G.O (WittExtendedSubring G.O)) (𝒯.tr j)).toRingHom.comp (Pi.evalRingHom _ (j + 1)))
  (Pi.evalRingHom _ j)
def Tower.Scalar (e : ∀ j, (𝒯.D j).GradedEndomorphismCoordinates ℂ_[p]) : Prop :=
  (∀ j (A : Type) [CommRing A] [Algebra ℂ_[p] A] (y : (𝒯.D j).R →+* A), (𝒯.D j).IsCoefficientAlgebraMap (RingHom.id _) y →
    (𝒯.D (j + 1)).push (e (j + 1)) (y.comp (𝒯.tr j).toRingHom) = (𝒯.D j).push (e j) y) ∧
  ∀ j, (∀ i a a' β, e j i a a' β ∈ WittExtendedSubring G.O) ∧ (𝒯.D j).Chain (RingHom.id _) (e j) ∧
    ∀ y π, (𝒯.D j).OccursInComplex (RingHom.id _) y π → ∃ s, (𝒯.D j).Acts (RingHom.id _) (e j) y π s
structure Hida where
  Λ : Type
  [cr : CommRing Λ]
  [dom : IsDomain Λ]
  [nor : IsIntegrallyClosed Λ]
  [alg : Algebra 𝒯.Lim Λ]
  [fin : Module.Finite 𝒯.Lim Λ]
  pts : Set (Λ →+* ℂ_[p])
  dense : ∀ a, (∀ x ∈ pts, x a = 0) → a = 0
  j : (Λ →+* ℂ_[p]) → ℕ
  y : ∀ x, (𝒯.D (j x)).R →+* ℂ_[p]
  π : (Λ →+* ℂ_[p]) → Form
  lies : ∀ x ∈ pts, ∃ ev : WittExtendedSubring G.O ⊗[G.O] (𝒯.D (j x)).R →+* ℂ_[p], (∀ o r, ev (o ⊗ₜ r) = o * y x r) ∧
    ∀ a : 𝒯.Lim, x (algebraMap _ Λ a) = ev (a.1 (j x))
  occ : ∀ x ∈ pts, (𝒯.D (j x)).OccursInComplex (RingHom.id _) (y x) (π x)
  hecke : ∀ v ∉ G.S, ∀ i, ∃ h : Λ, ∀ x ∈ pts, x h = ((π x).H B.ι v).coeff i
attribute [instance] Hida.cr Hida.dom Hida.nor Hida.alg Hida.fin
end tower
def KatzTypeScalarEndomorphism : Prop := TwEx → LamEx → Dens → ForallPadicBases fun p _ B => KatzOp B → OneFormMeasureTheorem B → ∀ star (G : Geo B star ∅) (𝒯 : Tower G) f,
  IsFn G.G G.S f → (∀ g ∈ G.G, f g ∈ WittSubring p) → ∃ e, 𝒯.Scalar e ∧ ∀ j y π, (𝒯.D j).OccursInComplex (RingHom.id _) y π →
    (𝒯.D j).Acts (RingHom.id _) (e j) y π (B.katzThetaMeasure star π G.S G.T f)
def ScalarTowerHidaElementExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Base p) star Mx (G : Geo B star Mx) (𝒯 : Tower G) (H : Hida 𝒯) e,
  𝒯.Scalar e → ∃ a : H.Λ, ∀ x ∈ H.pts, (𝒯.D (H.j x)).Acts (RingHom.id _) (e (H.j x)) (H.y x) (H.π x) (x a)
section fam
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {A : Type} [CommRing A] (X : Family B L A)
structure Slices (star : Bool) (S' T' : ℕ → Set QPlace) where
  G : ℕ → Geo B star ∅
  tow : ∀ m, Tower (G m)
  n : ℕ → ℕ
  H : ∀ m, Fin (n m + 1) → Hida (tow m)
  i : (A →+* Ultra ℂ_[p]) → ∀ m, Fin (n m + 1)
  pt : ∀ x m, (H m (i x m)).Λ →+* ℂ_[p]
  mod : ∀ᶠ m in NatHyperfilter, (G m).S = S' m ∧ (G m).T = T' m
  mem : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, pt x m ∈ (H m (i x m)).pts ∧ Same ((H m (i x m)).π (pt x m)) (X.π x m)
  f5 : ∀ a : ∀ m i, (H m i).Λ, ∃ b : A, ∀ x ∈ X.pts, HasLim (fun m => pt x m (a m (i x m))) (x b)
def Sliced : Prop := ∀ star S (G : ℕ → Subgroup GQ) S' T', IsLevel L S → X.S₀ ⊆ S → IsFieldSeq L.toSubgroup G →
  IsSetSeq S S' → (∀ᶠ m in NatHyperfilter, B.IsModulus star (G m) (S' m) (T' m)) → Nonempty (Slices X star S' T')
end fam
def ZetaMeasuresOfKatzTower : Prop := KatzTypeScalarEndomorphism → ScalarTowerHidaElementExists → TwEx → LamEx → Dens → LocWell → ForallPadicBases fun p _ B => KatzOp B → OneFormMeasureTheorem B →
  ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A), Sliced X → X.HasMeasures
end ArtinGalois.ZZ
