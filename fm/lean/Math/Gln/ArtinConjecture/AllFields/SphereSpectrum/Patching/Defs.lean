import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LiftDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Defs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
variable (p : ℕ) [StableData p]

section
variable {A B : Type} [CommRing A] [Algebra (ZMod p) A] [CommGroup B] (β : B →* A) (J : Type) [SmallCategory J] (α : Type)

structure Obj extends LinearComplexDiagram A J where
  proj : ∀ j, Module.Projective A (obj j)
  lift : Lift (toLinearComplexDiagram.cx p β)

structure Layer where
  (R X X' : Obj p β J)
  π : ∀ j, R.obj j →ₗ[A] X.obj j
  ι : ∀ j, X.obj j →ₗ[A] X'.obj j
  Z : α → ∀ j, R.obj j →ₗ[A] X'.obj j
  sph_π : Sph (𝟭 _) R.lift X.lift 0 fun j => π j.1
  sph_ι : Sph (𝟭 _) X.lift X'.lift 0 fun j => ι j.1
  sph_Z : ∀ a, Sph (𝟭 _) R.lift X'.lift 0 fun j => Z a j.1
  qis : ∀ j, IsQuasiIsomorphism (π j)
  z : α → ∀ j, Module.End A (X.obj j)
  isHom : ∀ a j, IsHom 0 (z a j)
  htpy : ∀ a j, Htpy A 0 (Z a j) fun x => ι j (z a j (π j x))

variable {p β J α} {J₀ I : Type} [SmallCategory J₀] [SmallCategory I] (Y₀ : Layer p β J₀ α) (Y : Layer p β J α)

def Layer.word (w : List α) (j : J) : Module.End A (Y.X.obj j) := (w.map (Y.z · j)).prod

def Layer.Reduces (j₀ : J₀) {j : J} (σ : j ⟶ j) (r : Y.X.obj j →ₗ[A] Y₀.X.obj j₀) : Prop :=
  ∃ (r' : Y.X'.obj j →ₗ[A] Y₀.X'.obj j₀) (t : Y₀.X.obj j₀ →ₗ[A] Y₀.R.obj j₀) (u : Aˣ), SmithTheory.IsPerm p (Y.X.map σ) r ∧ SmithTheory.IsPerm p (Y.X'.map σ) r' ∧
    SmithTheory.Induces (Y.X.map σ) r r' (Y.ι j) (Y₀.ι j₀) ∧ IsHom 0 t ∧ (∀ x, Y₀.π j₀ (t x) = x) ∧
    ∀ a, ∃ f : Y.X.obj j →ₗ[A] Y.X'.obj j, EqHom (Y.X.map σ) (Y.X'.map σ) f ∧ EqHtpy A (Y.R.map σ) (Y.X'.map σ) (Y.Z a j) (f ∘ Y.π j) ∧
      SmithTheory.Induces (Y.X.map σ) r r' f fun x => (u : A) • Y₀.Z a j₀ (t x)

structure LayerLinkData (u₀ : I ⥤ J₀) (u : I ⥤ J) (c : ∀ i : I, i ⟶ i) (b : ℕ) where
  V : Obj p β I
  down : ∀ i, V.obj i →ₗ[A] Y₀.X.obj (u₀.obj i)
  up : ∀ i, V.obj i →ₗ[A] Y.X.obj (u.obj i)
  sph_down : Sph (ix B u₀) V.lift Y₀.X.lift 0 fun i => down i.1
  sph_up : Sph (ix B u) V.lift Y.X.lift 0 fun i => up i.1
  bdd : ∀ i, SmithTheory.Bdd (Y.X.map (u.map (c i))) b
  bdd_tube : ∀ i, SmithTheory.Bdd (V.map (c i)) b
  core : ∀ i, ∃ (V₀ : DGModule A) (r : V.obj i →ₗ[A] V₀) (aug : V₀ →ₗ[A] Y₀.X.obj (u₀.obj i)), SmithTheory.IsPerm p (V.map (c i)) r ∧ Ch.IsEquiv A 0 aug ∧
    ∀ x, aug (r x) = down i x
  reduces : ∀ i, ∃ r, Y₀.Reduces Y (u₀.obj i) (u.map (c i)) r ∧ ∀ x, r (up i x) = down i x
end

variable {p} {ι κ J : Type} {A B α : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)]
  [Field κ] [SmallCategory J] {β : ∀ i, B i →* A i} (ξ : (∀ i, A i) →+* κ) (Y : ∀ i, Layer p (β i) J (α i)) (w : ∀ i, List (α i))

abbrev patchedOperator₂ (j : J) : Module.End κ (Patched ξ fun i => (Y i).X.obj j) := pat.map ξ 0 fun i => (Y i).word (w i) j

structure IsGood : Prop where
  bdd : ∃ b, ∀ i j, SmithTheory.Bdd (1 : Module.End (A i) ((Y i).X.obj j)) b
  interior : ∀ j, ∃ h, ξ h ≠ 0 ∧ ∀ i, Isog (h i) ((Y i).ι j)
  fitting : ∀ j, Fitting (patchedOperator₂ ξ Y w j)

end ArtinAllFields.SphereSpectrum.Pat
