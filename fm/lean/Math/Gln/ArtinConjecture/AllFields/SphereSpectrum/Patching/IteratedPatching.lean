import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Functoriality
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LinearIdentities
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.Defs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
variable {p : ℕ} [StableData p] [Stable p] {I J J₀ : Type} [SmallCategory I] [SmallCategory J] [SmallCategory J₀]
  {ι κ G α : Type} {A B : ι → Type} [∀ i, CommRing (A i)] [CommRing κ] {ξ : (∀ i, A i) →+* κ} [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)]
  [CommGroup G] [Algebra (ZMod p) κ] {β : ∀ i, B i →* A i} {γ : G →* κ}

section
variable (Y : Layer p γ J α)
theorem Layer.lπ : IsLinearDiagramMap (𝟭 J) Y.R.toLinearComplexDiagram Y.X.toLinearComplexDiagram Y.π := .of Y.sph_π.isMap
theorem Layer.lι : IsLinearDiagramMap (𝟭 J) Y.X.toLinearComplexDiagram Y.X'.toLinearComplexDiagram Y.ι := .of Y.sph_ι.isMap
theorem Layer.isLinearDiagramMap_Z (a) : IsLinearDiagramMap (𝟭 J) Y.R.toLinearComplexDiagram Y.X'.toLinearComplexDiagram (Y.Z a) := .of (Y.sph_Z a).isMap
end

variable [Fact p.Prime] [StableUniv p] [StableOps p] (pt : Patchable p β γ ξ)

def Patchable.lift (X : ∀ i, Obj p (β i) J) : Lift (patchedComplex p γ ξ fun i => (X i).toLinearComplexDiagram) := (pt.exists_isLiftPatch (fun i => (X i).lift) fun i => (X i).proj).choose

theorem Patchable.isPat (X : ∀ i, Obj p (β i) J) : IsLiftPatch γ ξ (fun i => (X i).lift) (pt.lift X) :=
  (pt.exists_isLiftPatch (fun i => (X i).lift) fun i => (X i).proj).choose_spec

theorem Patchable.sph (X : ∀ i, Obj p (β i) I) (Y : ∀ i, Obj p (β i) J) (u : I ⥤ J) (f : ∀ i j, (X i).obj j →ₗ[A i] (Y i).obj (u.obj j))
    (s : ∀ i, Sph (ix _ u) (X i).lift (Y i).lift 0 fun j => f i j.1) : Sph (ix G u) (pt.lift X) (pt.lift Y) 0 fun j => pat.map ξ 0 (f · j.1) :=
  (pt.isPat X).sph pt (fun i => (X i).proj) (pt.isPat Y) f s

theorem Patchable.sph' (X Y : ∀ i, Obj p (β i) J) (f : ∀ i j, (X i).obj j →ₗ[A i] (Y i).obj j)
    (s : ∀ i, Sph (𝟭 _) (X i).lift (Y i).lift 0 fun j => f i j.1) : Sph (𝟭 _) (pt.lift X) (pt.lift Y) 0 fun j => pat.map ξ 0 (f · j.1) :=
  pt.sph X Y (𝟭 J) f s

variable (keep : ∀ M : ∀ i, DGModule (A i), (∀ i, Module.Projective (A i) (M i)) → Module.Projective κ (Patched ξ M))
open ArtinAllFields.SphereSpectrum.Pat.pat

protected abbrev Obj.pat (X : ∀ i, Obj p (β i) J) : Obj p γ J := ⟨.pat ξ fun i => (X i).toLinearComplexDiagram, fun j => keep _ fun i => (X i).proj j, pt.lift X⟩

protected abbrev Layer.pat (Y : ∀ i, Layer p (β i) J α) : Layer p γ J α where
  R := .pat pt keep fun i => (Y i).R
  X := .pat pt keep fun i => (Y i).X
  X' := .pat pt keep fun i => (Y i).X'
  π j := map ξ 0 fun i => (Y i).π j
  ι j := map ξ 0 fun i => (Y i).ι j
  Z a j := map ξ 0 fun i => (Y i).Z a j
  sph_π := pt.sph' _ _ (fun i => (Y i).π) fun i => (Y i).sph_π
  sph_ι := pt.sph' _ _ (fun i => (Y i).ι) fun i => (Y i).sph_ι
  sph_Z a := pt.sph' _ _ (fun i => (Y i).Z a) fun i => (Y i).sph_Z a
  qis j := (isEquiv ξ (f := fun i => (Y i).π j) fun i => have := (Y i).R.proj j; have := (Y i).X.proj j
    ((Y i).qis j).isEquiv (DGModule.isDG _) (DGModule.isDG _) ((Y i).lπ.isHom j)).qis
  z a j := map ξ 0 fun i => (Y i).z a j
  isHom a j := isHom_map fun i => (Y i).isHom a j
  htpy a j := (Pat.pat.htpy ξ (f' := fun i => ((Y i).ι j ∘ₗ (Y i).z a j) ∘ₗ (Y i).π j) fun i => (Y i).htpy a j).congr fun x => by
    rw [map₀_comp ξ (f := fun i => (Y i).π j) fun i => ((Y i).lπ.isHom j).deg, map₀_comp ξ fun i => ((Y i).isHom a j).deg]

variable {Y₀ : ∀ i, Layer p (β i) J₀ α} {Y : ∀ i, Layer p (β i) J α}

protected theorem Layer.Reduces.pat {j₀ : J₀} {j : J} {σ : j ⟶ j} {r : ∀ i, (Y i).X.obj j →ₗ[A i] (Y₀ i).X.obj j₀}
    (h : ∀ i, (Y₀ i).Reduces (Y i) j₀ σ (r i)) : (Layer.pat pt keep Y₀).Reduces (.pat pt keep Y) j₀ σ (map ξ 0 r) := by
  choose r' t u k k' ind ht sec f hf hh br using h
  refine ⟨map ξ 0 r', map ξ 0 t, Units.map ξ.toMonoidHom (MulEquiv.piUnits.symm u), isPerm ξ k, isPerm ξ k',
    induces ξ k k' (fun i => ((Y i).lι.isHom j).deg) (fun i => (Y i).lι.nat σ) ind, isHom_map ht, retract ξ (fun i => (ht i).deg) sec,
    fun a => ⟨map ξ 0 (f · a), eqHom ξ (fun i => (k i).hom.deg) (hf · a), ?_, fun x e => ?_⟩⟩
  · have := eqHtpy ξ (f' := fun i => f i a ∘ₗ (Y i).π j) (fun i => ((Y i).R.isHom σ).deg) (hh · a)
    rwa [funext (map₀_comp ξ (f := fun i => (Y i).π j) (fun i => ((Y i).lπ.isHom j).deg) (f · a))] at this
  · refine (induces ξ k (f₀ := fun i => (u i : A i) • (Y₀ i).Z a j₀ ∘ₗ t i) k' (fun i => (hf i a).deg) (fun i => (hf i a).eqv) (br · a) x e).trans ?_
    rw [map₀_smul, map₀_comp ξ fun i => (ht i).deg]; rfl

protected def LayerLinkData.pat {u₀ : I ⥤ J₀} {u : I ⥤ J} {c b} (h : ∀ i, LayerLinkData (Y₀ i) (Y i) u₀ u c b) : LayerLinkData (.pat pt keep Y₀) (.pat pt keep Y) u₀ u c b where
  V := .pat pt keep fun i => (h i).V
  down j := map ξ 0 fun i => (h i).down j
  up j := map ξ 0 fun i => (h i).up j
  sph_down := pt.sph _ _ u₀ (fun i => (h i).down) fun i => (h i).sph_down
  sph_up := pt.sph _ _ u (fun i => (h i).up) fun i => (h i).sph_up
  bdd j := Pat.pat.bdd ξ (fun i => ((Y i).X.isHom _).deg) fun i => (h i).bdd j
  bdd_tube j := Pat.pat.bdd ξ (fun i => ((h i).V.isHom _).deg) fun i => (h i).bdd_tube j
  core j := by
    choose V r aug k e t using fun i => (h i).core j
    exact ⟨Pat.pat ξ V, map ξ 0 r, map ξ 0 aug, isPerm ξ k, isEquiv ξ e, triangle ξ (fun i => (k i).deg) t⟩
  reduces j := by
    choose r k t using fun i => (h i).reduces j
    exact ⟨map ξ 0 r, .pat pt keep k, triangle ξ (fun i => (h i).sph_up.isMap.deg (j, .star _)) t⟩

end ArtinAllFields.SphereSpectrum.Pat
