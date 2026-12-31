import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportDefs
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory HomologicalComplex Sh
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] (V : An.Places p D.K) (y : Datum N (StageRingProduct R) S) (x : StageRingProduct R →+* A)

variable (N) in
abbrev blk : Sh.Blk N N D.K := ⟨V.set, fun _ => 0, by simp⟩

def cx : Sh.Tower N D.K R ⥤ ArtinAllFields.OperatorCalculus.Cx A := D.blkWild y (blk N V) ⋙ D.sharp y ⋙ D.cx S x ⊥

def op (T : D.Ops N S R) : cx V y x ⟶ cx V y x := Functor.whiskerLeft (D.blkWild y (blk N V) ⋙ D.sharp y) (D.op x ⊥ T)

abbrev hmap {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (f : Y ⟶ Y') (d : ℤ) : Y.homology d →ₗ[A] Y'.homology d := (homologyMap f d).hom

variable (N R) in
abbrev LocalModuleFamily := ∀ (i : StageIndex₂) u, LocalMonoidModule N (R i.1) (V.𝒦 u)

variable {V} (M : LocalModuleFamily N R V) (r : V.ι → Fin N → StageRingProduct R)

def ind : Sh.Tower N D.K R := fun i => one.obj (V.ind (M i))
def test : Sh.Tower N D.K R := fun i => V.test (M i) 0 (r · · i)
def incl : ind M ⟶ test M r := fun i => V.incl (M i) 0 (r · · i)

def onInd (d : ℤ) (f : ∀ i, V.ind (M i) ⟶ V.ind (M i)) := hmap ((cx V y x).map (X := ind M) (Y := ind M) fun i => one.map (f i)) d

def OccursAsMatrixCoefficient {ι : Type*} {H : Type} [AddCommGroup H] [Module A H] (𝒵 : Set ι) (θ : ι → A) (a : ι → H →ₗ[A] H) : Prop :=
  ∃ (v : H) (ℓ : H →ₗ[A] A), ∀ T ∈ 𝒵, ℓ (a T v) = θ T

structure IsChr {ι : Type*} [Monoid ι] (𝒵 : Set ι) (θ : ι → A) : Prop where
  one : 1 ∈ 𝒵 ∧ θ 1 = 1
  mul : ∀ T ∈ 𝒵, ∀ T' ∈ 𝒵, T * T' ∈ 𝒵 ∧ θ (T * T') = θ T * θ T'

def Found (𝒵 : Set (D.Ops N S R)) (θ : D.Ops N S R → A) (u : V.ι) (z : Fin N → A) : Prop :=
  ∃ (d : ℤ) (v : ((cx V y x).obj (ind M)).homology d) (φ : _ →ₗ[A] A), (∀ T ∈ 𝒵, φ (hmap ((op V y x T).app _) d v) = θ T) ∧
    ∀ j ≤ N, ∀ h, V.q u ^ (N - j).choose 2 * φ (onInd y x M d (fun i => V.hecke (M i) u (.U N (V.ϖ u) j)) h) = (∏ i with j ≤ i.1, z i) * φ h

end ArtinAllFields.EF.An.Find
