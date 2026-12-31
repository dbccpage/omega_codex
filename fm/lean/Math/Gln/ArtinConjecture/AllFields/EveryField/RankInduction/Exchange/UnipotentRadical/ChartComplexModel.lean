import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.GradedMapPatching
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
open CategoryTheory Sh _root_.ArtinAllFields.Cx CochainComplex.HomComplex
variable {p N : ℕ} [Fact p.Prime] {A K : Type} [CommRing A] [Field K] [NumberField K] {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A)
  (P : (∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) ⥤ ArtinAllFields.OperatorCalculus.Cx A) {𝒪 : Type 1}

@[reducible] def patched (Φ : ∀ i : StageIndex₂, RepCochainComplex (R i.1) (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) : Tower N K R ⥤ ArtinAllFields.OperatorCalculus.Cx A where
  obj V := P.obj fun i => (Φ i).obj (V i)
  map f := P.map fun i => (Φ i).map (f i)
  map_id := (Functor.pi Φ ⋙ P).map_id
  map_comp := (Functor.pi Φ ⋙ P).map_comp

inductive Model (Φ : ∀ i : StageIndex₂, RepCochainComplex (R i.1) (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) (O : 𝒪 → ∀ i, Φ i ⟶ Φ i) :
    ∀ C : Tower N K R ⥤ ArtinAllFields.OperatorCalculus.Cx A, (𝒪 → ∀ V, C.obj V ⟶ C.obj V) → Prop
  | mk : Model Φ O (patched P Φ) fun T V => P.map fun i => (O T i).app (V i)

theorem Model.of (Z : ∀ i : StageIndex₂, RepCochainComplex (R i.1) (GA K N) ⥤ RepCochainComplex (R i.1) (GA K N)) (Θ : ∀ i : StageIndex₂, RepCochainComplex (R i.1) (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) (O : 𝒪 → ∀ i, Θ i ⟶ Θ i) :
    Model P (fun i => Z i ⋙ Θ i) (fun T i => (Z i).whiskerLeft (O T i)) (Functor.pi Z ⋙ Functor.pi Θ ⋙ P)
      fun T V => (Functor.whiskerRight (NatTrans.pi (O T)) P).app ((Functor.pi Z).obj V) := Model.mk

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} (y : Datum N (StageRingProduct R) S)

theorem model : Model (patchingFunctor x) (stage D y) (stageOp D y) (patchedChartComplex D x y) (opW D x y) :=
  Model.of (patchingFunctor x) (fun i => Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) ⋙ kos)
    (fun i => tot (chains D.X (D.lev S i.2) (idRel N _ (D.lev S i.2)) ⊥)) fun (T : D.Ops N S R) i => totMap ((T i).nat _ _)

def IsTransformUntyped (Φ : ∀ i : StageIndex₂, RepCochainComplex (R i.1) (GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) (V W : Tower N K R) (n : ℕ) {α : Type} (γ : α) : Prop :=
  ∃ (g : ∀ i, Cochain ((Φ i).obj (V i)) ((Φ i).obj (W i)) n) (γ' : _), γ ≍ γ' ∧ (∀ i, IsCapped _ n (g i)) ∧ MatrixEqCochain γ' (patchedCochain x g)

theorem isT_iff {V W n γ} : IsTransform₂ D x y (V := V) (W := W) n γ ↔ IsTransformUntyped x (stage D y) V W n γ := by
  have : ∀ (Φ : ∀ i : StageIndex₂, RepCochainComplex (R i.1) (GA D.K N) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)) γ,
      (∃ g : ∀ i, Cochain ((Φ i).obj (V i)) ((Φ i).obj (W i)) n, (∀ i, IsCapped _ n (g i)) ∧ MatrixEqCochain γ (patchedCochain x g)) ↔ IsTransformUntyped x Φ V W n γ := fun Φ γ =>
    ⟨fun ⟨g, h⟩ => ⟨g, γ, .rfl, h⟩, fun ⟨g, _, e, h⟩ => ⟨g, by rwa [eq_of_heq e]⟩⟩
  exact this (stage D y) γ
end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂
