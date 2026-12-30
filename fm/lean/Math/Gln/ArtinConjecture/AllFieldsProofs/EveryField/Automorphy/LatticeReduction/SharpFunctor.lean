import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.AbsenceUnderCones
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.fa
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory
open ArtinSoluble ArtinSoluble.L
open ArtinAllFieldsProofs.EfAuto.AlgebraicModule ArtinAllFieldsProofs.EfAuto.S1SharpP

theorem S1Sharp_holds : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.S1Sharp := by
  intro p _ D 𝔫 S R _ x y Tw ρ h
  let Φ : ∀ i : Sh.StageIndex₂, Rep.{0} (R i.1) (ArtinAllFields.Cx.GA 𝔫.K D.N) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1) := fun i =>
    Sh.chains 𝔫.X (𝔫.lev S i.2) (Sh.idRel D.N (R i.1) (𝔫.lev S i.2)) ((⊥ : ℕ → Set (ArtinAllFields.Cx.Pos 𝔫.K)) i.2)
  let τ₀ : ULift.{1} (FixedTameHeckeIndex S) → ∀ i : Sh.StageIndex₂, Φ i ⟶ Φ i :=
    fun k i => (𝔫.hecke D.N S R (D.K.prime (Place.ofQ p k.down.1.1)) k.down.2 i).nat _ _
  have c := Sh.Tot.cones x Φ τ₀
  let l : List (Sh.Tame S × Fin D.N) := Finset.univ.toList
  obtain ⟨e, he, -⟩ := c.kos l
  let Z : ∀ i : Sh.StageIndex₂, Sh.Kos (Sh.Tame S × Fin D.N) (Rep.{0} (R i.1) (ArtinAllFields.Cx.GA 𝔫.K D.N)) := fun i =>
    (Sh.Kos.ofNat (𝔫.symAt y i) (𝔫.symAt_comm y i) (fun a => y.s a.1 a.2 i)).obj (Tw i)
  let P := (Functor.pi fun i => Sh.tot (Φ i)) ⋙ Sh.patchingFunctor x
  let τ : ULift.{1} (FixedTameHeckeIndex S) → (P ⟶ P) := fun k => Functor.whiskerRight (NatTrans.pi fun i => Sh.totMap (τ₀ k i)) (Sh.patchingFunctor x)
  let Z' := Sh.Tot.onKos P Z
  let g : FixedTameHeckeIndex S → (Z' ⟶ Z') := fun k => Sh.Tot.kosOp (τ ⟨k⟩) Z

  have h0 : ArtinAllFieldsProofs.EfAuto.Absent Z'.C (FreeAlgebra.lift (PadicAlgCl p) (ops g))
      (FreeAlgebra.lift (PadicAlgCl p) (θx S ρ)) := h
  have h1 := absent_cones (FreeAlgebra.lift (PadicAlgCl p) (θx S ρ)) (fun T T' => map_mul _ T T') l Z' g h0
  let E : (Sh.Tot.onKos P fun i => (Sh.Kos.cones l).obj (Z i)).C ≅ ((Sh.Kos.cones l).obj Z').C :=
    { hom := (e Z).hom.1, inv := (e Z).inv.1,
      hom_inv_id := congrArg Subtype.val (e Z).hom_inv_id, inv_hom_id := congrArg Subtype.val (e Z).inv_hom_id }
  have h2 := absent_iso E (FreeAlgebra.lift (PadicAlgCl p) (ops fun k => Sh.Tot.kosOp (τ ⟨k⟩) fun i => (Sh.Kos.cones l).obj (Z i))) _ _
    (fun T => lift_comm E.hom _ _ (fun k => by
      erw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact congrArg Subtype.val (he Z ⟨k⟩)) T) h1
  exact h2

end ArtinAllFieldsProofs.EfAuto.fa
