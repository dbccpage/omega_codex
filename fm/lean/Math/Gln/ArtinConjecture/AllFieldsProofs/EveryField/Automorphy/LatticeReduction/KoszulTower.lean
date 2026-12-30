import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.Statements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexCone
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.S1OffConeP2
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex MonoidalCategory ArtinAllFields.EF

variable {A : Type} [CommRing A] {κ : Type}

abbrev ev {Y : ArtinAllFields.OperatorCalculus.Cx A} (h : κ → (Y ⟶ Y)) : FreeAlgebra A κ →ₐ[A] End Y := FreeAlgebra.lift A h

theorem inter {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (e : Y ⟶ Y') (h : κ → End Y) (h' : κ → End Y')
    (c : ∀ T, h T ≫ e = e ≫ h' T) (x : FreeAlgebra A κ) :
    FreeAlgebra.lift A h x ≫ e = e ≫ FreeAlgebra.lift A h' x := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact ((Linear.smul_comp _ _ _ r (𝟙 Y) e).trans (by simp)).trans (Linear.comp_smul _ _ _ e r (𝟙 Y')).symm
  | grade1 T => simpa using c T
  | mul a b ha hb => simp [End.mul_def, ha, reassoc_of% hb]
  | add a b ha hb =>
    rw [map_add, map_add]
    exact ((Preadditive.add_comp _ _ _ _ _ _).trans (by rw [ha, hb])).trans (Preadditive.comp_add _ _ _ _ _ _).symm

theorem absent_iso {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (e : Y ≅ Y') (h : κ → End Y) (h' : κ → End Y')
    (c : ∀ T, h T ≫ e.hom = e.hom ≫ h' T) {K : Type} [CommRing K] (θ : FreeAlgebra A κ → K)
    (H : ArtinAllFieldsProofs.EfAuto.Absent Y (FreeAlgebra.lift A h) θ) : ArtinAllFieldsProofs.EfAuto.Absent Y' (FreeAlgebra.lift A h') θ := by
  intro n
  obtain ⟨T, hT, h0⟩ := H n
  refine ⟨T, hT, ?_⟩
  rw [← cancel_epi (homologyMap e.hom n), ← homologyMap_comp, ← inter e.hom h h' c T, homologyMap_comp, h0]
  simp

theorem map_smul_one {V W : ArtinAllFields.OperatorCalculus.Cx A} (f : V ⟶ W) (r : A) (h : f ≫ (r • 𝟙 W) = (r • 𝟙 V) ≫ f) :
    r • 𝟙 (mappingCone f) = mappingCone.map f f (r • 𝟙 V) (r • 𝟙 W) h := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [mappingCone.ext_from_iff f (n + 1) n rfl]
  constructor <;> simp [mappingCone.map]

theorem map_add' {V W : ArtinAllFields.OperatorCalculus.Cx A} (f : V ⟶ W) {a a' : V ⟶ V} {b b' : W ⟶ W} (h : f ≫ b = a ≫ f) (h' : f ≫ b' = a' ≫ f)
    (h'' : f ≫ (b + b') = (a + a') ≫ f) :
    mappingCone.map f f a b h + mappingCone.map f f a' b' h' = mappingCone.map f f (a + a') (b + b') h'' := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [mappingCone.ext_from_iff f (n + 1) n rfl]
  constructor <;> simp [mappingCone.map]

theorem map_lift {V W : ArtinAllFields.OperatorCalculus.Cx A} (f : V ⟶ W) (a : κ → End V) (b : κ → End W) (c : ∀ T, f ≫ b T = a T ≫ f)
    (x : FreeAlgebra A κ) :
    ev (fun T => mappingCone.map f f (a T) (b T) (c T)) x =
      mappingCone.map f f (FreeAlgebra.lift A a x) (FreeAlgebra.lift A b x) (inter f a b (fun T => (c T).symm) x).symm := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    simp only [AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one]
    exact map_smul_one f r _
  | grade1 T => simp
  | mul s t hs ht =>
    rw [map_mul, End.mul_def, hs, ht, ← mappingCone.map_comp]
    simp [End.mul_def]
  | add s t hs ht =>
    simp only [map_add, hs, ht]
    exact map_add' f _ _ _

theorem absent_cone {V W : ArtinAllFields.OperatorCalculus.Cx A} (f : V ⟶ W) (a : κ → End V) (b : κ → End W) (c : ∀ T, f ≫ b T = a T ≫ f)
    {K : Type} [CommRing K] [IsDomain K] (θ : FreeAlgebra A κ →* K)
    (Ha : ArtinAllFieldsProofs.EfAuto.Absent V (FreeAlgebra.lift A a) θ) (Hb : ArtinAllFieldsProofs.EfAuto.Absent W (FreeAlgebra.lift A b) θ) :
    ArtinAllFieldsProofs.EfAuto.Absent (mappingCone f)
      (ev (fun T => mappingCone.map f f (a T) (b T) (c T))) θ := by
  intro n
  obtain ⟨t, ht, ht0⟩ := Ha (n + 1)
  obtain ⟨s, hs, hs0⟩ := Hb n
  refine ⟨s * t, by simpa using mul_ne_zero hs ht, ?_⟩
  rw [map_mul, End.mul_def, homologyMap_comp, map_lift f a b c, map_lift f a b c]
  have ex := (HomotopyCategory.homologyFunctor (ModuleCat.{0} A) (ComplexShape.up ℤ) n).map_distinguished_exact _
    (Pretriangulated.rot_of_distTriang _ (HomotopyCategory.mappingCone_triangleh_distinguished f))
  let e := HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} A) (ComplexShape.up ℤ) n
  let δ : mappingCone f ⟶ (CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).obj V := (mappingCone.triangle f).mor₃
  have ex' : (ShortComplex.mk (homologyMap (mappingCone.inr f) n) (homologyMap δ n)
      (by rw [← homologyMap_comp, show mappingCone.inr f ≫ δ = 0 from mappingCone.inr_triangleδ f, homologyMap_zero])).Exact := by
    refine ShortComplex.exact_of_iso (ShortComplex.isoMk (e.app W) (e.app (mappingCone f))
      ((HomotopyCategory.homologyFunctor (ModuleCat.{0} A) (ComplexShape.up ℤ) n).mapIso
        (((HomotopyCategory.quotient (ModuleCat.{0} A) (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).app V).symm ≪≫
        e.app ((CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).obj V)) ?_ ?_) ex
    · exact (e.hom.naturality (mappingCone.inr f)).symm
    · show _ = (HomotopyCategory.homologyFunctor (ModuleCat.{0} A) (ComplexShape.up ℤ) n).map
        ((HomotopyCategory.quotient (ModuleCat.{0} A) (ComplexShape.up ℤ)).map δ ≫
          ((HomotopyCategory.quotient (ModuleCat.{0} A) (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).hom.app V) ≫
        ((HomotopyCategory.homologyFunctor (ModuleCat.{0} A) (ComplexShape.up ℤ) n).map
          (((HomotopyCategory.quotient (ModuleCat.{0} A) (ComplexShape.up ℤ)).commShiftIso (1 : ℤ)).inv.app V) ≫ e.hom.app _)
      rw [← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id_app]
      erw [Category.comp_id]
      exact (e.hom.naturality δ).symm
  have d : δ ≫ (CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).map (FreeAlgebra.lift A a t) =
      mappingCone.map f f (FreeAlgebra.lift A a t) (FreeAlgebra.lift A b t) (inter f a b (fun T => (c T).symm) t).symm ≫
        δ :=
    (mappingCone.triangleMap f f (FreeAlgebra.lift A a t) (FreeAlgebra.lift A b t) (inter f a b (fun T => (c T).symm) t).symm).comm₃
  have z : homologyMap ((CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).map (FreeAlgebra.lift A a t)) n = 0 := by
    have := (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{0} A) 1 n (n + 1) (by omega)).hom.naturality (FreeAlgebra.lift A a t)
    simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map, ht0] at this
    refine (cancel_mono ((CochainComplex.ShiftSequence.shiftIso (ModuleCat.{0} A) 1 n (n + 1) (by omega)).app V).hom).1 ?_
    exact (this.trans comp_zero).trans zero_comp.symm
  ext v
  have z1 : homologyMap (mappingCone.map f f (FreeAlgebra.lift A a t) (FreeAlgebra.lift A b t)
      (inter f a b (fun T => (c T).symm) t).symm) n ≫ homologyMap δ n = 0 := by
    rw [← homologyMap_comp, ← d, homologyMap_comp, z, comp_zero]
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex' _ (congrArg (fun g => g.hom v) z1)
  have z2 : homologyMap (mappingCone.inr f) n ≫ homologyMap (mappingCone.map f f (FreeAlgebra.lift A a s) (FreeAlgebra.lift A b s)
      (inter f a b (fun T => (c T).symm) s).symm) n = 0 := by
    rw [← homologyMap_comp]
    simp [mappingCone.map, homologyMap_comp, hs0]
  refine (congrArg (fun g => (homologyMap (mappingCone.map f f (FreeAlgebra.lift A a s) (FreeAlgebra.lift A b s)
    (inter f a b (fun T => (c T).symm) s).symm) n).hom g) hw).symm.trans ?_
  simpa using congrArg (fun g => g.hom w) z2

theorem absent_cones {ι : Type} {K : Type} [CommRing K] [IsDomain K] (θ : FreeAlgebra A κ →* K) (l : List ι)
    (Z : Sh.Kos ι (ModuleCat.{0} A)) (φ : κ → (Z ⟶ Z))
    (H : ArtinAllFieldsProofs.EfAuto.Absent Z.C (ev fun T => (φ T).1) θ) :
    ArtinAllFieldsProofs.EfAuto.Absent ((Sh.Kos.cones l).obj Z).C
      (ev fun T => ((Sh.Kos.cones l).map (φ T)).1) θ := by
  induction l with
  | nil => exact H
  | cons k l ih =>
    exact absent_cone (((Sh.Kos.cones l).obj Z).U k) _ _ (fun T => ((Sh.Kos.cones l).map (φ T)).2 k) θ ih ih

theorem absent_onKos {I ι : Type} {κ' : Type 1} {𝒞 : I → Type 1} [∀ i, Category.{0} (𝒞 i)] [∀ i, Preadditive (𝒞 i)]
    [∀ i, HasBinaryBiproducts (𝒞 i)] {P : (∀ i, CochainComplex (𝒞 i) ℤ) ⥤ ArtinAllFields.OperatorCalculus.Cx A} {τ : κ' → (P ⟶ P)}
    (C : Sh.Tot.Cones P τ) (r : κ → κ') (l : List ι) (Z : ∀ i, Sh.Kos ι (𝒞 i))
    {L : Type} [CommRing L] [IsDomain L] (θ : FreeAlgebra A κ →* L)
    (H : ArtinAllFieldsProofs.EfAuto.Absent (P.obj fun i => (Z i).C) (ev fun t => (τ (r t)).app _) θ) :
    ArtinAllFieldsProofs.EfAuto.Absent (P.obj fun i => ((Sh.Kos.cones l).obj (Z i)).C) (ev fun t => (τ (r t)).app _) θ := by
  obtain ⟨e, he, -⟩ := C.kos (ι := ι) l
  have step := absent_cones θ l (Sh.Tot.onKos P Z) (fun t => Sh.Tot.kosOp (τ (r t)) Z) H
  let g := e Z
  exact absent_iso (⟨g.inv.1, g.hom.1, congrArg Subtype.val g.inv_hom_id, congrArg Subtype.val g.hom_inv_id⟩) _ _
    (fun t => congrArg Subtype.val ((CommSq.mk (he Z (r t))).vert_inv).w) θ step

section patch
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {K : Type} [Field K] [NumberField K] {R : ℕ → Type} [∀ j, CommRing (R j)]
  (X : ArtinAllFields.Cx.Side p K) (S : ℕ → Set (ArtinAllFields.Cx.Pl K)) (x : Sh.StageRingProduct R →+* A)
  (𝔅 : ∀ i : Sh.StageIndex₂, Set (ArtinAllFields.Cx.GA K N × ArtinAllFields.Cx.GA K N × R i.1)) (𝒜 : ℕ → Set (ArtinAllFields.Cx.Pos K))
  (T : κ → ∀ i : Sh.StageIndex₂, Sh.Oper N (R i.1) X (S i.2))

abbrev opP (Y : ∀ i : Sh.StageIndex₂, Sh.RepCochainComplex (R i.1) (ArtinAllFields.Cx.GA K N)) : κ → ((Sh.patch X S x 𝔅 𝒜).obj Y ⟶ (Sh.patch X S x 𝔅 𝒜).obj Y) :=
  fun t => (Sh.patchOp X S x 𝔅 𝒜 (T t)).app Y

set_option maxHeartbeats 800000 in
theorem absent_kos {ι : Type} {_ : Fintype ι}
    (F : ∀ i : Sh.StageIndex₂, Rep.{0} (R i.1) (ArtinAllFields.Cx.GA K N) ⥤ Rep.{0} (R i.1) (ArtinAllFields.Cx.GA K N)) [∀ i, (F i).Additive]
    (M : ∀ i : Sh.StageIndex₂, Rep.{0} (R i.1) (ArtinAllFields.Cx.GA K N)) (U : ∀ i, ι → (Sh.one.obj (M i) ⟶ Sh.one.obj (M i)))
    [IsDomain A] (θ : FreeAlgebra A κ →ₐ[A] A)
    (H : ArtinAllFieldsProofs.EfAuto.Absent ((Sh.patch X S x 𝔅 𝒜).obj fun i => Sh.one.obj ((F i).obj (M i)))
      (ev (opP X S x 𝔅 𝒜 T _)) θ) :
    ArtinAllFieldsProofs.EfAuto.Absent ((Sh.patch X S x 𝔅 𝒜).obj fun i => (Sh.onComplexes (F i)).obj (Sh.kos.obj (Sh.Kos.of (Sh.one.obj (M i)) (U i))))
      (ev (opP X S x 𝔅 𝒜 T _)) θ := by
  let Φ : ∀ i : Sh.StageIndex₂, Rep.{0} (R i.1) (ArtinAllFields.Cx.GA K N) ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1) := fun i => F i ⋙ Sh.chains X (S i.2) (𝔅 i) (𝒜 i.2)
  let τ : ULift.{1} κ → ∀ i, Φ i ⟶ Φ i := fun t i => Functor.whiskerLeft (F i) ((T t.down i).nat _ _)
  let Z := fun i => Sh.Kos.of (Sh.one.obj (M i)) (U i)
  have base := absent_iso ((Sh.patch X S x 𝔅 𝒜).mapIso (Pi.isoMk fun i => ((HomologicalComplex.singleMapHomologicalComplex (F i) (ComplexShape.up ℤ) 0).app (M i)).symm))
    _ (opP X S x 𝔅 𝒜 T fun i => (Sh.onComplexes (F i)).obj (Sh.one.obj (M i))) (fun t => ((Sh.patchOp X S x 𝔅 𝒜 (T t)).naturality _).symm) (θ : FreeAlgebra A κ →* A) H
  exact absent_onKos (Sh.Tot.cones x Φ τ) ULift.up Finset.univ.toList Z (θ : FreeAlgebra A κ →* A) base

theorem absent_test {ι : Type} (fι : Fintype ι) (B M : ∀ i : Sh.StageIndex₂, Rep.{0} (R i.1) (ArtinAllFields.Cx.GA K N))
    (o : ∀ i, ι → (M i ⟶ M i)) [IsDomain A] (θ : κ → A)
    (H : ArtinAllFieldsProofs.EfAuto.Absent ((Sh.patch X S x 𝔅 𝒜).obj fun i => Sh.one.obj (B i ⊗ M i))
      (ev fun t => (Sh.patchOp X S x 𝔅 𝒜 (T t)).app fun i => Sh.one.obj (B i ⊗ M i)) (FreeAlgebra.lift A θ)) :
    ArtinAllFieldsProofs.EfAuto.Absent ((Sh.patch X S x 𝔅 𝒜).obj fun i => (Sh.onComplexes (tensorLeft (B i))).obj
        ((@Sh.kos _ _ _ _ _ fι).obj (Sh.Kos.of (Sh.one.obj (M i)) fun a => Sh.one.map (o i a))))
      (ev fun t => (Sh.patchOp X S x 𝔅 𝒜 (T t)).app fun i => (Sh.onComplexes (tensorLeft (B i))).obj
        ((@Sh.kos _ _ _ _ _ fι).obj (Sh.Kos.of (Sh.one.obj (M i)) fun a => Sh.one.map (o i a)))) (FreeAlgebra.lift A θ) :=
  absent_kos X S x 𝔅 𝒜 T (fun i => tensorLeft (B i)) M (fun i a => Sh.one.map (o i a)) (FreeAlgebra.lift A θ) H

end patch
end ArtinAllFieldsProofs.EfAuto.S1OffConeP2

namespace ArtinAllFieldsProofs.EfAuto.fa

set_option maxHeartbeats 200000 in
theorem S1OffCone_holds : ArtinAllFieldsProofs.EfAuto.AlgebraicModule.S1OffCone := by
  intro p _ D 𝔫 V S δ ρ L 𝒱' V' jB aa H
  unfold ArtinAllFieldsProofs.EfAuto.AlgebraicModule.IsAbsentAtWildLevel ArtinAllFieldsProofs.EfAuto.AlgebraicModule.TwTest ArtinAllFieldsProofs.EfAuto.AlgebraicModule.heckeW ArtinAllFieldsProofs.EfAuto.AlgebraicModule.wildPatchedComplex at *
  unfold ArtinAllFieldsProofs.EfAuto.AlgebraicModule.TwInd at *
  unfold ArtinAllFields.EF.An.Places.test ArtinAllFields.EF.An.Places.ops
  have key := ArtinAllFieldsProofs.EfAuto.S1OffConeP2.absent_test 𝔫.X (fun _ => ArtinAllFields.Cx.wild p 𝔫.K) (L.f.comp (ArtinAllFields.EF.Sh.lim L.B)) (fun i => ArtinAllFields.EF.Sh.idRel D.N (ArtinAllFields.EF.Sh.TruncatedStageRing L.B i.1) (ArtinAllFields.Cx.wild p 𝔫.K)) ⊥
    (fun (k : ArtinAllFieldsProofs.EfAuto.FixedTameHeckeIndex S) (_ : ArtinAllFields.EF.Sh.StageIndex₂) => ArtinAllFields.EF.Sh.Oper.hecke 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (ArtinAllFields.EF.Sh.FieldType₂.under 𝔫.fld k.1.1) k.2)
    inferInstance (fun i => V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (ArtinAllFields.EF.Sh.TruncatedStageRing L.B i.1)).comp (L.j u)))
    (fun i => V'.ind (V'.alg V.𝒱 (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.kOff 𝔫 V V') fun u => (algebraMap L.B (ArtinAllFields.EF.Sh.TruncatedStageRing L.B i.1)).comp (jB u)))
    (fun i a => V'.op (V'.alg V.𝒱 (ArtinAllFieldsProofs.EfAuto.AlgebraicModule.kOff 𝔫 V V') fun u => (algebraMap L.B (ArtinAllFields.EF.Sh.TruncatedStageRing L.B i.1)).comp (jB u)) 0 (V'.ordRoots V.𝒱 (aa i)) a)
    (ArtinAllFieldsProofs.EfAuto.θx S ρ)
  convert key ?_ using 1
  convert H using 1

end ArtinAllFieldsProofs.EfAuto.fa
