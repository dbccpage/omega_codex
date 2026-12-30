import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GaloisDescent

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MainClauses.AbelianCuspForms

theorem ext_of_sections {κ : Type} [Field κ] [IsAlgClosed κ] {X Y Z : Scheme.{0}} (a : X ⟶ Spec (.of κ)) [LocallyOfFiniteType a] [IsReduced X]
    (i : Y ⟶ Z) [IsSeparated i] (f g : X ⟶ Y) (hi : f ≫ i = g ≫ i) (h : ∀ p : Spec (.of κ) ⟶ X, p ≫ a = 𝟙 _ → p ≫ f = p ≫ g) : f = g := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace a
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints X) ?_ (fun x hx => ?_) hi
  · rw [dense_iff_closure_eq]
    exact closure_closedPoints
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase a x hx).hom)]
    exact ((Category.assoc _ _ _).symm.trans (h _ (pointOfClosedPoint_comp a x hx))).trans (Category.assoc _ _ _)

theorem descend_ext (K κ : Type) [Field K] [Field κ] [Algebra K κ] [IsAlgClosed κ] (A : AbelianVariety K) (Y : Scheme.{0}) [Y.IsSeparated]
    (φ ψ : A.X.left ⟶ Y) (h : ∀ y : specOver K κ ⟶ A.X, y.left ≫ φ = y.left ≫ ψ) : φ = ψ := by
  obtain ⟨B, pr, hB, -⟩ := base_change.1 K κ (algebraMap K κ) A.X
  have := (conjugate K κ A B pr hB).1
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  rw [← cancel_epi pr]
  refine ext_of_sections B.X.hom (terminal.from Y) _ _ (terminal.hom_ext _ _) fun p hp => ?_
  have := h (Over.homMk (p ≫ pr) (by
    change (p ≫ pr) ≫ A.X.hom = Spec.map _
    rw [Category.assoc, hB.isPullback.w, reassoc_of% hp]))
  exact ((Category.assoc _ _ _).symm.trans this).trans (Category.assoc _ _ _)

theorem descend_fixed {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] {A B : AbelianVariety K} {A' B' : AbelianVariety L}
    {pr : A'.X.left ⟶ A.X.left} {qr : B'.X.left ⟶ B.X.left} (hA : IsBaseChange (algebraMap K L) A.X A'.X pr)
    (hB : IsBaseChange (algebraMap K L) B.X B'.X qr) (φ' : A'.X ⟶ B'.X) [IsMonHom φ'] (hσ : ∀ σ, FixedBy pr qr φ' σ) :
    ∃ φ : A.X ⟶ B.X, IsMonHom φ ∧ φ'.left ≫ qr = pr ≫ φ.left := by
  obtain ⟨φ₀, h₁, h₂⟩ := HomomorphismGaloisDescent.descend hA.isPullback B.X.hom (φ'.left ≫ qr)
    (by rw [Category.assoc, hB.isPullback.w, Over.w_assoc, hA.isPullback.w]) (fun σ s => hσ σ s)
  let φ : A.X ⟶ B.X := Over.homMk φ₀ h₂
  refine ⟨φ, isMonHom_of_mul φ fun T x y => Over.OverMorphism.ext ?_, h₁.symm⟩
  let T' : Over (Spec (.of L)) := Over.mk (pullback.snd T.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  let u : T'.left ⟶ T.left := pullback.fst _ _
  have hu : u ≫ T.hom = T'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := pullback.condition
  have : Flat u := inferInstanceAs (Flat (pullback.fst _ _))
  have : Surjective u := inferInstanceAs (Surjective (pullback.fst _ _))
  have : Epi u := Flat.epi_of_flat_of_surjective u
  obtain ⟨x', hx⟩ := hA.exists_up T' (u ≫ x.left) (by rw [Category.assoc, Over.w, hu])
  obtain ⟨y', hy⟩ := hA.exists_up T' (u ≫ y.left) (by rw [Category.assoc, Over.w, hu])
  have e : ∀ (z : T ⟶ A.X) (z' : T' ⟶ A'.X), u ≫ z.left = z'.left ≫ pr → u ≫ (z ≫ φ).left = (z' ≫ φ').left ≫ qr := fun z z' hz => by
    change u ≫ z.left ≫ φ₀ = (z'.left ≫ φ'.left) ≫ qr
    rw [reassoc_of% hz, h₁, Category.assoc]
  rw [← cancel_epi u, e _ _ (hA.mul_left T' T u hu x' y' x y hx.symm hy.symm),
    hB.mul_left T' T u hu _ _ _ _ (e x x' hx.symm) (e y y' hy.symm), MonObj.mul_comp]

theorem descend_hom (K κ : Type) [Field K] [CharZero K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] (A B : AbelianVariety K) (A' B' : AbelianVariety κ)
    (pr : A'.X.left ⟶ A.X.left) (qr : B'.X.left ⟶ B.X.left) (φ' : A'.X ⟶ B'.X) (hA : IsBaseChange (algebraMap K κ) A.X A'.X pr)
    (hB : IsBaseChange (algebraMap K κ) B.X B'.X qr) (hφ' : IsMonHom φ')
    (h : ∀ (σ : Gal(κ/K)) (y y' : A'.Pt), y'.left ≫ pr = spec (σ : κ →+* κ) ≫ y.left ≫ pr →
      y'.left ≫ φ'.left ≫ qr = spec (σ : κ →+* κ) ≫ y.left ≫ φ'.left ≫ qr) : ∃ φ : A.X ⟶ B.X, IsMonHom φ ∧ φ'.left ≫ qr = pr ≫ φ.left := by
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have : IsIntegral A'.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A'.X.hom
  have inv : ∀ σ : Gal(κ/K), spec (σ.symm : κ →+* κ) ≫ spec (σ : κ →+* κ) = 𝟙 _ := fun σ => by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    exact σ.symm_apply_apply x
  have one : spec (algebraMap κ κ) = 𝟙 _ := Spec.map_id _
  have hp : φ'.left ≫ qr ≫ B.X.hom = pr ≫ A.X.hom := by rw [hB.isPullback.w, Over.w_assoc, hA.isPullback.w]
  refine descend_fixed hA hB φ' fun σ s hs hs' => ext_of_sections A'.X.hom B.X.hom _ _ ?_ fun p hp => ?_
  · rw [Category.assoc, Category.assoc, hp, reassoc_of% hs]
  · have e : (spec (σ.symm : κ →+* κ) ≫ p ≫ s) ≫ φ'.left ≫ qr = spec (σ.symm : κ →+* κ) ≫ p ≫ φ'.left ≫ qr :=
      h σ.symm (Over.homMk p (hp.trans one.symm)) (Over.homMk (spec (σ.symm : κ →+* κ) ≫ p ≫ s) (by
        change (spec (σ.symm : κ →+* κ) ≫ p ≫ s) ≫ A'.X.hom = spec (algebraMap κ κ)
        rw [Category.assoc, Category.assoc, hs', reassoc_of% hp, inv, one])) (by
        change (spec (σ.symm : κ →+* κ) ≫ p ≫ s) ≫ pr = spec (σ.symm : κ →+* κ) ≫ p ≫ pr
        rw [Category.assoc, Category.assoc, hs])
    have i := inv σ.symm
    have e' := congrArg (spec (σ.symm.symm : κ →+* κ) ≫ ·) e
    simp only [Category.assoc] at e'
    rwa [reassoc_of% i, reassoc_of% i] at e'

theorem descend (h : ∀ (K κ : Type) [Field K] [CharZero K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] (B : AbelianVariety κ) (T : Finset κ),
    ∃ (L : IntermediateField K κ) (A : AbelianVariety L) (pr : B.X.left ⟶ A.X.left), FiniteDimensional K L ∧ IsGalois K L ∧ ↑T ⊆ (L : Set κ) ∧
      IsBaseChange (algebraMap L κ) A.X B.X pr) : StDescend :=
  ⟨descend_ext, descend_hom, h⟩

end SectionsAndComplements.Jac
