import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices
open CategoryTheory

theorem sc_homologyMap_eq_zero_iff {A : Type} [CommRing A] {S : ShortComplex (ModuleCat.{0} A)} (φ : S ⟶ S) :
    ShortComplex.homologyMap φ = 0 ↔ ∀ v, S.g.hom v = 0 → φ.τ₂.hom v ∈ LinearMap.range S.f.hom := by
  let h := S.moduleCatLeftHomologyData
  let γ := ShortComplex.leftHomologyMapData φ h h
  rw [γ.homologyMap_eq]
  have hi : ∀ z, h.i.hom (γ.φK.hom z) = φ.τ₂.hom (h.i.hom z) := fun z => congrArg (fun t => t.hom z) γ.commi
  have hπ : ∀ z, γ.φH.hom (h.π.hom z) = h.π.hom (γ.φK.hom z) := fun z => congrArg (fun t => t.hom z) γ.commπ
  have key : γ.φH = 0 ↔ ∀ v, S.g.hom v = 0 → φ.τ₂.hom v ∈ LinearMap.range S.f.hom := by
    constructor
    · intro h0 v hv
      have e1 := hπ ⟨v, hv⟩
      rw [h0] at e1
      have e3 : Submodule.mkQ (LinearMap.range S.moduleCatToCycles) (γ.φK.hom ⟨v, hv⟩) = 0 := e1.symm
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 e3
      exact ⟨u, (congrArg (fun t => h.i.hom t) hu).trans (hi ⟨v, hv⟩)⟩
    · intro H
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H z =>
        obtain ⟨u, hu⟩ := H z.1 z.2
        refine (hπ z).trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨u, Subtype.ext (hu.trans (hi z).symm)⟩)
  rw [← key]
  constructor
  · intro e
    have := congrArg (fun t => h.homologyIso.inv ≫ t ≫ h.homologyIso.hom) e
    simpa using this
  · intro e; simp [e]

theorem homologyMap_eq_zero_iff' {A : Type} [CommRing A] (Y : ArtinAllFields.OperatorCalculus.Cx A) (g : Y ⟶ Y) (k i j : ℤ)
    (hi : (ComplexShape.up ℤ).prev k = i) (hj : (ComplexShape.up ℤ).next k = j) :
    HomologicalComplex.homologyMap g k = 0 ↔ ∀ v, (Y.d k j).hom v = 0 → (g.f k).hom v ∈ LinearMap.range (Y.d i k).hom := by
  subst hi hj
  exact sc_homologyMap_eq_zero_iff _

theorem homologyMap_pow {A : Type} [CommRing A] (Y : ArtinAllFields.OperatorCalculus.Cx A) (f : End Y) (k : ℤ) (n : ℕ) :
    (HomologicalComplex.homologyMap f k).hom ^ n = (HomologicalComplex.homologyMap (f ^ n : End Y) k).hom := by
  induction n with
  | zero => simp [End.one_def]; rfl
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, End.mul_def, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]
    rfl

theorem hnil {A : Type} [CommRing A] (Y : ArtinAllFields.OperatorCalculus.Cx A) (f : End Y) (k : ℤ) :
    IsNilpotent (HomologicalComplex.homologyMap f k).hom ↔
      ∃ n : ℕ, ∀ v, (Y.d k (k + 1)).hom v = 0 → ((f ^ n : End Y).f k).hom v ∈ LinearMap.range (Y.d (k - 1) k).hom := by
  refine exists_congr fun n => ?_
  rw [homologyMap_pow, ← homologyMap_eq_zero_iff' Y _ k (k - 1) (k + 1) (CochainComplex.prev ℤ k) (CochainComplex.next ℤ k)]
  constructor
  · intro h0; exact ModuleCat.hom_ext h0
  · intro h0; rw [h0]; rfl


def tensCompF {Q K L : Type} [CommRing Q] [CommRing K] [CommRing L] (g0 : Q →+* K) (ψ : K →+* L) :
    (ArtinAllFields.OperatorCalculus.tens g0).F ⋙ (ArtinAllFields.OperatorCalculus.tens ψ).F ≅ (ArtinAllFields.OperatorCalculus.tens (ψ.comp g0)).F :=
  letI := g0.toAlgebra; letI := ψ.toAlgebra; letI := (ψ.comp g0).toAlgebra
  haveI : IsScalarTower Q K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  NatIso.ofComponents (fun M => (TensorProduct.AlgebraTensorModule.cancelBaseChange Q K L L M).toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    change (TensorProduct.AlgebraTensorModule.cancelBaseChange Q K L L N).toLinearMap ∘ₗ (f.hom.baseChange K).baseChange L =
      (f.hom.baseChange L) ∘ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange Q K L L M).toLinearMap
    apply LinearMap.ext
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul l z =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | tmul k m =>
        simp [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul]
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb])

def tensComp {Q K L : Type} [CommRing Q] [CommRing K] [CommRing L] (g0 : Q →+* K) (ψ : K →+* L) :
    (ArtinAllFields.OperatorCalculus.tens g0).cx ⋙ (ArtinAllFields.OperatorCalculus.tens ψ).cx ≅ (ArtinAllFields.OperatorCalculus.tens (ψ.comp g0)).cx :=
  Functor.mapHomologicalComplexCompIso (tensCompF g0 ψ) _


end ArtinAllFieldsProofs.ComplexesToMatrices
