import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace ArrowTensorData
variable {Λ : Type} [Field Λ] {E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X} (d : TS (psD Λ) E)
  (s : TensorShiftSystem (pcD (Λ := Λ)) d) (hb : Bil Λ E)
variable {X Y Z : SmallScheme₂}

abbrev tensorObj₂ (E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X) (K K' : D Λ X) : D Λ X := ((E X).obj K).obj K'

def tensorArrowHom {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y}
    (a : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) (b : (derivedEtalePullback Λ f).obj L' ⟶ K') :
    (derivedEtalePullback Λ f).obj (tensorObj₂ E L L') ⟶ (tensorObj₂ E K K')⟦n⟧ :=
  (d.μ f L L').hom ≫ ((E X).map a).app _ ≫ ((E X).obj _).map b ≫ ((s.cs K').commShiftIso n).hom.app K

def h0 {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (b : DerivedArrowOver f 0 K L) : (derivedEtalePullback Λ f).obj L ⟶ K :=
  b.hom ≫ (shiftFunctorZero (D Λ X) ℤ).hom.app K

def tensorArrow {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y} (a : DerivedArrowOver f n K L) (b : DerivedArrowOver f 0 K' L') :
    DerivedArrowOver f n (tensorObj₂ E K K') (tensorObj₂ E L L') :=
  DerivedArrowOver.mk (tensorArrowHom d s a.hom (h0 b))

include hb in
theorem tensorArrowHom_add_left {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y}
    (a a' : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) (b : (derivedEtalePullback Λ f).obj L' ⟶ K') :
    tensorArrowHom d s (a + a') b = tensorArrowHom d s a b + tensorArrowHom d s a' b := by
  have := hb.a₀ X
  simp only [tensorArrowHom, Functor.map_add, NatTrans.app_add, Preadditive.add_comp, Preadditive.comp_add]

include hb in
theorem tensorArrowHom_add_right {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y}
    (a : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) (b b' : (derivedEtalePullback Λ f).obj L' ⟶ K') :
    tensorArrowHom d s a (b + b') = tensorArrowHom d s a b + tensorArrowHom d s a b' := by
  have := hb.a₂ X (K⟦n⟧)
  simp only [tensorArrowHom, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

include hb in
theorem tensorArrowHom_smul_left {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y}
    (r : Λ) (a : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) (b : (derivedEtalePullback Λ f).obj L' ⟶ K') :
    tensorArrowHom d s (r • a) b = r • tensorArrowHom d s a b := by
  have := hb.l₁ X ((derivedEtalePullback Λ f).obj L')
  have e : ((E X).map (r • a)).app ((derivedEtalePullback Λ f).obj L') = r • ((E X).map a).app _ :=
    ((E X).flip.obj ((derivedEtalePullback Λ f).obj L')).map_smul r a
  simp only [tensorArrowHom, e, Linear.smul_comp, Linear.comp_smul]

include hb in
theorem tensorArrowHom_smul_right {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y}
    (r : Λ) (a : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) (b : (derivedEtalePullback Λ f).obj L' ⟶ K') :
    tensorArrowHom d s a (r • b) = r • tensorArrowHom d s a b := by
  have := hb.l₂ X (K⟦n⟧)
  simp only [tensorArrowHom, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

def tn (f : X ⟶ Y) (n : ℤ) (K K' : D Λ X) (L L' : D Λ Y) :
    DerivedArrowOver f n K L →ₗ[Λ] DerivedArrowOver f 0 K' L' →ₗ[Λ] DerivedArrowOver f n (tensorObj₂ E K K') (tensorObj₂ E L L') :=
  LinearMap.mk₂ Λ (tensorArrow d s)
    (fun a a' b => tensorArrowHom_add_left d s hb a.hom a'.hom (h0 b))
    (fun r a b => tensorArrowHom_smul_left d s hb r a.hom (h0 b))
    (fun a b b' => by
      show tensorArrowHom d s a.hom (h0 (b + b')) = _
      rw [show h0 (b + b') = h0 b + h0 b' from Preadditive.add_comp _ _ _ _ _ _]
      exact tensorArrowHom_add_right d s hb a.hom (h0 b) (h0 b'))
    (fun r a b => by
      show tensorArrowHom d s a.hom (h0 (r • b)) = _
      rw [show h0 (r • b) = r • h0 b from Linear.smul_comp _ _ _ _ _ _]
      exact tensorArrowHom_smul_right d s hb r a.hom (h0 b))

def tensorSymmetryArrow (K K' : D Λ X) : DerivedArrowOver (𝟙 X) 0 (tensorObj₂ E K K') (tensorObj₂ E K' K) := DerivedArrowOver.ofD₀ (d.β K' K)

def un (K : D Λ X) : DerivedArrowOver (𝟙 X) 0 K (tensorObj₂ E K (done Λ X)) := DerivedArrowOver.ofD₀ (d.ρ K).hom

end ArrowTensorData
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace ArrowTensorDegreeZero
open ArrowTensorData
variable {Λ : Type} [Field Λ] {E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X} (d : TS (psD Λ) E)
  (s : TensorShiftSystem (pcD (Λ := Λ)) d)
variable {X Y Z : SmallScheme₂}

theorem tensorArrow_hom {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y} (a : DerivedArrowOver f n K L) (b : DerivedArrowOver f 0 K' L') :
    (tensorArrow d s a b).hom = tensorArrowHom d s a.hom (h0 b) := rfl

theorem isCartesianOfDegree_tensorArrow {f : X ⟶ Y} {n : ℤ} {K K' : D Λ X} {L L' : D Λ Y} (a : DerivedArrowOver f n K L) (b : DerivedArrowOver f 0 K' L')
    (ha : a.IsCartesianOfDegree) (hb : b.IsCartesianOfDegree) : (tensorArrow d s a b).IsCartesianOfDegree := by
  unfold DerivedArrowOver.IsCartesianOfDegree at *
  rw [tensorArrow_hom]
  have : IsIso a.hom := ha
  have : IsIso (h0 b) := by unfold h0; have : IsIso b.hom := hb; infer_instance
  unfold tensorArrowHom; infer_instance

theorem unitor_isCartesian (K : D Λ X) : (un d K).IsCartesianOfDegree := (DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance

theorem swapArrow_comp_swapArrow (K K' : D Λ X) : (tensorSymmetryArrow d K K').comp (tensorSymmetryArrow d K' K) (𝟙 X) 0 = DerivedArrowOver.id _ := by
  unfold tensorSymmetryArrow DerivedArrowOver.id DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp _ _ (add_zero 0), ShiftedHom.mk₀_comp_mk₀, d.β_β]


theorem tensorArrow_id (K K' : D Λ X) : tensorArrow d s (DerivedArrowOver.id K) (DerivedArrowOver.id K') = DerivedArrowOver.id (tensorObj₂ E K K') := by
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [tensorArrow_hom]
  simp only [tensorArrowHom, h0, DerivedArrowOver.id, DerivedArrowOver.ofD_degreeZero_hom, Category.comp_id, ShiftedHom.mk₀, shiftFunctorZero',
    Functor.commShiftIso_zero, Functor.CommShift.isoZero_hom_app, Iso.trans_inv, eqToIso_refl,
    Iso.refl_inv, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app, Functor.map_comp, NatTrans.comp_app, Functor.map_id, NatTrans.id_app, Category.id_comp,
    Functor.flip_obj_map]
  rw [← NatTrans.naturality_assoc]
  simp only [Functor.id_obj, Functor.map_id, Category.id_comp, Category.comp_id]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  erw [Category.id_comp]
  erw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, NatTrans.id_app]
  erw [Category.id_comp]
  have h := congrArg (· ≫ (shiftFunctorZero (D Λ X) ℤ).inv.app (tensorObj₂ E K K')) (d.μ_id K K')
  simp only [Category.assoc] at h
  exact h


theorem tensorArrowHom_shift_zero {f : X ⟶ Y} {K K' : D Λ X} {L L' : D Λ Y} (a : (derivedEtalePullback Λ f).obj L ⟶ K) (b : (derivedEtalePullback Λ f).obj L' ⟶ K') :
    tensorArrowHom d s (a ≫ (shiftFunctorZero (D Λ X) ℤ).inv.app K) b =
      ((d.μ f L L').hom ≫ ((E X).map a).app _ ≫ ((E X).obj K).map b) ≫
        (shiftFunctorZero (D Λ X) ℤ).inv.app (tensorObj₂ E K K') := by
  simp only [tensorArrowHom, Functor.commShiftIso_zero, Functor.CommShift.isoZero_hom_app, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, Functor.flip_obj_map]
  rw [← NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

theorem hom_zero {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (a : DerivedArrowOver f 0 K L) :
    a.hom = h0 a ≫ (shiftFunctorZero (D Λ X) ℤ).inv.app K := by
  simp [h0]

theorem tensorArrow_hom_degree_zero {f : X ⟶ Y} {K K' : D Λ X} {L L' : D Λ Y} (a : DerivedArrowOver f 0 K L) (b : DerivedArrowOver f 0 K' L') :
    (tensorArrow d s a b).hom = ((d.μ f L L').hom ≫ ((E X).map (h0 a)).app _ ≫ ((E X).obj K).map (h0 b)) ≫
        (shiftFunctorZero (D Λ X) ℤ).inv.app (tensorObj₂ E K K') := by
  rw [tensorArrow_hom, hom_zero a, tensorArrowHom_shift_zero]

theorem swapArrow_naturality {f : X ⟶ Y} {K K' : D Λ X} {L L' : D Λ Y} (a : DerivedArrowOver f 0 K L) (b : DerivedArrowOver f 0 K' L') :
    (tensorSymmetryArrow d K K').comp (tensorArrow d s b a) f 0 = (tensorArrow d s a b).comp (tensorSymmetryArrow d L L') f 0 := by
  apply DerivedArrowOver.derivedArrowOver_ext
  unfold tensorSymmetryArrow DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp_hom _ _ (add_zero 0), DerivedArrowOver.comp_ofD_hom _ _ (add_zero 0), ShiftedHom.map_mk₀, SH.comp_mk0,
    SH.mk0_comp, tensorArrow_hom_degree_zero, tensorArrow_hom_degree_zero]
  have h1 := d.μ_β f L' L
  have h2 := d.β_nat (h0 b) (h0 a)
  simp only [Category.assoc]
  erw [← (shiftFunctorZero (D Λ X) ℤ).inv.naturality (d.β K' K)]
  rw [Functor.id_map]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  erw [h2, reassoc_of% h1]

theorem h0_u (f : X ⟶ Y) : h0 (DerivedArrowOver.u (Λ := Λ) f) = (uIso Λ f).hom := by
  simp [h0, DerivedArrowOver.cst, DerivedArrowOver.ofSh, DerivedArrowOver.mk, DerivedArrowOver.hom, ShiftedHom.mk₀, uIso, shiftFunctorZero']

theorem unitorArrow_naturality {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} (a : DerivedArrowOver f n K L) :
    (un d K).comp (tensorArrow d s a (DerivedArrowOver.u f)) f n = a.comp (un d L) f n := by
  apply DerivedArrowOver.derivedArrowOver_ext
  unfold un DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp_hom _ _ (zero_add n), DerivedArrowOver.comp_ofD_hom _ _ (add_zero n), ShiftedHom.map_mk₀, SH.comp_mk0,
    SH.mk0_comp, tensorArrow_hom, tensorArrowHom, h0_u]
  have h1 := d.μ_ρ f L
  have h2 := s.cs_ρ K n
  have h3 := d.ρ_nat a.hom
  simp only [Category.assoc]
  erw [h2, ← NatTrans.naturality_assoc, h3, reassoc_of% h1]

end ArrowTensorDegreeZero
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace ArrowTensorAssembly
open ArrowTensorData
variable {Λ : Type} [Field Λ] {E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X} (d : TS (psD Λ) E)
  (s : TensorShiftSystem (pcD (Λ := Λ)) d) (hb : Bil Λ E)

def TensorCompCompatible : Prop := ∀ {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (h : f ≫ g = fg) {n m k : ℤ}
    (hk : n + m = k) {K K' : D Λ X} {L L' : D Λ Y} {M M' : D Λ Z} (a : DerivedArrowOver f n K L) (b : DerivedArrowOver f 0 K' L')
    (c : DerivedArrowOver g m L M) (e : DerivedArrowOver g 0 L' M'),
  tensorArrow d s (a.comp c fg k) (b.comp e fg 0) = (tensorArrow d s a b).comp (tensorArrow d s c e) fg k

def td0 (hc : TensorCompCompatible d s) : TD₀ Λ where
  ten K K' := tensorObj₂ E K K'
  tn {_ _ f n K K' L L'} := tn d s hb f n K K' L L'
  tensorArrow_id K K' := ArrowTensorDegreeZero.tensorArrow_id d s K K'
  tensorArrow_comp := @fun _ _ _ _ _ _ h _ _ _ hk _ _ _ _ _ _ a b c e => hc h hk a b c e
  tensor_isCartesian a b ha hb' := ArrowTensorDegreeZero.isCartesianOfDegree_tensorArrow d s a b ha hb'
  sw K K' := tensorSymmetryArrow d K K'
  tensorSwapTensorSwap := ArrowTensorDegreeZero.swapArrow_comp_swapArrow d
  tensorSwapNaturality a b := ArrowTensorDegreeZero.swapArrow_naturality d s a b
  un K := un d K
  unitor_isCartesian := ArrowTensorDegreeZero.unitor_isCartesian d
  unitMapNaturality a := ArrowTensorDegreeZero.unitorArrow_naturality d s a

variable (hc : TensorCompCompatible d s)

def DualsExist : Prop := ∀ {X : SmallScheme₂} (ω B : D Λ X), Bdd ω →
  ∃ (F : D Λ X) (π : DerivedArrowOver (𝟙 X) 0 ω ((td0 d s hb hc).ten F B)), (td0 d s hb hc).IsDual π

def DualsOfTriangles : Prop := ∀ {X : SmallScheme₂} {ω B₁ B₂ B₃ E₁ E₂ E₃ : D Λ X} (R : Tri B₁ B₂ B₃)
    (π₁ : DerivedArrowOver (𝟙 X) 0 ω ((td0 d s hb hc).ten E₁ B₁)) (π₂ : DerivedArrowOver (𝟙 X) 0 ω ((td0 d s hb hc).ten E₂ B₂))
    (π₃ : DerivedArrowOver (𝟙 X) 0 ω ((td0 d s hb hc).ten E₃ B₃)), Bdd ω → (td0 d s hb hc).IsDual π₁ →
    (td0 d s hb hc).IsDual π₂ → (td0 d s hb hc).IsDual π₃ →
    ∃ R' : Tri E₃ E₂ E₁, (td0 d s hb hc).Adj π₂ π₃ R.b R'.a ∧ (td0 d s hb hc).Adj π₁ π₂ R.a R'.b

def EtP : Prop := ∀ {X Y : SmallScheme₂} (g : X ⟶ Y) [Etale g] {ω' E' B' : D Λ X} {ω E B : D Λ Y}
    (π' : DerivedArrowOver (𝟙 X) 0 ω' ((td0 d s hb hc).ten E' B')) (π : DerivedArrowOver (𝟙 Y) 0 ω ((td0 d s hb hc).ten E B))
    (w : DerivedArrowOver g 0 ω' ω) (e : DerivedArrowOver g 0 E' E) (b : DerivedArrowOver g 0 B' B), w.IsCartesianOfDegree → e.IsCartesianOfDegree → b.IsCartesianOfDegree →
    π'.comp ((td0 d s hb hc).tn e b) g 0 = w.comp π g 0 → (td0 d s hb hc).IsDual π → (td0 d s hb hc).IsDual π'

def FiniteProjectionFormulaArrows : Prop := ∀ {X Y : SmallScheme₂} (ν : X ⟶ Y) [IsFinite ν] {M' B' : D Λ X} {M B : D Λ Y} (a : DerivedArrowOver ν 0 M' M)
    (b : DerivedArrowOver ν 0 B' B), a.IsCartesianOfDegree → b.IsPush → ((td0 d s hb hc).tn a b).IsPush

theorem assemble (hx : DualsAndAmplitudes E) (h1 : DualsExist d s hb hc) (h2 : DualsOfTriangles d s hb hc) (h3 : EtP d s hb hc)
    (h4 : FiniteProjectionFormulaArrows d s hb hc) : Nonempty (DerivedTensorData Λ) :=
  ⟨{ td0 d s hb hc with
    le := fun K K' a b => hx.le _ K K' a b
    ge := fun K K' a b => hx.ge _ K K' a b
    ex := h1
    tri := h2
    et := h3
    fin := h4 }⟩

end ArrowTensorAssembly
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace ArrowTensorComposition
open ArrowTensorData ArrowTensorDegreeZero
variable {Λ : Type} [Field Λ] {E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X} (d : TS (psD Λ) E)
  (s : TensorShiftSystem (pcD (Λ := Λ)) d)
variable {X Y Z : SmallScheme₂}

@[reassoc]
theorem map_shiftFunctorZero_inv_hom {A B : Type*} [Category* A] [Category* B] [HasShift A ℤ] (H : A ⥤ B) (K : A) :
    H.map ((shiftFunctorZero A ℤ).inv.app K) ≫ H.map ((shiftFunctorZero A ℤ).hom.app K) = 𝟙 _ := by
  rw [← H.map_comp, Iso.inv_hom_id_app, H.map_id]

theorem h0_comp {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (h : f ≫ g = fg) {K' : D Λ X} {L' : D Λ Y} {M' : D Λ Z}
    (b : DerivedArrowOver f 0 K' L') (e : DerivedArrowOver g 0 L' M') :
    h0 (b.comp e fg 0) = (derivedPullbackCompIso Λ f g fg h).inv.app M' ≫ (derivedEtalePullback Λ f).map (h0 e) ≫ h0 b := by
  rw [h0, DerivedArrowOver.derivedArrowOver_comp_hom _ _ _ _ h (add_zero 0), hom_zero b, hom_zero e]
  simp only [ShiftedHom.comp, ShiftedHom.map, Functor.commShiftIso_zero, Functor.CommShift.isoZero_hom_app,
    Functor.map_comp, Category.assoc, shiftFunctorAdd'_zero_add_inv_app, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  simp only [map_shiftFunctorZero_inv_hom_assoc, map_shiftFunctorZero_inv_hom, Category.comp_id, Category.id_comp]
  erw [← (shiftFunctorZero (D Λ X) ℤ).inv.naturality_assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  rfl

theorem tensorArrow_comp : ArrowTensorAssembly.TensorCompCompatible d s := by
  intro X Y Z f g fg h n m k hk K K' L L' M M' a b c e
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [tensorArrow_hom, DerivedArrowOver.derivedArrowOver_comp_hom _ _ _ _ h hk, DerivedArrowOver.derivedArrowOver_comp_hom _ _ _ _ h hk, h0_comp h b e, tensorArrow_hom, tensorArrow_hom]
  simp only [tensorArrowHom, ShiftedHom.comp, ShiftedHom.map, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  have hA := s.cs_μ f L L' m
  have hB := d.μ_nat₂ f ((shiftFunctor (D Λ Y) m).obj L) (h0 e)
  have hC := d.μ_nat₁ f c.hom ((derivedEtalePullback Λ g).obj M')
  have hD : (derivedPullbackCompIso Λ f g fg h).inv.app (tensorObj₂ E M M') ≫ (derivedEtalePullback Λ f).map (d.μ g M M').hom ≫
      (d.μ f ((derivedEtalePullback Λ g).obj M) ((derivedEtalePullback Λ g).obj M')).hom =
      (d.μ fg M M').hom ≫ ((E X).map ((derivedPullbackCompIso Λ f g fg h).inv.app M)).app _ ≫
        ((E X).obj _).map ((derivedPullbackCompIso Λ f g fg h).inv.app M') := by
    have h4 := d.μ_cmp f g fg h M M'
    rw [← cancel_epi ((derivedPullbackCompIso Λ f g fg h).hom.app (tensorObj₂ E M M')), Iso.hom_inv_id_app_assoc]
    erw [reassoc_of% h4]
    simp only [Category.assoc, NatTrans.naturality_assoc]
    erw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.comp_id]
  erw [reassoc_of% hA, reassoc_of% hB, reassoc_of% hC, reassoc_of% hD]
  congr 2
  simp only [← NatTrans.naturality_assoc]
  have hE := (((E X).map a.hom).naturality (h0 b)).symm
  have hE' := congrArg (shiftFunctor (D Λ X) m).map hE
  simp only [Functor.map_comp] at hE'
  let _ := s.cs ((derivedEtalePullback Λ f).obj L'); let _ := s.cs K'
  have := s.cs_nat (h0 b)
  have hF := NatTrans.shift_app_comm ((E X).flip.map (h0 b)) m ((derivedEtalePullback Λ f).obj L)
  erw [reassoc_of% hE', reassoc_of% hF]
  simp only [Functor.flip_map_app, ← NatTrans.naturality_assoc]
  congr 3
  congr 2
  have hG := ((s.cs K').commShiftIso m).hom.naturality a.hom
  erw [← reassoc_of% hG]
  congr 1
  rw [Functor.commShiftIso_add' ((E X).flip.obj K') hk, Functor.CommShift.isoAdd'_hom_app]
  erw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp]
  rfl

end ArrowTensorComposition
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace DualOfUniversalArrow
open ArrowTensorData ArrowTensorDegreeZero

section generic
variable {C : Type*} [Category* C] [HasShift C ℤ]

theorem univ_shift (G : C ⥤ C) [G.CommShift ℤ] {F ω : C} (π0 : G.obj F ⟶ ω) (hu : Univ G π0) (n : ℤ)
    (M : C) : Function.Bijective (fun a0 : M ⟶ F⟦n⟧ => G.map a0 ≫ (G.commShiftIso n).hom.app F ≫ π0⟦n⟧') := by
  have hn : n + -n = 0 := by omega
  have hb : Function.Bijective (fun a0 : M ⟶ F⟦n⟧ => a0⟦-n⟧' ≫ (shiftFunctorCompIsoId C n (-n) hn).hom.app F) := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · exact (shiftFunctor C (-n)).map_injective ((cancel_mono _).1 hxy)
    · obtain ⟨w, hw⟩ := (shiftFunctor C (-n)).map_surjective (z ≫ (shiftFunctorCompIsoId C n (-n) hn).inv.app F)
      exact ⟨w, by simp only [hw, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]⟩
  have hψ := (hu (M⟦-n⟧)).comp hb
  let outer : (G.obj M ⟶ ω⟦n⟧) → (G.obj (M⟦-n⟧) ⟶ ω) := fun y =>
    (G.commShiftIso (-n)).hom.app M ≫ y⟦-n⟧' ≫ (shiftFunctorCompIsoId C n (-n) hn).hom.app ω
  have hout : Function.Injective outer := fun x y hxy =>
    (shiftFunctor C (-n)).map_injective ((cancel_mono _).1 ((cancel_epi _).1 hxy))
  have key : ∀ a0 : M ⟶ F⟦n⟧, outer (G.map a0 ≫ (G.commShiftIso n).hom.app F ≫ π0⟦n⟧') =
      G.map (a0⟦-n⟧' ≫ (shiftFunctorCompIsoId C n (-n) hn).hom.app F) ≫ π0 := by
    intro a0
    simp only [outer, Functor.map_comp, Functor.map_shiftFunctorCompIsoId_hom_app, Category.assoc]
    have h1 := (G.commShiftIso (-n)).hom.naturality a0
    have h2 := (shiftFunctorCompIsoId C n (-n) hn).hom.naturality π0
    simp only [Functor.comp_map, Functor.id_map] at h1 h2
    rw [reassoc_of% h1, ← h2]
  refine ⟨fun x y hxy => hψ.1 ?_, fun y => ?_⟩
  · simp only [Function.comp_apply]
    rw [← key, ← key]
    exact congrArg outer hxy
  · obtain ⟨a0, ha⟩ := hψ.2 (outer y)
    refine ⟨a0, hout ?_⟩
    simp only [Function.comp_apply] at ha
    rw [key, ha]
end generic

variable {Λ : Type} [Field Λ] {E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X} (d : TS (psD Λ) E)
  (s : TensorShiftSystem (pcD (Λ := Λ)) d) (hb : Bil Λ E) (hc : ArrowTensorAssembly.TensorCompCompatible d s)

theorem h0_id {X : SmallScheme₂} (B : D Λ X) : h0 (DerivedArrowOver.id B) = (derivedPullbackIdIso Λ X).hom.app B := by
  simp [h0, DerivedArrowOver.id, DerivedArrowOver.ofD_degreeZero_hom, ShiftedHom.mk₀, shiftFunctorZero']

theorem dual_hom {X : SmallScheme₂} {ω F B M : D Λ X} {n : ℤ} (π0 : ((E X).flip.obj B).obj F ⟶ ω) (a : DerivedArrowOver (𝟙 X) n F M) :
    ((DerivedArrowOver.ofD₀ π0).comp ((ArrowTensorAssembly.td0 d s hb hc).tn a (DerivedArrowOver.id B)) (𝟙 X) n).hom =
      (derivedPullbackIdIso Λ X).hom.app (tensorObj₂ E M B) ≫ ((E X).flip.obj B).map ((derivedPullbackIdIso Λ X).inv.app M ≫ a.hom) ≫
        ((s.cs B).commShiftIso n).hom.app F ≫ π0⟦n⟧' := by
  show ((DerivedArrowOver.ofD (ShiftedHom.mk₀ 0 rfl π0)).comp (tensorArrow d s a (DerivedArrowOver.id B)) (𝟙 X) n).hom = _
  rw [DerivedArrowOver.ofD_comp_hom _ _ (zero_add n), SH.comp_mk0, tensorArrow_hom, h0_id]
  have hμ := d.μ_id M B
  erw [← reassoc_of% hμ]
  simp only [tensorArrowHom, Functor.flip_obj_map, Category.assoc]
  congr 1
  erw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]

theorem dual_of_univ {X : SmallScheme₂} {ω F B : D Λ X} (π0 : ((E X).flip.obj B).obj F ⟶ ω)
    (hu : Univ ((E X).flip.obj B) π0) : (ArrowTensorAssembly.td0 d s hb hc).IsDual (DerivedArrowOver.ofD₀ π0) := by
  intro M n
  let _ := s.cs B
  have hU := univ_shift ((E X).flip.obj B) π0 hu n M
  have e1 : (fun a : DerivedArrowOver (𝟙 X) n F M => (DerivedArrowOver.ofD₀ π0).comp ((ArrowTensorAssembly.td0 d s hb hc).tn a (DerivedArrowOver.id B)) (𝟙 X) n) =
      (fun y : ((E X).flip.obj B).obj M ⟶ ω⟦n⟧ =>
        (DerivedArrowOver.mk ((derivedPullbackIdIso Λ X).hom.app (tensorObj₂ E M B) ≫ y) : DerivedArrowOver (𝟙 X) n ω (tensorObj₂ E M B))) ∘
      (fun a0 : M ⟶ F⟦n⟧ => ((E X).flip.obj B).map a0 ≫ ((s.cs B).commShiftIso n).hom.app F ≫ π0⟦n⟧') ∘
      (fun a : DerivedArrowOver (𝟙 X) n F M => (derivedPullbackIdIso Λ X).inv.app M ≫ a.hom) :=
    funext fun a => DerivedArrowOver.derivedArrowOver_ext (dual_hom d s hb hc π0 a)
  have hall : Function.Bijective ((fun y : ((E X).flip.obj B).obj M ⟶ ω⟦n⟧ =>
        (DerivedArrowOver.mk ((derivedPullbackIdIso Λ X).hom.app (tensorObj₂ E M B) ≫ y) : DerivedArrowOver (𝟙 X) n ω (tensorObj₂ E M B))) ∘
      (fun a0 : M ⟶ F⟦n⟧ => ((E X).flip.obj B).map a0 ≫ ((s.cs B).commShiftIso n).hom.app F ≫ π0⟦n⟧') ∘
      (fun a : DerivedArrowOver (𝟙 X) n F M => (derivedPullbackIdIso Λ X).inv.app M ≫ a.hom)) := by
    refine Function.Bijective.comp ⟨fun y y' hy => ?_, fun z => ?_⟩ (hU.comp ⟨fun x x' hx' => ?_, fun z => ?_⟩)
    · exact (cancel_epi _).1 (congrArg DerivedArrowOver.hom hy)
    · refine ⟨(derivedPullbackIdIso Λ X).inv.app (tensorObj₂ E M B) ≫ z.hom, DerivedArrowOver.derivedArrowOver_ext ?_⟩
      show (derivedPullbackIdIso Λ X).hom.app (tensorObj₂ E M B) ≫ (derivedPullbackIdIso Λ X).inv.app (tensorObj₂ E M B) ≫ z.hom = z.hom
      rw [Iso.hom_inv_id_app_assoc]
    · exact DerivedArrowOver.derivedArrowOver_ext ((cancel_epi _).1 hx')
    · refine ⟨DerivedArrowOver.mk ((derivedPullbackIdIso Λ X).hom.app M ≫ z), ?_⟩
      show (derivedPullbackIdIso Λ X).inv.app M ≫ (derivedPullbackIdIso Λ X).hom.app M ≫ z = z
      rw [Iso.inv_hom_id_app_assoc]
  exact e1 ▸ hall

theorem ex (hx : DualsAndAmplitudes E) : ArrowTensorAssembly.DualsExist d s hb hc := by
  intro X ω B hω
  obtain ⟨F, π0, hu⟩ := hx.ex X ω B hω
  exact ⟨F, DerivedArrowOver.ofD₀ π0, dual_of_univ d s hb hc π0 hu⟩

end DualOfUniversalArrow
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace ArrowTensorFiniteProjection
open ArrowTensorData ArrowTensorDegreeZero
variable {Λ : Type} [Field Λ] {E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X} (d : TS (psD Λ) E)
  (s : TensorShiftSystem (pcD (Λ := Λ)) d) (hb : Bil Λ E) (hc : ArrowTensorAssembly.TensorCompCompatible d s)

theorem fin (hp : FiniteProjectionFormula d) : ArrowTensorAssembly.FiniteProjectionFormulaArrows d s hb hc := by
  intro X Y ν _ M' B' M B a b ha hb'
  show (tensorArrow d s a b).IsPush
  rw [DerivedArrowOver.isPush_iff_univ] at hb' ⊢
  have h1 : Univ (derivedEtalePullback Λ ν) (h0 b) := by
    have := univ_comp_iso (derivedEtalePullback Λ ν) hb' ((shiftFunctorZero (D Λ X) ℤ).app B')
    exact this
  have h2 := hp ν (h0 b) h1 M
  have hi : IsIso (h0 a) := by unfold h0; have : IsIso a.hom := ha; infer_instance
  have h3 := univ_comp_iso (derivedEtalePullback Λ ν) h2
    (((E X).flip.obj B').mapIso (asIso (h0 a)) ≪≫ (shiftFunctorZero (D Λ X) ℤ).symm.app _)
  rw [tensorArrow_hom_degree_zero]
  convert h3 using 1
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Functor.flip_obj_map, Iso.app_hom, Iso.symm_hom,
    Category.assoc]
  congr 1
  exact (NatTrans.naturality_assoc _ _ _).symm

end ArrowTensorFiniteProjection
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace EtaleDuality.B
namespace UniversalArrowOfDual
open ArrowTensorData ArrowTensorDegreeZero
variable {Λ : Type} [Field Λ] {E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X} (d : TS (psD Λ) E)
  (s : TensorShiftSystem (pcD (Λ := Λ)) d) (hb : Bil Λ E) (hc : ArrowTensorAssembly.TensorCompCompatible d s)
variable {X : SmallScheme₂}

theorem h0_ofD₀ {K L : D Λ X} (x : L ⟶ K) : h0 (DerivedArrowOver.ofD₀ x) = (derivedPullbackIdIso Λ X).hom.app L ≫ x := by
  simp [h0, DerivedArrowOver.ofD_degreeZero_hom, ShiftedHom.mk₀, shiftFunctorZero']

theorem ofD₀_bij (K L : D Λ X) : Function.Bijective (DerivedArrowOver.ofD₀ : (L ⟶ K) → DerivedArrowOver (𝟙 X) 0 K L) := by
  have h1 : Function.Bijective (fun x : L ⟶ K => (ShiftedHom.mk₀ (0 : ℤ) rfl x : ShiftedHom L K (0 : ℤ))) :=
    ⟨fun x y h => (cancel_mono _).1 h, fun z => ⟨z ≫ (shiftFunctorZero (D Λ X) ℤ).hom.app K, by
      simp [ShiftedHom.mk₀, shiftFunctorZero']⟩⟩
  exact (DerivedArrowOver.ofD_bijective K L 0).comp h1

theorem tensorArrow_ofDerivedHom {K K' L L' : D Λ X} (x : L ⟶ K) (y : L' ⟶ K') :
    tensorArrow d s (DerivedArrowOver.ofD₀ x) (DerivedArrowOver.ofD₀ y) = DerivedArrowOver.ofD₀ (((E X).map x).app L' ≫ ((E X).obj K).map y) := by
  apply DerivedArrowOver.derivedArrowOver_ext
  rw [tensorArrow_hom_degree_zero, h0_ofD₀, h0_ofD₀, DerivedArrowOver.ofD_degreeZero_hom]
  have hμ := d.μ_id L L'
  simp only [ShiftedHom.mk₀, shiftFunctorZero', Iso.trans_inv, eqToIso_refl, Iso.refl_inv, NatTrans.comp_app,
    NatTrans.id_app, Category.id_comp, Functor.map_comp, Category.assoc]
  erw [← NatTrans.naturality_assoc, ← reassoc_of% hμ, Category.comp_id]
  rfl


theorem pair_ofD₀ {ω K K' L L' : D Λ X} (π0 : tensorObj₂ E K K' ⟶ ω) (x : L ⟶ K) (y : L' ⟶ K') :
    (DerivedArrowOver.ofD₀ π0).comp (tensorArrow d s (DerivedArrowOver.ofD₀ x) (DerivedArrowOver.ofD₀ y)) (𝟙 X) 0 =
      DerivedArrowOver.ofD₀ (((E X).map x).app L' ≫ ((E X).obj K).map y ≫ π0) := by
  rw [tensorArrow_ofDerivedHom]
  unfold DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp _ _ (add_zero 0), ShiftedHom.mk₀_comp_mk₀, Category.assoc]

theorem univ_of_dual {ω F B : D Λ X} (π0 : tensorObj₂ E F B ⟶ ω) (h : (ArrowTensorAssembly.td0 d s hb hc).IsDual (DerivedArrowOver.ofD₀ π0)) :
    Univ ((E X).flip.obj B) π0 := by
  intro M
  have h1 := (h M 0).comp (ofD₀_bij F M)
  have e : (fun a : DerivedArrowOver (𝟙 X) 0 F M => (DerivedArrowOver.ofD₀ π0).comp ((ArrowTensorAssembly.td0 d s hb hc).tn a (DerivedArrowOver.id B)) (𝟙 X) 0) ∘
      DerivedArrowOver.ofD₀ = DerivedArrowOver.ofD₀ ∘ (fun b : M ⟶ F => ((E X).flip.obj B).map b ≫ π0) := funext fun x => by
    show (DerivedArrowOver.ofD₀ π0).comp (tensorArrow d s (DerivedArrowOver.ofD₀ x) (DerivedArrowOver.ofD₀ (𝟙 B))) (𝟙 X) 0 = _
    rw [pair_ofD₀]
    simp
  have h2 : Function.Bijective (DerivedArrowOver.ofD₀ ∘ (fun b : M ⟶ F => ((E X).flip.obj B).map b ≫ π0)) := e ▸ h1
  exact (Function.Bijective.of_comp_iff' (ofD₀_bij _ _) _).1 h2

theorem tri (hx : DualsAndAmplitudes E) : ArrowTensorAssembly.DualsOfTriangles d s hb hc := by
  intro X ω B₁ B₂ B₃ E₁ E₂ E₃ R π₁ π₂ π₃ hω h₁ h₂ h₃
  obtain ⟨a', b', c', hR, ha, hb', -⟩ := R.dist
  obtain ⟨p₁, rfl⟩ := (ofD₀_bij _ _).2 π₁
  obtain ⟨p₂, rfl⟩ := (ofD₀_bij _ _).2 π₂
  obtain ⟨p₃, rfl⟩ := (ofD₀_bij _ _).2 π₃
  obtain ⟨a, b, c, hd, e₂, e₁⟩ := hx.tri X ω hω (Triangle.mk a' b' c') hR E₁ E₂ E₃ p₁ p₂ p₃
    (univ_of_dual d s hb hc p₁ h₁) (univ_of_dual d s hb hc p₂ h₂) (univ_of_dual d s hb hc p₃ h₃)
  refine ⟨Tri.ofDist a b c hd, ?_, ?_⟩
  · show (DerivedArrowOver.ofD₀ p₂).comp (tensorArrow d s (DerivedArrowOver.ofD₀ a) (DerivedArrowOver.ofD₀ (𝟙 B₂))) (𝟙 X) 0 =
      (DerivedArrowOver.ofD₀ p₃).comp (tensorArrow d s (DerivedArrowOver.ofD₀ (𝟙 E₃)) R.b) (𝟙 X) 0
    rw [hb']
    refine (pair_ofD₀ d s p₂ a (𝟙 B₂)).trans (Eq.trans ?_ (pair_ofD₀ d s p₃ (𝟙 E₃) b').symm)
    congr 1
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp]
    exact e₂
  · show (DerivedArrowOver.ofD₀ p₁).comp (tensorArrow d s (DerivedArrowOver.ofD₀ b) (DerivedArrowOver.ofD₀ (𝟙 B₁))) (𝟙 X) 0 =
      (DerivedArrowOver.ofD₀ p₂).comp (tensorArrow d s (DerivedArrowOver.ofD₀ (𝟙 E₂)) R.a) (𝟙 X) 0
    rw [ha]
    refine (pair_ofD₀ d s p₁ b (𝟙 B₁)).trans (Eq.trans ?_ (pair_ofD₀ d s p₂ (𝟙 E₂) a').symm)
    congr 1
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp]
    exact e₁

end UniversalArrowOfDual
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace ArrowTensorExistence
variable (Λ : Type) [Field Λ]

theorem tensor_data_of_etale_local_duality
    (het : ∀ (E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X) (d : TS (psD Λ) E) (s : TensorShiftSystem (pcD (Λ := Λ)) d) (hb : Bil Λ E),
      DualsAndAmplitudes E → EtaleProjectionFormula d → ArrowTensorAssembly.EtP d s hb (ArrowTensorComposition.tensorArrow_comp d s)) : TensorProductAssembly Λ := by
  intro E d s hb hx hpe hpf
  exact ArrowTensorAssembly.assemble d s hb (ArrowTensorComposition.tensorArrow_comp d s) hx (DualOfUniversalArrow.ex d s hb (ArrowTensorComposition.tensorArrow_comp d s) hx)
    (UniversalArrowOfDual.tri d s hb (ArrowTensorComposition.tensorArrow_comp d s) hx) (het E d s hb hx hpe) (ArrowTensorFiniteProjection.fin d s hb (ArrowTensorComposition.tensorArrow_comp d s) hpf)

end ArrowTensorExistence
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace ShriekUnitUniversal
variable {Λ : Type} [Field Λ] {E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X} (d : TS (psD Λ) E)
variable {X Y : SmallScheme₂}

theorem mk0_bij (L N : D Λ X) :
    Function.Bijective (fun x : L ⟶ N => (ShiftedHom.mk₀ (0 : ℤ) rfl x : ShiftedHom L N (0 : ℤ))) :=
  ⟨fun x y h => (cancel_mono _).1 h, fun z => ⟨z ≫ (shiftFunctorZero (D Λ X) ℤ).hom.app N, by
    simp [ShiftedHom.mk₀, shiftFunctorZero']⟩⟩

theorem couniversal_of_isShriek {g : X ⟶ Y} {K : D Λ X} {L : D Λ Y} {η : K ⟶ (derivedEtalePullback Λ g).obj L} (h : IsEtaleShriek η) :
    CoUniv (derivedEtalePullback Λ g) η := by
  intro N
  have h0 := (h 0 N).comp (mk0_bij L N)
  have hz : Function.Bijective (fun z : ShiftedHom K ((derivedEtalePullback Λ g).obj N) (0 : ℤ) =>
      z ≫ (shiftFunctorZero (D Λ X) ℤ).hom.app _) :=
    ⟨fun x y hxy => (cancel_mono _).1 hxy, fun w => ⟨w ≫ (shiftFunctorZero (D Λ X) ℤ).inv.app _, by simp⟩⟩
  have e : (fun a0 : L ⟶ N => η ≫ (derivedEtalePullback Λ g).map a0) =
      (fun z : ShiftedHom K ((derivedEtalePullback Λ g).obj N) (0 : ℤ) => z ≫ (shiftFunctorZero (D Λ X) ℤ).hom.app _) ∘
      ((fun a : ShiftedHom L N (0 : ℤ) => (ShiftedHom.mk₀ (0 : ℤ) rfl η).comp (a.map (derivedEtalePullback Λ g)) (add_zero 0)) ∘
      (fun x : L ⟶ N => (ShiftedHom.mk₀ (0 : ℤ) rfl x : ShiftedHom L N (0 : ℤ)))) := by
    funext a0
    simp only [Function.comp_apply, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀]
    simp [ShiftedHom.mk₀, shiftFunctorZero']
  rw [e]
  exact hz.comp h0

theorem univ_pull (g : X ⟶ Y) [Etale g] (hp : EtaleProjectionFormula d) {F B ω : D Λ Y} (p : ((E Y).flip.obj B).obj F ⟶ ω)
    (hu : Univ ((E Y).flip.obj B) p) :
    Univ ((E X).flip.obj ((derivedEtalePullback Λ g).obj B)) ((d.μ g F B).inv ≫ (derivedEtalePullback Λ g).map p) := by
  intro M
  obtain ⟨L, η, hη, -, -⟩ := exists_isEtaleShriek_isGE_isLE g Λ M
  have hcu := couniversal_of_isShriek hη
  have hpe := hp g η hcu B ω
  have e : (fun c : M ⟶ (derivedEtalePullback Λ g).obj F =>
        ((E X).flip.obj ((derivedEtalePullback Λ g).obj B)).map c ≫ (d.μ g F B).inv ≫ (derivedEtalePullback Λ g).map p) ∘
      (fun c' : L ⟶ F => η ≫ (derivedEtalePullback Λ g).map c') =
      (fun x : ((E Y).flip.obj B).obj L ⟶ ω =>
        (((E X).map η).app ((derivedEtalePullback Λ g).obj B) ≫ (d.μ g L B).inv) ≫ (derivedEtalePullback Λ g).map x) ∘
      (fun c' : L ⟶ F => ((E Y).flip.obj B).map c' ≫ p) := by
    funext c'
    have h1 := d.μ_nat₁ g c' B
    have h2 : ((E X).map ((derivedEtalePullback Λ g).map c')).app ((derivedEtalePullback Λ g).obj B) ≫ (d.μ g F B).inv =
        (d.μ g L B).inv ≫ (derivedEtalePullback Λ g).map (((E Y).map c').app B) := by
      rw [Iso.eq_inv_comp, ← Category.assoc]
      erw [← h1]
      simp
    simp only [Function.comp_apply, Functor.flip_obj_map, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    erw [reassoc_of% h2]
  have hb : Function.Bijective ((fun x : ((E Y).flip.obj B).obj L ⟶ ω =>
        (((E X).map η).app ((derivedEtalePullback Λ g).obj B) ≫ (d.μ g L B).inv) ≫ (derivedEtalePullback Λ g).map x) ∘
      (fun c' : L ⟶ F => ((E Y).flip.obj B).map c' ≫ p)) := hpe.comp (hu L)
  rw [← e] at hb
  exact (Function.Bijective.of_comp_iff _ (hcu F)).1 hb

end ShriekUnitUniversal
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B
namespace EtaleDualCompatibility
open ArrowTensorData ArrowTensorDegreeZero
variable {Λ : Type} [Field Λ] {E : ∀ X, D Λ X ⥤ D Λ X ⥤ D Λ X} (d : TS (psD Λ) E)
  (s : TensorShiftSystem (pcD (Λ := Λ)) d) (hb : Bil Λ E) (hc : ArrowTensorAssembly.TensorCompCompatible d s)

theorem iso_h0 {X Y : SmallScheme₂} {g : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (a : DerivedArrowOver g 0 K L) (h : a.IsCartesianOfDegree) : IsIso (h0 a) := by
  unfold h0; have : IsIso a.hom := h; infer_instance

theorem et (hp : EtaleProjectionFormula d) : ArrowTensorAssembly.EtP d s hb hc := by
  intro X Y g _ ω' E' B' ω E0 B π' π w e b hw he hb' heq hd
  obtain ⟨p', rfl⟩ := (UniversalArrowOfDual.ofD₀_bij ω' (tensorObj₂ E E' B')).2 π'
  obtain ⟨p, rfl⟩ := (UniversalArrowOfDual.ofD₀_bij ω (tensorObj₂ E E0 B)).2 π
  have hu := ShriekUnitUniversal.univ_pull d g hp p (UniversalArrowOfDual.univ_of_dual d s hb hc p hd)
  have iw := iso_h0 w hw
  have ie := iso_h0 e he
  have ib := iso_h0 b hb'
  have key : ((E X).map (h0 e)).app ((derivedEtalePullback Λ g).obj B) ≫ ((E X).obj E').map (h0 b) ≫ p' =
      (d.μ g E0 B).inv ≫ (derivedEtalePullback Λ g).map p ≫ h0 w := by
    have h1 : (tensorArrow d s e b).hom.comp (ShiftedHom.mk₀ (0 : ℤ) rfl p') (zero_add 0) =
        (ShiftedHom.mk₀ (0 : ℤ) rfl ((derivedEtalePullback Λ g).map p)).comp w.hom (add_zero 0) := by
      have := congrArg DerivedArrowOver.hom heq
      unfold DerivedArrowOver.ofD₀ at this
      erw [DerivedArrowOver.ofD_comp_hom _ _ (zero_add 0), DerivedArrowOver.comp_ofD_hom _ _ (add_zero 0), ShiftedHom.map_mk₀] at this
      exact this
    rw [SH.comp_mk0, SH.mk0_comp, tensorArrow_hom_degree_zero, hom_zero w] at h1
    simp only [Category.assoc] at h1
    erw [← (shiftFunctorZero (D Λ X) ℤ).inv.naturality] at h1
    simp only [Functor.id_map] at h1
    simp only [← Category.assoc] at h1
    have h2 := (cancel_mono _).1 h1
    rw [Iso.eq_inv_comp]
    simpa only [Category.assoc] using h2
  apply DualOfUniversalArrow.dual_of_univ d s hb hc p'
  intro M
  have hu2 := univ_comp_iso _ hu (asIso (h0 w)) M
  have e2 : (fun c0 : M ⟶ (derivedEtalePullback Λ g).obj E0 => ((E X).flip.obj ((derivedEtalePullback Λ g).obj B)).map c0 ≫
      ((d.μ g E0 B).inv ≫ (derivedEtalePullback Λ g).map p) ≫ (asIso (h0 w)).hom) =
      (fun x => ((E X).obj M).map (h0 b) ≫ x) ∘ (fun c : M ⟶ E' => ((E X).flip.obj B').map c ≫ p') ∘
        (fun c0 => c0 ≫ h0 e) := funext fun c0 => by
    simp only [Function.comp_apply, Functor.flip_obj_map, Category.assoc, asIso_hom]
    rw [← key]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]
  have hu3 : Function.Bijective ((fun x => ((E X).obj M).map (h0 b) ≫ x) ∘
      (fun c : M ⟶ E' => ((E X).flip.obj B').map c ≫ p') ∘ (fun c0 : M ⟶ (derivedEtalePullback Λ g).obj E0 => c0 ≫ h0 e)) :=
    e2 ▸ hu2
  have hf : Function.Bijective (fun x : ((E X).obj M).obj B' ⟶ ω' => ((E X).obj M).map (h0 b) ≫ x) :=
    ⟨fun x y h => (cancel_epi _).1 h, fun y => ⟨inv (((E X).obj M).map (h0 b)) ≫ y, by simp⟩⟩
  have hk : Function.Bijective (fun c0 : M ⟶ (derivedEtalePullback Λ g).obj E0 => c0 ≫ h0 e) :=
    ⟨fun x y h => (cancel_mono _).1 h, fun y => ⟨y ≫ inv (h0 e), by simp⟩⟩
  exact (Function.Bijective.of_comp_iff _ hk).1 ((Function.Bijective.of_comp_iff' hf _).1 hu3)

end EtaleDualCompatibility
end EtaleDuality.B
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality.B

theorem stH (Λ : Type) [Field Λ] : EtaleDuality.B.TensorProductAssembly Λ :=
  ArrowTensorExistence.tensor_data_of_etale_local_duality Λ fun _ d s hb _ hpe => EtaleDualCompatibility.et d s hb (ArrowTensorComposition.tensorArrow_comp d s) hpe

end EtaleDuality.B
end
end
