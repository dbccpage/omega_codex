import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.UniqueIsomorphism.FunctionFieldIsomorphisms
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.UniqueIsomorphism.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Uniqueness
open CategoryTheory AlgebraicGeometry SectionsAndComplements SectionsAndComplements.SchemesToFields AnabelianReciprocityLaw.Schemes
open AnabelianReciprocityLaw (FieldCurve)

variable {k : Type} [Field k] {C C' : Over (Spec (.of k))} {D D' : FieldCurve k} {G : GenericPoint C D}
  {G' : GenericPoint C' D'} {ξ : GeomPoint C} {ξ' : GeomPoint C'}

section paths
variable {x y z : GeomPoint C} {q : fibre x ≅ fibre y} {r : fibre y ≅ fibre z}

theorem spec_one_eq_id : spec (1 : SectionsAndComplements.Gal k) = 𝟙 _ := specMap_id₈ _

theorem above_one_trans (hq : Above q 1) (hr : Above r 1) : Above (q ≪≫ r) 1 := fun Y a L _ _ _ c hc =>
  (hr Y (q.hom.app Y a) L c hc).trans (by rw [hq Y a L c hc, spec_one_eq_id, Category.id_comp])

theorem above_one_symm (hq : Above q 1) : Above q.symm 1 := fun Y a L _ _ _ c hc => by
  have e : q.hom.app Y (q.symm.hom.app Y a) = a := congr($(q.inv_hom_id_app Y) a)
  simpa only [e, spec_one_eq_id, Category.id_comp] using (hq Y (q.symm.hom.app Y a) L c hc).symm

end paths

theorem inducedOnPi1_trans (u : C ≅ C') (q : fibre (ξ ≫ u.hom) ≅ fibre ξ') (δ : EtaleFundamentalGroup ξ') (γ : EtaleFundamentalGroup ξ) :
    inducedOnPi1 u (q ≪≫ δ) γ = δ * inducedOnPi1 u q γ * δ⁻¹ := rfl

theorem exists_loop {x y : GeomPoint C} {q r : fibre x ≅ fibre y} (hq : Above q 1) (hr : Above r 1) :
    ∃ δ : EtaleFundamentalGroup y, Above δ 1 ∧ q ≪≫ δ = r :=
  ⟨q.symm ≪≫ r, above_one_trans (above_one_symm hq) hr, q.self_symm_id_assoc r⟩

def FixesConstants (P : Comparison G ξ) : Prop :=
  ∀ (Y : Cover C) (y : G.fibre.obj Y) (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    (c : Y.obj.left ⟶ Spec (.of L)), c ≫ sp (algebraMap k L) = Y.obj.hom ≫ C.hom →
      sp (P.ι : AlgebraicClosure k →+* D.Ω) ≫ pt (P.path.hom.app Y y) ≫ c = lft y ≫ c

theorem values_extend {κ E Ω : Type} [Field κ] [Field E] [Field Ω] {x : Spec (.of E) ⟶ C.left} {x' : Spec (.of Ω) ⟶ C.left}
    (ι : κ →+* E) (j : E →+* Ω) (q : fib x ≅ fib x') {Y : Cover C} (hq : ∀ y, lft (q.hom.app Y y) = sp j ≫ lft y)
    {Z : Scheme.{0}} {c : Y.obj.left ⟶ Z} {v : (fib x).obj Y → (Spec (.of κ) ⟶ Z)} (hv : ∀ y, sp ι ≫ v y = lft y ≫ c)
    (y : (fib x').obj Y) : sp (j.comp ι) ≫ v (q.inv.app Y y) = lft y ≫ c := by
  have back : q.hom.app Y (q.inv.app Y y) = y := congr($(q.inv_hom_id_app Y) y)
  rw [← specMap_comp_assoc₂, hv, ← Category.assoc, ← hq, back]

variable (G ξ) in
theorem exists_fixesConstants [CharZero k] (hC : IsSmoothCurve C) : ∃ P : Comparison G ξ, FixesConstants P := by
  obtain ⟨η, hη, _, _, hcusps⟩ := G
  obtain ⟨G, rfl⟩ := Compare.exists_generic hC η hη
  obtain ⟨_, _, -, _⟩ := hC
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := GeometricallyConnected.connectedSpace_of_subsingleton C.hom
  have : IsAlgClosure D.F D.Ω := ⟨inferInstance, inferInstance⟩
  have hS : G.Cusps D.cusps := fun v hv => hcusps v hv.ne hv.mem
  obtain ⟨ι⟩ := FunctionField₂.nonempty_ι (k := k) D.cusps
  obtain ⟨w, h⟩ := exists_lies G G.isCurve ι hS ξ
  obtain ⟨f, hf⟩ := G.exists_equiv G.isCurve hS h.path
  have e := IsAlgClosure.equiv D.F (AlgebraicClosure D.F) D.Ω
  let j := e.toAlgHom.comp (FunctionField₂.unr k D.F D.cusps).val
  obtain ⟨ρ, hc, hs, hρ⟩ := Compare.exists_restriction j
  have hj (s x y) : ρ s x = y ↔ s (j x) = j y := hρ s x ▸ j.injective.eq_iff.symm
  obtain ⟨q, hq⟩ := Compare.exists_fibre_iso G hS e
  have hact (s : D.Ω ≃ₐ[D.F] D.Ω) : galAut _ G.η (ρ s) ≪≫ q = q ≪≫ galAut _ G.η s := by
    ext Y y
    refine fibre_point_ext ?_
    change lft (q.hom.app Y ((galAut _ G.η (ρ s)).hom.app Y y)) = sp _ ≫ lft (q.hom.app Y y)
    rw [hq, hq, lift_galAut, specMap_comp_assoc₂, specMap_comp_assoc₂]
    congr 2
    exact RingHom.ext (hρ s)
  refine ⟨⟨(j.restrictScalars k).comp ι, q.symm ≪≫ h.path, f.toMonoidHom.comp ρ, fun s Y y y' hy => ?_,
    f.continuous.comp hc, f.surjective.comp hs, Subgroup.ext fun s => ?_, fun s σ => ?_⟩, ?_⟩
  · obtain rfl : y' = (galAut _ G.η s).hom.app Y y := fibre_point_ext hy
    exact congr($(Compare.trans_conj (hact s) (hf (ρ s))).hom.app Y y)
  · rw [Compare.mem_kernel_iff e]
    exact f.map_eq_one_iff.trans (AlgEquiv.ext_iff.trans (forall_congr' fun x => hj s x x))
  · change Above (f (ρ s)) σ ↔ _
    rw [hf, h.above_iff h, FunctionField₂.constantProjection_eq_iff]
    exact forall_congr' fun y => hj s _ _
  · exact fun Y y L _ _ _ c hc => (values_extend _ _ q (hq Y) (fun z => h.path_const z L c hc) y :)

theorem exists_fibre_iso₂ (u : C ≅ C') {T T' : Scheme.{0}} (w : T' ⟶ T) [IsIso w] {x : T ⟶ C.left} {x' : T' ⟶ C'.left}
    (h : w ≫ x ≫ u.hom.left = x') : ∃ r : coverPullback u ⋙ fib x ≅ fib x',
      ∀ Y (y : (fib x).obj ((coverPullback u).obj Y)), lft (r.hom.app Y y) = w ≫ lft y := by
  have iff {Y : Cover C'} (y : T ⟶ Y.obj.left) : y ≫ Y.obj.hom ≫ u.inv.left = x ↔ (w ≫ y) ≫ Y.obj.hom = x' := by
    rw [comp_inv_left_eq_iff, ← h, Category.assoc, cancel_epi]
  exact ⟨NatIso.ofComponents (fun Y => Equiv.toIso
    { toFun y := mkFib _ ((iff _).1 (lift_comp_coverHom y))
      invFun y := mkFib _ ((iff (inv w ≫ lft y)).2 (by rw [IsIso.hom_inv_id_assoc, lift_comp_coverHom]))
      left_inv _ := fibre_point_ext (IsIso.inv_hom_id_assoc _ _)
      right_inv _ := fibre_point_ext (IsIso.hom_inv_id_assoc _ _) }) fun _ => rfl, fun _ _ => rfl⟩

variable {P : Comparison G ξ} {P' : Comparison G' ξ'} (hP : FixesConstants P) (hP' : FixesConstants P') {u : C ≅ C'}
include hP hP'

theorem exists_path {α : FieldIso D D'} (hu : OnFunctions G G' u α.base) (const : ∀ c, α.lift (P.ι c) = P'.ι c) :
    ∃ q, Above q 1 ∧ ∀ s, inducedOnPi1 u q (P.φ s) = P'.φ (α.galois s) := by
  have : IsIso (CommRingCat.ofHom α.lift.toRingHom) := α.lift.toCommRingCatIso.isIso_hom
  obtain ⟨r, hr⟩ := exists_fibre_iso₂ u (sp α.lift.toRingHom) (x := sp (algebraMap D.F D.Ω) ≫ G.η)
    (x' := sp (algebraMap D'.F D'.Ω) ≫ G'.η) <| by
      rw [← hu, Category.assoc, specMap_comp_assoc₂, specMap_comp_assoc₂]
      exact congrArg (sp · ≫ _) (RingHom.ext α.lift_algebraMap)
  let a := Functor.isoWhiskerLeft (coverPullback u) P.path ≪≫ fibreCoverPullback u ξ
  obtain ⟨q, hq⟩ : ∃ q : fibre (ξ ≫ u.hom) ≅ fibre ξ', ∀ Y y,
      q.hom.app Y (a.hom.app Y y) = P'.path.hom.app Y (r.hom.app Y y) :=
    ⟨a.symm ≪≫ r ≪≫ P'.path, fun Y y => congr($(a.self_symm_id_assoc (r ≪≫ P'.path)).hom.app Y y)⟩
  refine ⟨q, fun Y y L _ _ _ c hc => ?_, fun s => ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ z, a.hom.app Y z = y := (a.app Y).toEquiv.surjective y
    have linear : Y.obj.hom ≫ C'.hom = (Y.obj.hom ≫ u.inv.left) ≫ C.hom := by rw [Category.assoc, Over.w]
    rw [hq, spec_one_eq_id, Category.id_comp]
    refine specMap_cancel₂ _ ((hP' Y _ L c hc).trans ((congrArg (· ≫ c) (hr Y y)).trans ((Category.assoc _ _ _).trans ?_)))
    refine (congrArg (_ ≫ ·) (hP ((coverPullback u).obj Y) y L c (hc.trans linear))).symm.trans ((specMap_comp_assoc₂ _ _ _).trans ?_)
    exact congrArg (sp · ≫ _) (RingHom.ext const)
  · ext Y y
    obtain ⟨y, rfl⟩ : ∃ z, q.hom.app Y (a.hom.app Y z) = y := ((a ≪≫ q).app Y).toEquiv.surjective y
    let y' := (galAut D.Ω G.η s).hom.app ((coverPullback u).obj Y) y
    have left : (inducedOnPi1 u q (P.φ s)).hom.app Y (q.hom.app Y (a.hom.app Y y)) = q.hom.app Y (a.hom.app Y y') := by
      have back : q.inv.app Y (q.hom.app Y (a.hom.app Y y)) = a.hom.app Y y := congr($(q.hom_inv_id_app Y) _)
      exact congrArg (fun z => q.hom.app Y ((fibreCoverPullback u ξ).hom.app Y z))
        ((congrArg (fun z => (P.φ s).hom.app _ ((fibreCoverPullback u ξ).inv.app Y z)) back).trans (P.φ_apply s _ y y' rfl))
    have moved : lft (r.hom.app Y y') = sp (α.galois s : D'.Ω →+* D'.Ω) ≫ lft (r.hom.app Y y) := by
      refine (hr Y y').trans ((specMap_comp_assoc₂ _ _ _).trans (.symm ((congrArg (_ ≫ ·) (hr Y y)).trans ?_)))
      exact (specMap_comp_assoc₂ _ _ _).trans (congrArg (sp · ≫ _) (RingHom.ext (α.galois_apply s)))
    exact left.trans ((hq Y y').trans ((P'.φ_apply _ Y _ _ moved).symm.trans (congrArg _ (hq Y y).symm)))

variable [CharZero k] (hC' : IsSmoothCurve C')
include hC'

theorem exists_fieldIso {q : fibre (ξ ≫ u.hom) ≅ fibre ξ'} (hq : Above q 1) :
    ∃ α : FieldIso D D', OnFunctions G G' u α.base ∧ (∀ c, α.lift (P.ι c) = P'.ι c) ∧
      ∀ s, inducedOnPi1 u q (P.φ s) = P'.φ (α.galois s) := by
  obtain ⟨e, hu⟩ := exists_onFunctions G G' hC' u
  obtain ⟨α, rfl, const⟩ := FieldIso.exists_extension_matching_constants e P.ι P'.ι
  obtain ⟨r, hr, induced⟩ := exists_path hP hP' hu const
  obtain ⟨δ, hδ, rfl⟩ := exists_loop hr hq
  obtain ⟨t, rfl⟩ := P'.surjective δ
  exact ⟨α.twist t, hu, fun c => (congrArg t (const c)).trans ((P'.above_iff t 1).1 hδ c), fun s => by
    rw [inducedOnPi1_trans, induced, α.galois_twist, map_mul, map_mul, map_inv]⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Uniqueness
