import Gln.AnabelianGeometry.SectionConjecture.Jacobians.AbelTheoremDivisors
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.NoRationalCurves

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj Polynomial MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative IntermediateField

namespace Abel

def along {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L] (e : F →ₐ[K] L) : specOver K L ⟶ specOver K F :=
  Over.homMk (spec (e : F →+* L)) (by
    change spec _ ≫ spec _ = spec _
    rw [spec_comp, e.comp_algebraMap])

instance instIsCommMonObjOverSchemeSpecOfX_anabelianGeometry {K : Type} [Field K] (A : AbelianVariety K) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

theorem comp_prod {K : Type} [Field K] {A : AbelianVariety K} {S T : Over (Spec (.of K))} (g : S ⟶ T) {I : Type} [Fintype I] (x : I → (T ⟶ A.X)) :
    g ≫ ∏ i, x i = ∏ i, g ≫ x i :=
  map_prod (MonoidHom.mk' (fun z : T ⟶ A.X => g ≫ z) (MonObj.comp_mul g)) x _

variable {K κ F L : Type} [Field K] [Field κ] [CharZero κ] [IsAlgClosed κ] [Field F] [Field L] [Algebra K κ] [Algebra κ F] [Algebra K F] [IsScalarTower K κ F]
  [Algebra κ L] [Algebra K L] [IsScalarTower K κ L] {A : AbelianVariety K}

theorem value_prod (hv : StValue) (hL : Fn κ L) (W : Pl κ L) {I : Type} (T : Finset I) (x : I → (specOver K L ⟶ A.X)) (y : I → (specOver K κ ⟶ A.X))
    (h : ∀ i, Value (x i).left W (y i).left) : Value (∏ i ∈ T, x i).left W (∏ i ∈ T, y i).left := by
  induction T using Finset.cons_induction with
  | empty =>
    have h1 : const L (1 : specOver K κ ⟶ A.X) = 1 := MonObj.comp_one _
    rw [Finset.prod_empty, Finset.prod_empty, ← h1]
    exact hv.const κ L hL A.X.left _ W
  | cons i T hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (hv.mul κ L hL K A _ _ W _ _ (h i) ih).1

theorem sum_zeros (hv : StValue) (hd : StDivisor) (hF : Fn κ F) (hL : Fn κ L) {x : specOver K F ⟶ A.X} {s : DivHom κ F A} (hs : IsSum x s)
    {f : F} {D : Div κ F} (hD : IsDiv f D) (hf : Transcendental κ f) {u : L} (hu : Transcendental κ u) {I : Type} [Fintype I] (e : I → F →ₐ[κ] L)
    (he : Function.Injective e) (heu : ∀ i, e i f = u) (hI : Fintype.card I = Module.finrank κ⟮f⟯ F) {c : Spec (.of κ) ⟶ A.X.left}
    (hc : (∏ i, along ((e i).restrictScalars K) ≫ x).left = spec (algebraMap κ L) ≫ c) : (s (ofAdd (D.filter fun V => 0 < D V))).left = c := by
  obtain ⟨W, hW⟩ := exists_zero hu
  let r : I → Pl κ F := fun i => ⟨W.1.comap (e i : F →+* L), fun a => by simpa using W.2.1 a, fun h => hW (by
    have : f⁻¹ ∈ W.1.comap (e i : F →+* L) := h ▸ ValuationSubring.mem_top _
    simpa [heu] using this)⟩
  rw [← hd.fibre κ F hF f D L u W I e r hL hD hf he heu hI (val_lt_one hW) fun _ => rfl, ofAdd_sum, map_prod]
  have h1 := value_prod hv hL W Finset.univ (fun i => along ((e i).restrictScalars K) ≫ x) (fun i => s (ofAdd (Finsupp.single (r i) 1))) fun i => by
    have := hv.comap κ F hF κ L hL (RingHom.id κ) (e i) A.X.left x.left _ (r i) W (e i).commutes rfl (hs (r i))
    rw [show spec (RingHom.id κ) = 𝟙 _ from Spec.map_id _, Category.id_comp] at this
    exact this
  obtain ⟨y, hy⟩ := hv.unique κ L hL K A.X (∏ i, along ((e i).restrictScalars K) ≫ x) W
  exact ((hy _).1 h1).trans ((hy c).1 (hc ▸ hv.const κ L hL A.X.left c W)).symm

omit [CharZero κ] [IsAlgClosed κ] [Algebra κ F] [IsScalarTower K κ F] [IsScalarTower K κ L] in
theorem trace_const (hc : StConstants) {M : Type} [Field M] [Algebra K M] [Algebra κ M] [IsScalarTower K κ M] [Algebra M F] [Algebra M L] [IsScalarTower K M F]
    [IsScalarTower K M L] [IsScalarTower κ M L] [IsGalois M L] [Fintype (F →ₐ[M] L)] (j : RatFunc κ ≃ₐ[κ] M) (x : specOver K F ⟶ A.X) :
    ∃ c : Spec (.of κ) ⟶ A.X.left, (∏ e : F →ₐ[M] L, along (e.restrictScalars K) ≫ x).left = spec (algebraMap κ L) ≫ c := by
  obtain ⟨y, hy⟩ := (hc.point K M L A.X).2 (∏ e : F →ₐ[M] L, along (e.restrictScalars K) ≫ x) inferInstance fun t => by
    change (along ((t : L →ₐ[M] L).restrictScalars K) ≫ _).left = _
    rw [comp_prod]
    congr 1
    refine Fintype.prod_equiv (AlgEquiv.arrowCongr .refl t) _ _ fun e => ?_
    rw [← Category.assoc]
    congr 1
    exact Over.OverMorphism.ext (spec_comp _ _)
  obtain ⟨c, h⟩ := const_of_rational j A y
  refine ⟨c, ?_⟩
  rw [← hy]
  change spec (algebraMap M L) ≫ y.left = _
  rw [h, ← Category.assoc, spec_comp, ← IsScalarTower.algebraMap_eq]

end Abel
open Abel

theorem abel (hv : StValue) (hd : StDivisor) (hc : StConstants) : StAbel := by
  intro κ F _ _ _ _ _ hF K _ _ _ _ A x s hs D h0
  obtain ⟨f, hD⟩ := (hd.principal κ F hF D).1.1 h0
  by_cases hf : IsAlgebraic κ f
  · rw [(hd.div κ F hF f hD.1).unique hD (isDiv_zero hD.1 hf)]
    exact map_one s
  have := finite_adjoin hF hf
  have : CharZero κ⟮f⟯ := algebraRat.charZero _
  obtain ⟨L, _, _, _, _, _, _, hI⟩ := exists_closure κ⟮f⟯ F
  let : Algebra κ L := ((algebraMap F L).comp (algebraMap κ F)).toAlgebra
  let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower κ F L := .of_algebraMap_eq' rfl
  have : IsScalarTower K κ L := .of_algebraMap_eq fun a => congrArg (algebraMap F L) (IsScalarTower.algebraMap_apply K κ F a)
  have := IsScalarTower.of_algebraMap_eq (R := κ) (S := κ⟮f⟯) (A := L) fun a => by
    rw [IsScalarTower.algebraMap_apply κ⟮f⟯ F L, ← IsScalarTower.algebraMap_apply κ κ⟮f⟯ F]; rfl
  let : Algebra K κ⟮f⟯ := ((algebraMap κ κ⟮f⟯).comp (algebraMap K κ)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := K) (S := κ) (A := κ⟮f⟯) rfl
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := κ⟮f⟯) (A := F) fun a => IsScalarTower.algebraMap_apply K κ F a
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := κ⟮f⟯) (A := L) fun a => by
    rw [IsScalarTower.algebraMap_apply κ⟮f⟯ F L, ← IsScalarTower.algebraMap_apply K κ⟮f⟯ F]; rfl
  have hL := fn_of_finite hF L
  obtain ⟨c, h⟩ := trace_const (L := L) hc (RatFunc.algEquivOfTranscendental f hf) x
  rw [Nat.card_eq_fintype_card] at hI
  have hu : Transcendental κ (algebraMap F L f) := (transcendental_algebraMap_iff (algebraMap F L).injective).2 hf
  have he : ∀ e : F →ₐ[κ⟮f⟯] L, e.restrictScalars κ f = algebraMap F L f := fun e =>
    (e.commutes (AdjoinSimple.gen κ f)).trans (IsScalarTower.algebraMap_apply κ⟮f⟯ F L _)
  have h1 := sum_zeros hv hd hF hL hs hD hf hu _ (AlgHom.restrictScalars_injective κ) he hI h
  have h2 := sum_zeros hv hd hF hL hs (isDiv_inv hD) (fun a => hf (IsAlgebraic.inv_iff.1 a)) (u := (algebraMap F L f)⁻¹) (fun a => hu (IsAlgebraic.inv_iff.1 a)) _
    (AlgHom.restrictScalars_injective κ) (fun e => by rw [map_inv₀, he]) (by rw [adjoin_inv]; exact hI) h
  have h3 := Over.OverMorphism.ext (h1.trans h2.symm)
  rw [sub_eq_iff_eq_add.1 (zeros_sub_poles D), ofAdd_add, s.map_mul] at h3
  exact mul_eq_right.1 h3

end SectionsAndComplements.Jac
