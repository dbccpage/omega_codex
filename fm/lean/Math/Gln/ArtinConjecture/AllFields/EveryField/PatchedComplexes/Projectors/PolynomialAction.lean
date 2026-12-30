import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.Retracts
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.HomotopyOperators
noncomputable section
namespace ArtinAllFields.EF.Sh.OperatorProjectors
open CategoryTheory IsLocalRing Polynomial
open ArtinAllFields.OperatorCalculus hiding Cx
open HomologicalComplex hiding X eval
variable {A B C H H' : Type} {κ : Type*} [CommRing A] [CommRing B] [CommRing C] [AddCommGroup H] [Module C H] [AddCommGroup H'] [Module C H']
  (g : B →+* C) (j : ℤ) {Y Z P : ArtinAllFields.OperatorCalculus.Cx B}

def HAt (Y : ArtinAllFields.OperatorCalculus.Cx B) : ModuleCat C := ((tens g).cx.obj Y).homology j

def hm (f : Y ⟶ Z) : HAt g j Y →ₗ[C] HAt g j Z := (homologyMap ((tens g).cx.map f) j).hom

theorem homologyMapAt_comp (f : Y ⟶ Z) (k : Z ⟶ P) (h) : hm g j (f ≫ k) h = hm g j k (hm g j f h) := by
  rw [hm, Functor.map_comp, homologyMap_comp]; rfl

theorem homologyMapAt_id (h) : hm g j (𝟙 Y) h = h := by rw [hm, CategoryTheory.Functor.map_id, homologyMap_id]; rfl

theorem homologyMapAt_eq_of_homotopic {f k : Y ⟶ Z} (h : ArtinAllFields.OperatorCalculus.Htpy f k) : hm g j f = hm g j k :=
  congrArg ModuleCat.Hom.hom (((tens g).F.mapHomotopy h.some).homologyMap_eq j)

def hAlg (Y : ArtinAllFields.OperatorCalculus.Cx C) : End Y →ₐ[C] Module.End C (Y.homology j) := .ofLinearMap
  { toFun f := (homologyMap f j).hom
    map_add' f k := congrArg ModuleCat.Hom.hom (homologyMap_add f k j)
    map_smul' c f := congrArg ModuleCat.Hom.hom (ShortComplex.homologyMap_smul ((shortComplexFunctor _ _ j).map f) c) }
  (congrArg ModuleCat.Hom.hom (homologyMap_id Y j)) fun f k => congrArg ModuleCat.Hom.hom (homologyMap_comp k f j)

def hr (Y : ArtinAllFields.OperatorCalculus.Cx B) : End Y →+* Module.End C (HAt g j Y) :=
  (hAlg j _).toRingHom.comp (RingHom.mk' ((tens g).cx.mapEnd Y) fun _ _ => (tens g).cx.map_add)

theorem hr_algebraMap₂ (b : B) : hr g j Y (algebraMap _ _ b) = algebraMap _ _ (g b) :=
  (congrArg (hAlg j _) (((tens g).coeffComplex_map_smul b (𝟙 Y)).trans (congrArg _ ((tens g).cx.map_id Y)))).trans ((hAlg j _).commutes (g b))

theorem hr_aeval_eq_aeval_map (f : End Y) (Q : B[X]) : hr g j Y (aeval f Q) = aeval (hr g j Y f) (Q.map g) :=
  map_aeval_eq_aeval_map (RingHom.ext fun b => (hr_algebraMap₂ g j b).symm) Q f

def act (a : κ → Module.End C H) : FreeAlgebra B κ →+* Module.End C H :=
  letI := Algebra.compHom (Module.End C H) g
  (FreeAlgebra.lift B a).toRingHom

variable {a : κ → Module.End C H} {a' : κ → Module.End C H'}

@[simp] theorem act_ι (k) : act g a (.ι B k) = a k := by simp [act]
@[simp] theorem act_alg (b) : act g a (algebraMap B _ b) = algebraMap _ _ (g b) :=
  letI := Algebra.compHom (Module.End C H) g
  (FreeAlgebra.lift B a).commutes b

theorem act_aeval (k) (Q : B[X]) : act g a (aeval (FreeAlgebra.ι B k) Q) = aeval (a k) (Q.map g) := by
  rw [map_aeval_eq_aeval_map (φ := g) (RingHom.ext fun b => (act_alg g b).symm), act_ι]

theorem act_homologyMapAt (T : κ → End Y) (w) : act g (fun k => hm g j (T k)) w = hr g j Y (FreeAlgebra.lift B T w) := by
  induction w with
  | grade0 b => rw [act_alg, AlgHom.commutes, hr_algebraMap₂]
  | grade1 k => rw [act_ι, FreeAlgebra.lift_ι_apply]; rfl
  | _ x y h k => simp only [map_mul, map_add, h, k]

theorem act_map (φ : H →ₗ[C] H') (e : ∀ k h, φ (a k h) = a' k (φ h)) (w h) : φ (act g a w h) = act g a' w (φ h) := by
  induction w generalizing h <;> simp [*]

theorem aeval_map (φ : H →ₗ[C] H') {f : Module.End C H} {f' : Module.End C H'} (e : ∀ h, φ (f h) = f' (φ h)) (Q : C[X]) (h) : φ (aeval f Q h) = aeval f' Q (φ h) := by
  simpa only [act_aeval, Polynomial.map_id] using act_map (.id C) φ (fun _ : Unit => e) (aeval (FreeAlgebra.ι C ()) Q) h

theorem aeval_eigen {f : Module.End C H} {h b} (e : f h = g b • h) (Q : B[X]) : aeval f (Q.map g) h = g (Q.eval b) • h := by
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul e, eval_map_apply]

variable (a a') in
def Eqv : Prop := ∃ e : H ≃ₗ[C] H', ∀ k h, e (a k h) = a' k (e h)

theorem Eqv.symm : Eqv a a' → Eqv a' a := fun ⟨e, c⟩ => ⟨e.symm, fun k h => e.injective (by simp [c])⟩

theorem Eqv.trans {H'' : Type} [AddCommGroup H''] [Module C H''] {a'' : κ → Module.End C H''} : Eqv a a' → Eqv a' a'' → Eqv a a'' :=
  fun ⟨e, c⟩ ⟨f, d⟩ => ⟨e.trans f, by simp [c, d]⟩

theorem eqv_homologyMap_of_homotopyEquivalence {Y Z : ArtinAllFields.OperatorCalculus.Cx C} {f : Y ⟶ Z} (h : IsHomotopyEquivalence f) {T : κ → _} {U} (c : Carries f T U) :
    Eqv (fun k => (homologyMap (T k) j).hom) fun k => (homologyMap (U k) j).hom := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨(e.toHomologyIso j).toLinearEquiv, fun k h => ?_⟩
  have := congr((homologyMap $(c k) j).hom h)
  rwa [homologyMap_comp, homologyMap_comp] at this

theorem eqv_nat {𝒞 : Type*} [Category 𝒞] {Φ Ψ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx C} (e : Φ ≅ Ψ) {V : 𝒞} (T : κ → (V ⟶ V)) :
    Eqv (fun k => (homologyMap (Φ.map (T k)) j).hom) fun k => (homologyMap (Ψ.map (T k)) j).hom :=
  eqv_homologyMap_of_homotopyEquivalence j ⟨.ofIso (e.app V), rfl⟩ fun _ => e.hom.naturality _

theorem isog_coeff {φ : B →+* C} (F : Coeff φ) {u} {f : Y ⟶ Z} (h : Isog u f) : Isog (φ u) (F.cx.map f) := by
  obtain ⟨k, ⟨a⟩, ⟨b⟩⟩ := h
  refine ⟨F.cx.map k, ?_, ?_⟩ <;> rw [← F.cx.map_comp, ← F.cx.map_id, ← F.coeffComplex_map_smul]
  exacts [⟨F.F.mapHomotopy a⟩, ⟨F.F.mapHomotopy b⟩]

theorem carries_map {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (Φ : 𝒞 ⥤ 𝒟) {Y Z : 𝒞} {f : Y ⟶ Z} {T : κ → _} {U} (c : Carries f T U) :
    Carries (Φ.map f) (fun k => Φ.map (T k)) fun k => Φ.map (U k) := fun k => by simp only [← Φ.map_comp, c k]

theorem eqv_isog {u} {f : Y ⟶ Z} (h : Isog u f) (un : IsUnit (g u)) {T : κ → _} {U} (c : Carries f T U) :
    Eqv (fun k => hm g j (T k)) fun k => hm g j (U k) := eqv_homologyMap_of_homotopyEquivalence j ((isog_coeff (tens g) h).isHomotopyEquivalence_of_isog_of_isUnit un) (carries_map _ c)

theorem eqv_compl [ArtinSoluble.CA.IsCNL B] {u r} (h : Betti u Y r) (un : IsUnit (g u)) (T : κ → (Y ⟶ Y)) :
    Eqv (fun k => hm g j (T k)) fun k => hm g j ((ArtinAllFields.OperatorCalculus.compl (maximalIdeal B)).cx.map (T k)) := by
  let o : 𝟭 _ ⟶ (ArtinAllFields.OperatorCalculus.compl (maximalIdeal B)).F := ⟨fun M => ModuleCat.ofHom (AdicCompletion.of (maximalIdeal B) M), fun _ _ _ => rfl⟩
  let η := Functor.whiskerRight o (tens g).F
  refine eqv_homologyMap_of_homotopyEquivalence j (ScalarKoszulComplex.isHomotopyEquivalence_map_app_of_betti (tens g) ((ArtinAllFields.OperatorCalculus.compl (maximalIdeal B)).comp (tens g)) η (fun r => ?_) h un)
    fun a => (NatTrans.mapHomologicalComplex η _).naturality (T a)
  have : IsIso (o.app (.of B (Fin r → B))) := (ConcreteCategory.isIso_iff_bijective _).2 <|
    ((AdicCompletion.piEquivFin (maximalIdeal B) r).bijective.of_comp_iff' (AdicCompletion.of (maximalIdeal B) (Fin r → B))).1 <| by
      convert Function.Bijective.piMap fun _ : Fin r => AdicCompletion.of_bijective (maximalIdeal B) B
      funext x; exact (AdicCompletion.piEquivFin_apply ..).trans rfl
  exact (tens g).F.map_isIso (o.app _)

theorem exists_cls (Y : ArtinAllFields.OperatorCalculus.Cx C) (z : Y.d j (j + 1) = 0) : ∃ q : Y.X j →ₗ[C] Y.homology j, Function.Surjective q ∧ Function.Exact (Y.d (j - 1) j).hom q ∧
    ∀ (f : Y ⟶ Y) y, q ((f.f j).hom y) = (homologyMap f j).hom (q y) := by
  let e := (Y.isoHomologyι j (j + 1) (by simp) z).toLinearEquiv
  refine ⟨e.symm.toLinearMap ∘ₗ (Y.pOpcycles j).hom, e.symm.surjective.comp ((ModuleCat.epi_iff_surjective _).1 inferInstance), ?_, fun f y => e.injective ?_⟩
  · refine Function.Exact.comp_injective e.symm ?_ e.symm.injective (map_zero _)
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (.mk _ _ (Y.d_pOpcycles (j - 1) j))).1
      (ShortComplex.exact_of_g_is_cokernel _ (Y.opcyclesIsCokernel (j - 1) j (by simp)))
  · have a (h) : e ((homologyMap f j).hom h) = (opcyclesMap f j).hom (e h) := congr($(homologyι_naturality f j).hom h)
    simp only [a, LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]
    exact congr($(p_opcyclesMap f j).hom y).symm

theorem sub_tens {i} (h : Subsingleton (Y.X i)) : Subsingleton (((tens g).cx.obj Y).X i) :=
  ModuleCat.subsingleton_of_isZero ((tens g).F.map_isZero (ModuleCat.isZero_of_subsingleton (Y.X i)))

end ArtinAllFields.EF.Sh.OperatorProjectors
