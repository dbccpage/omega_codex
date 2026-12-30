import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
noncomputable section
namespace ArtinAllFields.EF.Sh.ScalarKoszulComplex
open CategoryTheory Limits Pretriangulated _root_.ArtinAllFields.OperatorCalculus CochainComplex RingTheory.Sequence
open _root_.ArtinAllFields.OperatorCalculus.Mod (ho htpy_iff)
open HomologicalComplex (single)
open DerivedCategory (Q Qh)
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {A B ι : Type} [CommRing A] [CommRing B] {P Y : ArtinAllFields.OperatorCalculus.Cx A} (j : ℤ)

def kosList : List A → ArtinAllFields.OperatorCalculus.Cx A
  | [] => (single _ _ j).obj (.of A A)
  | a :: l => mappingCone (a • 𝟙 (kosList l))

def coneIso (a : A) (e : P ≅ Y) : mappingCone (a • 𝟙 P) ≅ mappingCone (a • 𝟙 Y) :=
  ⟨mappingCone.map _ _ e.hom e.hom (by simp), mappingCone.map _ _ e.inv e.inv (by simp), by simp [← mappingCone.map_comp, mappingCone.map_id], by simp [← mappingCone.map_comp, mappingCone.map_id]⟩

theorem kosLine_eq [Fintype ι] (r : ι → A) : kosLine r j = kosList j (Finset.univ.toList.map r) := by
  suffices ∀ (K : Kos ι (ModuleCat.{0} A)), K.C = kosList j [] → (∀ i, K.U i = r i • 𝟙 _) → ∀ l,
    ((Kos.cones l).obj K).C = kosList j (l.map r) ∧ ∀ i, ((Kos.cones l).obj K).U i = r i • 𝟙 _ from (this _ rfl (fun _ => rfl) _).1
  intro K a b l
  induction l with
  | nil => exact ⟨a, b⟩
  | cons k l ih =>
    rw [show (Kos.cones (k :: l)).obj K = (Kos.cone k).obj ((Kos.cones l).obj K) from rfl]
    generalize (Kos.cones l).obj K = K at ih
    obtain ⟨C, U, c⟩ := K
    obtain ⟨(rfl : C = _), e⟩ := ih
    obtain rfl : U = fun i => r i • 𝟙 (kosList j (l.map r)) := funext e
    refine ⟨rfl, fun i => HomologicalComplex.hom_ext _ _ fun n => ?_⟩
    dsimp only [Kos.cone]
    simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.map]

def kosMap {φ : A →+* B} (C : Coeff φ) : ∀ l, C.cx.obj (kosList j l) ≅ kosList j (l.map φ)
  | [] => (HomologicalComplex.singleMapHomologicalComplex C.F _ j).app _ ≪≫ (single _ _ j).mapIso C.unit.some
  | a :: l => mappingCone.mapHomologicalComplexIso (a • 𝟙 (kosList j l)) C.F ≪≫
    eqToIso (congrArg (mappingCone ·) ((C.coeffComplex_map_smul a _).trans (congrArg _ (C.cx.map_id _)))) ≪≫ coneIso (φ a) (kosMap C l)

theorem kosLine_map [Fintype ι] {φ : A →+* B} (C : Coeff φ) (r : ι → A) : Nonempty (kosLine (φ ∘ r) j ≅ C.cx.obj (kosLine r j)) := by
  rw [kosLine_eq, kosLine_eq, ← List.map_map]; exact ⟨(kosMap j C _).symm⟩

theorem kos_proj : ∀ l : List A, IsKProjective (kosList j l)
  | [] =>
    have _i (n : ℤ) : Projective (((single _ (.up ℤ) j).obj (ModuleCat.of A A)).X n) := by
      by_cases e : n = j
      exacts [.of_iso (HomologicalComplex.singleObjXIsoOfEq _ _ _ _ e).symm inferInstance, (HomologicalComplex.isZero_single_obj_X _ _ _ _ e).projective]
    isKProjective_of_projective ((single _ _ j).obj (ModuleCat.of A A)) j
  | a :: l =>
    have h := (isKProjective_iff_leftOrthogonal _).1 (kos_proj l)
    (isKProjective_iff_leftOrthogonal _).2 (ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ (HomotopyCategory.mappingCone_triangleh_distinguished (a • 𝟙 (kosList j l))) h h)

theorem kos_res : ∀ l : List A, IsWeaklyRegular A l.reverse → Nonempty (Q.obj (kosList j l) ≅ Q.obj ((single _ _ j).obj (.of A (A ⧸ Ideal.ofList l))))
  | [], _ => ⟨Q.mapIso ((single _ _ j).mapIso (Submodule.quotEquivOfEqBot _ Ideal.ofList_nil).symm.toModuleIso)⟩
  | a :: l, h => by
    rw [List.reverse_cons, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff, show Ideal.ofList l.reverse • (⊤ : Submodule A A) = Ideal.ofList l by simp [Ideal.ofList]] at h
    obtain ⟨e⟩ := kos_res l h.1
    have le : Ideal.ofList l ≤ .ofList (a :: l) := by simp
    have ex : Function.Exact (a • LinearMap.id : Module.End A (A ⧸ Ideal.ofList l)) (Submodule.factor le) := (Submodule.mkQ_surjective _).forall.2 fun x => by
      rw [Submodule.factor_mk, Set.mem_range, (Submodule.mkQ_surjective _).exists, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.ofList_cons, Ideal.mem_span_singleton_sup]
      refine exists_congr fun y => .trans ?_ (eq_comm.trans (Submodule.Quotient.eq (Ideal.ofList l) (x := x) (y := a * y))).symm
      simp [← eq_sub_iff_add_eq', mul_comm]
    have s := (ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero _ _ ex.linearMap_comp_eq_zero) ex h.2 (Submodule.factor_surjective le)).map_of_exact (single _ (.up ℤ) j)
    refine ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (DerivedCategory.mappingCone_triangle_distinguished (a • 𝟙 (kosList j l))) (DerivedCategory.triangleOfSES_distinguished s) e e ?_)⟩
    show Q.map (a • 𝟙 (kosList j l)) ≫ e.hom = e.hom ≫ Q.map ((singleFunctor _ j).map (a • 𝟙 (ModuleCat.of A (A ⧸ Ideal.ofList l))))
    simp only [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    exact congrArg _ (Category.comp_id _).symm

variable {j} {M : Type} [AddCommGroup M] [Module A M]

structure IsRes (ε : P.X j →ₗ[A] M) : Prop where
  free : ∀ i, Module.Free A (P.X i)
  above : ∀ i > j, Subsingleton (P.X i)
  below : ∀ i ≠ j, P.ExactAt i
  exact : Function.Exact (P.d (j - 1) j).hom ε
  surj : Function.Surjective ε

theorem IsRes.spec {ε : P.X j →ₗ[A] M} (h : IsRes ε) : (∀ f g : P ⟶ P, (∀ y, ε ((f.f j).hom y) = ε ((g.f j).hom y)) → Htpy f g) ∧
    ∀ l : List A, IsWeaklyRegular A l.reverse → ((A ⧸ Ideal.ofList l) ≃ₗ[A] M) → Nonempty ((ho A).obj (kosList j l) ≅ (ho A).obj P) := by
  have := h.free
  have : P.IsStrictlyLE j := (P.isStrictlyLE_iff j).2 fun i l => have := h.above i l; ModuleCat.isZero_of_subsingleton _
  have := isKProjective_of_projective P j
  let q : P ⟶ (single _ _ j).obj (.of A M) := HomologicalComplex.mkHomToSingle (ModuleCat.ofHom ε) fun i (e : i + 1 = j) => by
    obtain rfl : i = j - 1 := by omega
    exact ModuleCat.hom_ext h.exact.linearMap_comp_eq_zero
  let σ := (HomologicalComplex.singleObjXSelf (.up ℤ) j (ModuleCat.of A M)).symm.toLinearEquiv
  have qf (y) : (q.f j).hom y = σ (ε y) := by rw [HomologicalComplex.mkHomToSingle_f]; rfl
  have : QuasiIso q := ⟨fun i => by
    obtain rfl | n := eq_or_ne j i; swap
    · exact (quasiIsoAt_iff_exactAt q i (h.below i n.symm)).2 (HomologicalComplex.exactAt_single_obj _ _ _ _ n.symm)
    refine (quasiIsoAt_iff' q (j - 1) j (j + 1) (by simp) (by simp)).2 ((ShortComplex.quasiIso_iff_of_zeros' _
      ((P.isZero_of_isStrictlyLE j (j + 1) (by omega)).eq_of_tgt _ _) rfl rfl).2 ⟨?_, ?_⟩)
    · exact (ShortComplex.moduleCat_exact_iff _).2 fun y e => (h.exact y).1 (σ.map_eq_zero_iff.1 ((qf y).symm.trans e))
    · exact (ModuleCat.epi_iff_surjective _).2 fun z => (σ.surjective.comp h.surj z).imp fun y => (qf y).trans⟩
  let c := DerivedCategory.quotientCompQhIso (ModuleCat.{0} A)
  refine ⟨fun f g e => htpy_iff.2 ((IsKProjective.Qh_map_bijective P _).1 ?_), fun l reg e => ?_⟩
  · have k : Q.map f = Q.map g := by
      rw [← cancel_mono (Q.map q), ← Q.map_comp, ← Q.map_comp]
      exact congrArg _ (HomologicalComplex.to_single_hom_ext (ModuleCat.hom_ext (LinearMap.ext fun y => (qf _).trans ((congrArg σ (e y)).trans (qf _).symm))))
    exact (NatIso.naturality_2 c f).symm.trans (k ▸ NatIso.naturality_2 c g)
  have := kos_proj j l
  have k : Qh.obj ((ho A).obj (kosList j l)) ≅ Qh.obj ((ho A).obj P) :=
    c.app _ ≪≫ (kos_res j l reg).some ≪≫ Q.mapIso ((single _ _ j).mapIso e.toModuleIso) ≪≫ (asIso (Q.map q)).symm ≪≫ (c.app _).symm
  obtain ⟨a, ha⟩ := (IsKProjective.Qh_map_bijective (kosList j l) _).2 k.hom
  obtain ⟨b, hb⟩ := (IsKProjective.Qh_map_bijective P _).2 k.inv
  exact ⟨a, b, (IsKProjective.Qh_map_bijective (kosList j l) _).1 (by simp [ha, hb]), (IsKProjective.Qh_map_bijective P _).1 (by simp [ha, hb])⟩

theorem IsRes.flat [Fintype ι] {I : Ideal A} {ε : P.X j →ₗ[A] A ⧸ I} (h : IsRes ε) {φ : A →+* B} (fl : φ.Flat) {r : ι → B}
    (reg : IsWeaklyRegular B (Finset.univ.toList.map r).reverse) (e : Ideal.span (Set.range r) = I.map φ) :
    Nonempty ((ho B).obj (kosLine r j) ≅ (ho B).obj ((tens φ).cx.obj P)) := by
  let _ := φ.toAlgebra
  have k : IsRes (P := (tens φ).cx.obj P) (j := j) (ε.baseChange B) :=
    ⟨fun i => have := h.free i; inferInstanceAs (Module.Free B (TensorProduct A B (P.X i))),
      fun i l => have := h.above i l; inferInstanceAs (Subsingleton (TensorProduct A B (P.X i))),
      fun i n => OperatorSummand.exactAt_tens fl (h.below i n), lTensor_exact B h.exact h.surj, LinearMap.lTensor_surjective B h.surj⟩
  rw [kosLine_eq]
  exact k.spec.2 _ reg (Submodule.quotEquivOfEq _ _ (.trans (congrArg Ideal.span (by ext; simp)) e) ≪≫ₗ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).toLinearEquiv)

variable {L : Type} [Field L]

theorem rank_cone {P : ArtinAllFields.OperatorCalculus.Cx L} {f : P ⟶ P} (h : f = 0) (i : ℤ) :
    Module.rank L ((mappingCone f).homology i) = Module.rank L (P.homology (i + 1)) + Module.rank L (P.homology i) := by
  subst h
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{0} L) (.up ℤ) 0
  let T := mappingCone.triangleh (0 : P ⟶ P)
  have t : T ∈ distTriang _ := HomotopyCategory.mappingCone_triangleh_distinguished _
  have z (i : ℤ) : (H.shift i).map T.mor₁ = 0 := (congrArg (H.shift i).map ((ho L).map_zero P P)).trans (Functor.map_zero ..)
  have e (P : ArtinAllFields.OperatorCalculus.Cx L) (i : ℤ) : Module.rank L ((H.shift i).obj ((ho L).obj P)) = Module.rank L (P.homology i) :=
    ((HomotopyCategory.homologyFunctorFactors _ _ i).app P).toLinearEquiv.rank_eq
  have := LinearMap.rank_eq_of_surjective ((ModuleCat.epi_iff_surjective _).1 ((H.homologySequence_exact₁ T t i _ rfl).epi_f (z _)))
  rw [← e, ← e, ← e]
  exact this.trans (congrArg _ ((LinearEquiv.ofEq _ _ (H.homologySequence_exact₃ T t i _ rfl).moduleCat_range_eq_ker).rank_eq.symm.trans
    (rank_range_of_injective _ ((ModuleCat.mono_iff_injective _).1 ((H.homologySequence_exact₂ T t i).mono_g (z _))))))

theorem choose_le_rank (n k : ℕ) : n.choose k ≤ Module.rank L ((kosList j (.replicate n (0 : L))).homology (j - k)) := by
  induction n generalizing k with
  | zero =>
    cases k; swap; simp
    rw [Nat.cast_zero, sub_zero]
    exact le_trans (by simp) (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) j (ModuleCat.of L L)).toLinearEquiv.rank_eq.ge
  | succ n ih =>
    rw [List.replicate_succ, kosList, rank_cone (zero_smul ..)]
    cases k with
    | zero => exact le_add_left (le_trans (by simp) (ih 0))
    | succ k => rw [Nat.choose_succ_succ, Nat.cast_add, show j - (k + 1 : ℕ) + 1 = j - k by omega]; exact add_le_add (ih _) (ih _)

theorem finite_homology {P : ArtinAllFields.OperatorCalculus.Cx L} {i r} (h : RankAt (.id L) (𝟙 P) i r) : Module.Finite L (P.homology i) := by
  obtain ⟨a, b, s, t, e⟩ := Mod.rank_one Function.surjective_id h
  simp only [Mod.Sm, (RingHom.injective_iff_ker_eq_bot (RingHom.id L)).1 Function.injective_id, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at e
  let f := (P.iCycles i ≫ s).hom
  have := Module.Finite.equiv f.quotKerEquivRange.symm
  have k : (𝟙 _ - P.iCycles i ≫ a ≫ P.toCycles _ i) ≫ P.iCycles i = (P.iCycles i ≫ s) ≫ t := by simp [← e]
  refine .of_surjective ((LinearMap.ker f).liftQ (P.homologyπ i).hom fun x (z : f x = 0) => ?_)
    (.of_comp (g := Submodule.Quotient.mk) ((ModuleCat.epi_iff_surjective (P.homologyπ i)).1 inferInstance))
  have o : (𝟙 _ - P.iCycles i ≫ a ≫ P.toCycles _ i).hom x = 0 :=
    (map_eq_zero_iff _ ((ModuleCat.mono_iff_injective (P.iCycles i)).1 inferInstance)).1 (congr($(k).hom x).trans ((congrArg t.hom z).trans (map_zero _)))
  have k : P.homologyπ i = (𝟙 _ - P.iCycles i ≫ a ≫ P.toCycles _ i) ≫ P.homologyπ i := by simp
  exact congr($(k).hom x).trans ((congrArg (P.homologyπ i).hom o).trans (map_zero _))

set_option backward.isDefEq.respectTransparency true in
open HomologicalComplex in
theorem rank_le_genEig {P Y : ArtinAllFields.OperatorCalculus.Cx L} {T : ι → (Y ⟶ Y)} {t : ι → L} {f : P ⟶ Y} {g} (e : Htpy (f ≫ g) (𝟙 _)) (h : ∀ a, Htpy ((t a • 𝟙 P) ≫ f) (f ≫ T a)) (i) :
    Module.rank L (P.homology i) ≤ Module.rank L (genEig Y T t i) := by
  have e := e.some.homologyMap_eq i
  rw [homologyMap_comp, homologyMap_id] at e
  refine (rank_range_of_injective (homologyMap f i).hom ((ModuleCat.mono_iff_injective _).1 (mono_of_mono_fac e))).ge.trans (Submodule.rank_mono (le_iInf fun a => ?_))
  rintro _ ⟨x, rfl⟩
  have k := (h a).some.homologyMap_eq i
  rw [Linear.smul_comp, Category.id_comp, homologyMap_comp, show homologyMap (t a • f) i = t a • homologyMap f i from ShortComplex.homologyMap_smul (a := t a) (φ := (shortComplexFunctor _ (.up ℤ) i).map f)] at k
  exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 congr($(k.symm).hom x))

end ArtinAllFields.EF.Sh.ScalarKoszulComplex
