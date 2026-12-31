import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LayerDefs
noncomputable section
namespace ArtinAllFields.Tr.IwasawaLayers
open CategoryTheory Limits MonoidalCategory HomologicalComplex
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] {H H₁ H₂ H₃ : ℤ → ModuleCat.{0} A} {I N : Ideal A} {a : A} {d : ℤ}

def IsConcentratedCyclic (H : ℤ → ModuleCat.{0} A) (d : ℤ) (I : Ideal A) : Prop := (∀ i ≠ d, Subsingleton (H i)) ∧ Nonempty (H d ≃ₗ[A] A ⧸ I)
def IsLongExactSequence (H₁ H₂ H₃ : ℤ → ModuleCat.{0} A) (u : ∀ i, H₁ i → H₂ i) : Prop := ∃ (v : ∀ i, H₂ i →ₗ[A] H₃ i) (δ : ∀ i, H₃ i →ₗ[A] H₁ (i + 1)),
  ∀ i, Function.Exact (u i) (v i) ∧ Function.Exact (v i) (δ i) ∧ Function.Exact (δ i) (u (i + 1))

theorem IsConcentratedCyclic.congr (h : IsConcentratedCyclic H d I) (e : ∀ i, H₁ i ≅ H i) : IsConcentratedCyclic H₁ d I :=
  ⟨fun i ne => (e i).toLinearEquiv.toEquiv.subsingleton_congr.2 (h.1 i ne), h.2.map (e d).toLinearEquiv.trans⟩

theorem inj_of {X Y Z : ModuleCat.{0} A} {f : X →ₗ[A] Y} {g : Y →ₗ[A] Z} (h : Function.Exact f g) (s : Subsingleton X) : Function.Injective g :=
  (injective_iff_map_eq_zero _).2 fun y e => by obtain ⟨x, rfl⟩ := (h y).1 e; rw [s.elim x 0, map_zero]

theorem IsConcentratedCyclic.quot (h : IsConcentratedCyclic H d I) (l : IsLongExactSequence H H H₃ fun _ x => a • x) (r : Reg I a) : IsConcentratedCyclic H₃ d (I ⊔ .span {a}) := by
  obtain ⟨z, ⟨e⟩⟩ := h
  obtain ⟨v, δ, l⟩ := l
  have reg (i) : IsSMulRegular (H i) a := by
    rcases eq_or_ne i d with rfl | ne
    exacts [(e.isSMulRegular_congr a).2 (reg_iff.2 r), fun _ _ _ => (z i ne).elim ..]
  have s (i) : Function.Surjective (v i) := fun x => ((l i).2.1 x).1 ((reg _).right_eq_zero_of_smul ((l i).2.2.apply_apply_eq_zero x))
  refine ⟨fun i ne => have := z i ne; (s i).subsingleton, ⟨((v d).quotKerEquivOfSurjective (s d)).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ ?_ ≪≫ₗ
    QuotSMulTop.congr a e ≪≫ₗ quotEquiv I a⟩⟩
  ext x; simp [(l d).1 x, Submodule.mem_smul_pointwise_iff_exists]

theorem IsConcentratedCyclic.shift (h : IsConcentratedCyclic H₁ (d + 1) I) {u} (l : IsLongExactSequence H₁ H₂ H₃ u) (z : ∀ i, Subsingleton (H₂ i)) : IsConcentratedCyclic H₃ d I :=
  let ⟨_, δ, l⟩ := l
  .congr (H := fun i => H₁ (i + 1)) ⟨fun i ne => h.1 _ (by omega), h.2⟩ fun i =>
    (LinearEquiv.ofBijective (δ i) ⟨inj_of (l i).2.1 (z i), fun x => ((l i).2.2 x).1 ((z _).elim ..)⟩).toModuleIso

def Nil (a : A) (X : ModuleCat.{0} A) : Prop := ∀ x : X, ∃ n : ℕ, a ^ n • x = 0
theorem Nil.zero {X : ModuleCat.{0} A} (h : Nil a X) (r : IsSMulRegular X a) : Subsingleton X :=
  subsingleton_of_forall_eq 0 fun x => let ⟨n, e⟩ := h x; (r.pow n).right_eq_zero_of_smul e

variable (C : CochainComplex (ModuleCat.{0} A) ℤ) {E X Y Z : ModuleCat.{0} A}

def tens : ModuleCat.{0} A ⥤ CochainComplex (ModuleCat.{0} A) ℤ where
  obj X := (((tensoringLeft _).obj X).mapHomologicalComplex _).obj C
  map f := (NatTrans.mapHomologicalComplex ((tensoringLeft _).map f) _).app C
  map_id X := by ext1 i; exact id_whiskerRight X (C.X i)
  map_comp f g := by ext1 i; exact comp_whiskerRight f g (C.X i)
def TensorHomology (X : ModuleCat.{0} A) (i : ℤ) : ModuleCat.{0} A := ((tens C).obj X).homology i
def IsFlat : Prop := ∀ i, Projective (C.X i)

theorem homology_smul (i) : ⇑(homologyMap (a • 𝟙 C) i).hom = fun x => a • x := by
  rw [show homologyMap (a • 𝟙 C) i = _ from ShortComplex.homologyMap_smul (𝟙 (C.sc i)) a, ShortComplex.homologyMap_id]; rfl
theorem tens_smul : (tens C).map (a • 𝟙 X) = a • 𝟙 _ := by
  ext1 i; exact (MonoidalLinear.smul_whiskerRight a (𝟙 X) (C.X i)).trans (by rw [id_whiskerRight]; rfl)

theorem ex {S : ShortComplex (ModuleCat.{0} A)} (h : S.Exact) : Function.Exact S.f.hom S.g.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 h

theorem les_mappingCone_smul (a : A) (X) : IsLongExactSequence (TensorHomology C X) (TensorHomology C X) (TensorHomology (CochainComplex.mappingCone (a • 𝟙 C)) X) fun _ x => a • x := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} A)
  have e := CochainComplex.mappingCone.mapHomologicalComplexIso (a • 𝟙 C) ((tensoringLeft _).obj X)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at e
  let T := CochainComplex.mappingCone.triangle (a • 𝟙 ((tens C).obj X))
  let T' := Pretriangulated.Triangle.mk T.mor₁ (T.mor₂ ≫ e.inv) (e.hom ≫ T.mor₃)
  have h := Pretriangulated.isomorphic_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _) _
    (DerivedCategory.Q.mapTriangle.mapIso (Pretriangulated.Triangle.isoMk T' T (.refl _) (.refl _) e
      ((Category.comp_id _).trans (Category.id_comp _).symm) (by simp [T']) (by simp [T'])))
  have : IsLongExactSequence (TensorHomology C X) (TensorHomology C X) (TensorHomology (CochainComplex.mappingCone (a • 𝟙 C)) X) fun i => (homologyMap (a • 𝟙 ((tens C).obj X)) i).hom :=
    ⟨_, _, fun i => ⟨ex (CochainComplex.homologyMap_exact₂_of_distTriang _ h i), ex (CochainComplex.homologyMap_exact₃_of_distTriang _ h i _ rfl),
      ex (CochainComplex.homologyMap_exact₁_of_distTriang _ h i _ rfl)⟩⟩
  exact (congrArg (IsLongExactSequence _ _ _) (funext (homology_smul ((tens C).obj X)))).mp this

theorem kills_HT {J : ℕ → Ideal A} (hJ : Antitone J) (h : Kills J X) (i) : Kills J (TensorHomology C X i) := fun x => by
  have (y : TensorProduct A X (C.X i)) : ∀ᶠ m in Filter.atTop, ∀ a ∈ J m, a • y = 0 := by
    induction y with
    | zero => simp
    | add _ _ u v => filter_upwards [u, v] with m u v a h; simp [u a h, v a h]
    | tmul x y => exact Filter.eventually_atTop.2 ((h x).imp fun m H n le a ha => by simp [TensorProduct.smul_tmul', H a (hJ le ha)])
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (((tens C).obj X).homologyπ i)).1 inferInstance x
  refine (this (((tens C).obj X).iCycles i x)).exists.imp fun m H a ha => ?_
  have : a • x = 0 := (ModuleCat.mono_iff_injective (((tens C).obj X).iCycles i)).1 inferInstance (by rw [map_smul, map_zero]; exact H a ha)
  exact ((((tens C).obj X).homologyπ i).hom.map_smul a x).symm.trans (by rw [this, map_zero])

theorem Nil.ht (h : Nil a X) (i) : Nil a (TensorHomology C X i) := fun x =>
  (kills_HT C (J := fun n => .span {a ^ n}) (fun _ _ h => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow a h))
    (fun x => (h x).imp fun n e b m => by obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 m; simp [mul_smul, e]) i x).imp
    fun _ H => H _ (Ideal.mem_span_singleton_self _)

variable {C}

theorem IsFlat.cone (h : IsFlat C) (f : C ⟶ C) : IsFlat (CochainComplex.mappingCone f) := fun i =>
  have := h i; have := h (i + 1); .of_iso (homotopyCofiber.XIsoBiprod f i (i + 1) rfl).symm inferInstance

theorem IsFlat.isLongExactSequence_of_exact (h : IsFlat C) (f : X ⟶ Y) (g : Y ⟶ Z) (inj : Function.Injective f.hom) (e : Function.Exact f.hom g.hom)
    (sur : Function.Surjective g.hom) : IsLongExactSequence (TensorHomology C X) (TensorHomology C Y) (TensorHomology C Z) fun i => (homologyMap ((tens C).map f) i).hom := by
  have e (i) := rTensor_exact (C.X i) e sur
  have S : (ShortComplex.mk ((tens C).map f) ((tens C).map g) (by ext i : 2; exact (e i).linearMap_comp_eq_zero)).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun i => have := h i
      ModuleCat.shortComplex_shortExact _ (e i) (Module.Flat.rTensor_preserves_injective_linearMap (M := C.X i) _ inj) (LinearMap.rTensor_surjective _ sur)
  exact ⟨_, _, fun i => ⟨ex (S.homology_exact₂ i), ex (S.homology_exact₃ i (i + 1) rfl), ex (S.homology_exact₁ i (i + 1) rfl)⟩⟩

variable (C I) in
def Pure (X : Type) [AddCommGroup X] [Module A X] : Prop := IsFlat C ∧ ∃ d, IsConcentratedCyclic (TensorHomology C (.of A X)) d I

section
variable {X Y Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]

theorem Pure.congr (h : Pure I C X) (e : X ≃ₗ[A] Y) : Pure I C Y :=
  ⟨h.1, h.2.imp fun _ c => c.congr fun i => (tens C ⋙ homologyFunctor _ _ i).mapIso e.symm.toModuleIso⟩

theorem Pure.seq {l : List A} (h : Pure I C (A ⧸ N)) (hI : Seq I l) (hN : Seq N l) : Pure (I ⊔ .ofList l) C (A ⧸ N ⊔ .ofList l) := by
  induction l generalizing I N with
  | nil => rwa [Ideal.ofList_nil, sup_bot_eq, sup_bot_eq]
  | cons a l ih =>
    rw [Ideal.ofList_cons, ← sup_assoc, ← sup_assoc]
    refine ih (.congr ⟨h.1, h.2.imp fun d c => c.quot ?_ hI.1⟩ (quotEquiv N a)) hI.2 hN.2
    have := h.1.isLongExactSequence_of_exact (Z := .of A (QuotSMulTop a (A ⧸ N))) (a • 𝟙 (ModuleCat.of A (A ⧸ N))) (ModuleCat.ofHom (Submodule.mkQ _)) (reg_iff.2 hN.1)
      (fun x => by simp [Submodule.mem_smul_pointwise_iff_exists]) (Submodule.mkQ_surjective _)
    rw [tens_smul] at this
    exact (congrArg (IsLongExactSequence _ _ _) (funext (homology_smul ((tens C).obj _)))).mp this

theorem Pure.shift (h : Pure I C X) (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z) (inj : Function.Injective f) (e : Function.Exact f g)
    (sur : Function.Surjective g) (ha : a ∈ I.radical) (bij : Function.Bijective fun y : Y => a • y) (nil : Nil a (.of A Z)) : Pure I C Z := by
  obtain ⟨fl, d, c⟩ := h
  have l := fl.isLongExactSequence_of_exact (ModuleCat.ofHom f) (ModuleCat.ofHom g) inj e sur
  refine ⟨fl, d - 1, IsConcentratedCyclic.shift (by rwa [sub_add_cancel]) l fun i => Nil.zero (a := a) (fun x => ?_) ?_⟩
  · obtain ⟨v, δ, l⟩ := l
    obtain ⟨m, ha⟩ := ha
    obtain ⟨n, hn⟩ := nil.ht C i (v i x)
    obtain ⟨y, hy⟩ := ((l i).1 (a ^ n • x)).1 (by rwa [map_smul])
    have : a ^ m • y = 0 := by
      rcases eq_or_ne i d with rfl | ne
      · exact c.2.some.map_eq_zero_iff.1 (by rw [map_smul]; exact Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge ha) _)
      · exact (c.1 i ne).elim ..
    exact ⟨m + n, by rw [pow_add, mul_smul, ← hy]; exact (LinearMap.map_smul _ _ _).symm.trans ((congrArg _ this).trans (map_zero _))⟩
  · have : IsIso (a • 𝟙 (ModuleCat.of A Y)) := (ConcreteCategory.isIso_iff_bijective _).2 bij
    have : Function.Injective (homologyMap ((tens C).map (a • 𝟙 (ModuleCat.of A Y))) i).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
    rwa [tens_smul, homology_smul] at this
end

theorem Pure.coregular {l : List A} (h : Pure I C A) (s : Seq I l) (nil : ∀ a ∈ l, Nil a E) (base : ∀ C, Pure (I ⊔ .ofList l) C A → Pure N C E) :
    ∃ d, (∀ i ≠ d, Subsingleton (TensorHomology C E i)) ∧ Coregular l (TensorHomology C E d) (.of A (A ⧸ N)) := by
  induction l generalizing I C with
  | nil => exact (base C (by simpa using h)).2
  | cons a l ih =>
    rw [Ideal.ofList_cons, ← sup_assoc] at base
    rw [List.forall_mem_cons] at nil
    obtain ⟨d, z, c⟩ := ih ⟨h.1.cone _, h.2.imp fun _ c => c.quot (les_mappingCone_smul C a _) s.1⟩ s.2 nil.2 base
    obtain ⟨v, δ, l⟩ := les_mappingCone_smul C a E
    have z' (i) (ne : i ≠ d + 1) : Subsingleton (TensorHomology C E i) := by
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
      exact (nil.1.ht C _).zero (inj_of (g := LinearMap.lsmul A _ a) (l i).2.2 (z i (by omega)))
    exact ⟨d + 1, z', fun x => ((l _).1 x).1 ((z _ (by omega)).elim ..), _, δ d, inj_of (l d).2.1 (z' d (by omega)), (l d).2.2, c⟩

def extendIso (F : ModuleCat.{0} A ⥤ ModuleCat.{0} A) [F.Additive] (K : ChainComplex (ModuleCat.{0} A) ℕ) :
    (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingDownNat) ≅ ((F.mapHomologicalComplex _).obj K).extend ComplexShape.embeddingDownNat :=
  let e (o : Option ℕ) : F.obj (extend.X K o) ≅ extend.X ((F.mapHomologicalComplex _).obj K) o := o.casesOn F.mapZeroObject fun _ => .refl _
  have (o o' : Option ℕ) : (e o).hom ≫ extend.d _ o o' = F.map (extend.d K o o') ≫ (e o').hom := by cases o <;> cases o' <;> simp [extend.d, e] <;> rfl
  Hom.isoOfComponents (fun _ => e _) fun _ _ _ => this _ _

variable (I) in
theorem exists_pure : ∃ C, Pure I C A ∧ ∀ E, (∀ i > 0, Subsingleton (TensorHomology C E i)) ∧ ∀ n : ℕ, Nonempty (TensorHomology C E (-n) ≃ₗ[A] tor E I n) := by
  let P := projectiveResolution (ModuleCat.of A (A ⧸ I))
  refine ⟨P.cochainComplex, ⟨fun _ => inferInstance, 0, .congr (H := fun i => ((CochainComplex.singleFunctor _ 0).obj (ModuleCat.of A (A ⧸ I))).homology i)
    ⟨fun i ne => ModuleCat.subsingleton_of_isZero (isZero_single_obj_homology _ _ _ _ ne), ⟨(singleObjHomologySelfIso _ _ _).toLinearEquiv⟩⟩ fun i =>
      (homologyFunctor _ _ i).mapIso ((NatIso.mapHomologicalComplex (F := (tensoringLeft _).obj (𝟙_ _)) (leftUnitorNatIso (ModuleCat A)) _).app _) ≪≫
        isoOfQuasiIsoAt P.π' i⟩, fun E => ?_⟩
  have e (i) := (homologyFunctor _ _ i).mapIso (extendIso ((tensoringLeft _).obj E) P.complex)
  exact ⟨fun i h => ModuleCat.subsingleton_of_isZero (.of_iso (extend_exactAt _ _ i fun n => by simp; omega).isZero_homology (e i)),
    fun n => ⟨(e _ ≪≫ extendHomologyIso _ _ (j := n) rfl ≪≫ (P.isoLeftDerivedObj _ n).symm).toLinearEquiv⟩⟩

theorem kills_tor {J : ℕ → Ideal A} (hJ : Antitone J) (h : Kills J E) (I : Ideal A) (n) : Kills (fun m => I ⊔ J m) (tor E I n) := fun x => by
  obtain ⟨C, -, H⟩ := exists_pure I
  obtain ⟨e⟩ := (H E).2 n
  refine (kills_HT C hJ h _ (e.symm x)).imp fun m H => sup_le (c := Ideal.torsionOf A _ x) (fun a ha => ?_)
    fun a ha => e.symm.map_eq_zero_iff.1 ((e.symm.map_smul ..).trans (H a ha))
  let P := projectiveResolution (ModuleCat.of A (A ⧸ I))
  let F := (tensoringLeft _).obj E
  have := (F.mapHomotopy (ProjectiveResolution.liftHomotopyZero (P := P) (Q := P) (a • 𝟙 _) (by
    rw [Linear.smul_comp, Category.id_comp]; ext y
    exact Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge ha) (P.π.f 0 y)))).homologyMap_eq n
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_zero, homologyMap_zero] at this
  replace := (ShortComplex.homologyMap_smul (𝟙 (((F.mapHomologicalComplex _).obj P.complex).sc n)) a).symm.trans this
  rw [ShortComplex.homologyMap_id] at this
  let e : tor E I n ≃ₗ[A] _ := (P.isoLeftDerivedObj F n).toLinearEquiv
  exact e.map_eq_zero_iff.1 ((e.map_smul ..).trans (congrArg (·.hom (e x)) this))

theorem coregular_congr {l : List A} (h : Coregular l X Z) (e : X ≃ₗ[A] Y) : Coregular l Y Z := by
  cases l with
  | nil => exact Nonempty.map e.symm.trans h
  | cons a l =>
    obtain ⟨s, E, u, inj, ex, c⟩ := h
    exact ⟨e.surjective.forall.2 (s.forall.2 fun x => ⟨e x, by simp⟩), E, e.toLinearMap ∘ₗ u, e.injective.comp inj,
      e.surjective.forall.2 fun x => by dsimp only; rw [← e.map_smul, e.map_eq_zero_iff]; exact (ex x).trans (by simp), c⟩

theorem coregular_tor {l : List A} (s : Seq I l) (nil : ∀ a ∈ l, Nil a E) (base : ∀ C, Pure (I ⊔ .ofList l) C A → Pure N C E) :
    ∃ d, (∀ i ≠ d, Subsingleton (tor E I i)) ∧ Coregular l (tor E I d) (.of A (A ⧸ N)) := by
  obtain ⟨C, h, H⟩ := exists_pure I
  obtain ⟨d, z, c⟩ := h.coregular s nil base
  have z' (n : ℕ) (ne : -n ≠ d) := ((H E).2 n).some.toEquiv.subsingleton_congr.1 (z _ ne)
  rcases le_or_gt d 0 with le | lt
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat le
    exact ⟨n, fun i ne => z' i (by omega), coregular_congr c ((H E).2 n).some⟩
  · have := (H E).1 d lt; have := z' 0 (by omega)
    exact ⟨0, fun i _ => z' i (by omega), coregular_congr c (.ofSubsingleton ..)⟩

theorem artinian_tor [IsNoetherianRing A] [IsArtinian A E] (I : Ideal A) (n) : IsArtinian A (tor E I n) := by
  let U := forget₂ (FGModuleCat.{0} A) (ModuleCat.{0} A)
  have pres (M : FGModuleCat.{0} A) : ∃ (P : FGModuleCat.{0} A) (f : P ⟶ M), Projective (U.obj P) ∧ Epi f :=
    let ⟨r, f, s⟩ := Module.Finite.exists_fin' A M
    ⟨.of A (Fin r → A), FGModuleCat.ofHom f, ModuleCat.projective_of_free (Pi.basisFun A (Fin r)), U.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 s)⟩
  have : EnoughProjectives (FGModuleCat.{0} A) := ⟨fun M => let ⟨P, f, a, _⟩ := pres M; have := U.projective_of_map_projective a; ⟨{ p := P, f }⟩⟩
  have : U.PreservesProjectiveObjects := ⟨fun {M} _ => let ⟨P, f, _, _⟩ := pres M
    (Retract.map ⟨Projective.factorThru (𝟙 M) f, f, by simp⟩ U).projective⟩
  let P := projectiveResolution (FGModuleCat.of A (A ⧸ I))
  let K := (((tensoringLeft _).obj E).mapHomologicalComplex _).obj (U.mapProjectiveResolution P).complex
  obtain ⟨r, f, s⟩ := Module.Finite.exists_fin' A (P.complex.X n)
  have := isArtinian_of_linearEquiv (TensorProduct.piScalarRight A A E (Fin r)).symm
  have : IsArtinian A (K.X n) := isArtinian_of_surjective _ (f.lTensor E) (LinearMap.lTensor_surjective _ s)
  have := isArtinian_of_injective (K.iCycles n).hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have := isArtinian_of_surjective _ (K.homologyπ n).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  exact isArtinian_of_linearEquiv (M := K.homology n) ((U.mapProjectiveResolution P).isoLeftDerivedObj ((tensoringLeft _).obj E) n).symm.toLinearEquiv

end ArtinAllFields.Tr.IwasawaLayers
