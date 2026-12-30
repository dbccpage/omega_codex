import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.VanishingOffSmallClosed
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace FullLocalisation
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
def Full (s : ClosedPair X) : Prop := ∀ x : X, x ∈ s.T ∧ x ∉ s.T'
theorem full_univ (X : SmallScheme₂) : Full (ClosedPair.univ X) := fun _ => ⟨trivial, id⟩
theorem full_pre {g : Y ⟶ X} {s : ClosedPair X} (h : Full s) : Full (ClosedPair.pre g s) := fun y => h (g.base y)
theorem isCartesianOfDegree_of_geometric_points {K L : D Λ X} {φ : DerivedArrowOver (𝟙 X) 0 K L} (h : ∀ x : GPt X, ((DerivedArrowOver.cartesianArrow x.x K).comp φ x.x 0).IsCartesianOfDegree) :
    φ.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small φ fun x _ => ?_
  have key : ∀ (q) (hq : x.x = q) (h'), ((DerivedArrowOver.cartesianArrow x.x K).comp φ q 0 h').IsCartesianOfDegree := by
    rintro _ rfl _; exact h x
  exact key _ (Category.comp_id _).symm _
theorem ι_acyc {s : ClosedPair X} (hs : Full s) (K : D Λ X) : (lc (Λ := Λ) s K).ι.Acyc :=
  DerivedArrowOver.IsCartesianOfDegree.acyc_id_c3 (isCartesianOfDegree_of_geometric_points fun x => (lc s K).hι.2 x (hs _).2)
theorem ρ_acyc {s : ClosedPair X} (hs : Full s) (K : D Λ X) : (lc (Λ := Λ) s K).ρ.Acyc :=
  DerivedArrowOver.IsCartesianOfDegree.acyc_id_c3 (isCartesianOfDegree_of_geometric_points fun x => (lc s K).hρ.2 x (hs _).1)
def IsLocalisedClass (s : ClosedPair X) {K : D Λ X} {n : ℤ} (y : EtaleHypercohomology K n) (z : EtaleHypercohomology (LocalisedObject s K) n) : Prop :=
  (lc s K).ι.act z n = (lc s K).ρ.act y n
theorem exists_isLocalisedClass {s : ClosedPair X} (hs : Full s) {K : D Λ X} {n : ℤ} (y : EtaleHypercohomology K n) : ∃ z, IsLocalisedClass s y z :=
  (ι_acyc hs K n n (zero_add n)).2 _
theorem isLocalisedClass_unique {s : ClosedPair X} (hs : Full s) {K : D Λ X} {n : ℤ} {y : EtaleHypercohomology K n} {z z' : EtaleHypercohomology (LocalisedObject s K) n}
    (h1 : IsLocalisedClass s y z) (h2 : IsLocalisedClass s y z') : z = z' := (ι_acyc hs K n n (zero_add n)).1 (h1.trans h2.symm)
theorem isLocalisedClass_act {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} (h : s'.ClosedPairMapsTo g s) {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g 0 K' K)
    {n : ℤ} {y : EtaleHypercohomology K n} {z : EtaleHypercohomology (LocalisedObject s K) n} (hz : IsLocalisedClass s y z) : IsLocalisedClass s' (φ.act y n) ((lo h φ).act z n) := by
  obtain ⟨ψ₁, h₁, h₂⟩ := lo_spec h φ
  unfold IsLocalisedClass at hz ⊢
  refine (DerivedArrowOver.act_act (lc s' K').ι (lo h φ) z (Category.id_comp g) (zero_add n) (zero_add n) (add_zero 0)).trans ?_
  rw [h₂]
  refine (DerivedArrowOver.act_act ψ₁ (lc s K).ι z (Category.comp_id g) (zero_add n) (zero_add n) (add_zero 0)).symm.trans ?_
  erw [hz]
  refine (DerivedArrowOver.act_act ψ₁ (lc s K).ρ y (Category.comp_id g) (zero_add n) (zero_add n) (add_zero 0)).trans ?_
  rw [h₁]
  exact (DerivedArrowOver.act_act (lc s' K').ρ φ y (Category.id_comp g) (zero_add n) (zero_add n) (add_zero 0)).symm
theorem op_univ {κ : Type} [Field κ] {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f) (h : c.Adm (ClosedPair.univ X) (ClosedPair.univ X)) {n : ℤ}
    {y y' : EtaleHypercohomology (done Λ X) n} {z z' : LocallyClosedCohomology Λ (ClosedPair.univ X) n} (hz : IsGlobalClass y z) (hz' : IsGlobalClass y' z') (u : EtaleHypercohomology c.P n)
    (hu : c.φ.act u n = puL Λ c.c₁ n y) (hu' : c.τ.act u n = y') : c.IsCorrespondenceImage h n z z' := by
  obtain ⟨w, hw⟩ := exists_isLocalisedClass (full_univ X) u
  refine ⟨w, ?_, ?_⟩
  · have e1 := isLocalisedClass_act (s' := ClosedPair.pre c.c₂ (ClosedPair.univ X)) ⟨subset_rfl, subset_rfl⟩ c.φ hw
    have e2 := isLocalisedClass_act h (DerivedArrowOver.u c.c₁) (show IsLocalisedClass (ClosedPair.univ X) y z from hz)
    rw [hu] at e1
    exact isLocalisedClass_unique (full_pre (full_univ X)) e1 e2
  · have e1 := isLocalisedClass_act (s' := ClosedPair.univ X) ⟨subset_rfl, subset_rfl⟩ c.τ hw
    rw [hu'] at e1
    exact isLocalisedClass_unique (full_univ X) e1 hz'
theorem traceMap_eq_of_isTr {C : SmallScheme₂} {c : C ⟶ X} [IsFinite c] [Etale c] {P P' : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P}
    {φ' : DerivedArrowOver c 0 (done Λ C) P'} (hφ : φ.IsPush) (hφ' : φ'.IsPush) {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    {τ' : DerivedArrowOver (𝟙 X) 0 (done Λ X) P'} (ht : IsTr φ τ) (ht' : IsTr φ' τ') (n : ℤ) : trL hφ τ n = trL hφ' τ' n := by
  obtain ⟨θ, hθc, hθ⟩ := push_unique hφ hφ'
  obtain ⟨θ', -, hθ'⟩ := push_unique hφ' hφ
  have hid : θ'.comp θ (𝟙 X) 0 = DerivedArrowOver.id P' := by
    apply (hφ' 0 0 (add_zero 0) P').1
    simp only
    rw [← DerivedArrowOver.comp_assoc φ' θ' θ (Category.comp_id c) (Category.comp_id _) (Category.comp_id c) (add_zero 0) (add_zero 0) (add_zero 0), hθ', hθ,
      DerivedArrowOver.comp_id]
  have htr : IsTr φ (τ'.comp θ' (𝟙 X) 0) := by
    intro T X' g g' c' P'' φ'' χ hb ι _ a ha hcov τ3 hτ3 m w
    refine ht' φ'' (χ.comp θ g 0) ⟨hb.sq, hb.c₁, hb.c₂.comp hθc _ _, ?_⟩ ι a ha hcov τ3 ?_ m w
    · rw [← DerivedArrowOver.comp_assoc φ'' χ θ hb.sq.w.symm (Category.comp_id g) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hb.w,
        DerivedArrowOver.comp_assoc (DerivedArrowOver.u g') φ θ rfl (Category.comp_id c) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hθ]
    · rw [← DerivedArrowOver.comp_assoc τ3 χ θ (Category.id_comp g) (Category.comp_id g) (Category.comp_id g) (add_zero 0) (add_zero 0) (add_zero 0), hτ3,
        DerivedArrowOver.comp_assoc (DerivedArrowOver.u g) _ θ (Category.comp_id g) (Category.comp_id _) (Category.comp_id g) (add_zero 0) (add_zero 0) (add_zero 0),
        DerivedArrowOver.comp_assoc τ' θ' θ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hid, DerivedArrowOver.comp_id]
  obtain rfl : τ = τ'.comp θ' (𝟙 X) 0 := (exists_isTr c hφ).unique ht htr
  ext v
  simp only [trL, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  set w := (LinearEquiv.ofBijective (φ.actLinearMap n n) (hφ.acyc n n (zero_add n))).symm v with hw
  have hv : φ.act w n = v := (LinearEquiv.ofBijective (φ.actLinearMap n n) (hφ.acyc n n (zero_add n))).apply_symm_apply v
  have e : (LinearEquiv.ofBijective (φ'.actLinearMap n n) (hφ'.acyc n n (zero_add n))).symm v = θ'.act w n := by
    rw [LinearEquiv.symm_apply_eq]
    show v = φ'.act (θ'.act w n) n
    rw [DerivedArrowOver.act_act φ' θ' w (Category.comp_id c) (zero_add n) (zero_add n) (add_zero 0), hθ', hv]
  rw [e]
  exact (DerivedArrowOver.act_act τ' θ' w (Category.comp_id _) (zero_add n) (zero_add n) (add_zero 0)).symm
end FullLocalisation
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace SpecialFibreCorrespondence
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ}
  {A : SmoothAmbientOverTrait O K n} (c : GenericallyEtaleCorrespondence A)
theorem closedI (A : SmoothAmbientOverTrait O K n) : IsClosedImmersion A.i := by
  have : IsClosedImmersion (specMapOfRingHom₂ (residue O)) := IsClosedImmersion.spec_of_surjective _ residue_surjective
  exact MorphismProperty.of_isPullback A.sqs.flip this
theorem qs_specialFibre (A : SmoothAmbientOverTrait O K n) : IsQuasiCompactSeparated A.Xs := by
  have := closedI A
  exact IsQuasiCompactSeparated.of_hom A.i
theorem specialFibre_isPullback₂ : IsPullback (pullback.fst c.c₂ A.i) (pullback.snd c.c₂ A.i) c.c₂ A.i := IsPullback.of_hasPullback _ _
theorem isProper_specialFibre_snd : IsProper (pullback.snd c.c₂ A.i) := MorphismProperty.of_isPullback (specialFibre_isPullback₂ c) c.pr₂
theorem qs_specialPullback : IsQuasiCompactSeparated (pullback c.c₂ A.i) := by
  have := qs_specialFibre A
  have := isProper_specialFibre_snd c
  exact IsQuasiCompactSeparated.of_hom (pullback.snd c.c₂ A.i)
def specialFirstLeg : pullback c.c₂ A.i ⟶ A.Xs := A.sqs.lift (pullback.fst _ _ ≫ c.c₁) (pullback.snd _ _ ≫ A.fs) (by
  rw [Category.assoc, c.ov, ← Category.assoc, pullback.condition, Category.assoc, A.sqs.w, Category.assoc])
theorem specialFirstLeg_i : specialFirstLeg c ≫ A.i = pullback.fst _ _ ≫ c.c₁ := A.sqs.lift_fst _ _ _
theorem specialFirstLeg_fs : specialFirstLeg c ≫ A.fs = pullback.snd _ _ ≫ A.fs := A.sqs.lift_snd _ _ _
variable {P : D Λ A.X} (φ : DerivedArrowOver c.c₂ 0 (done Λ c.C) P) (τ : DerivedArrowOver (𝟙 A.X) 0 (done Λ A.X) P)
def specialBaseChangePhi : DerivedArrowOver (pullback.snd c.c₂ A.i) 0 (done Λ _) ((derivedEtalePullback Λ A.i).obj P) :=
  Classical.choose (exists_isBC (specialFibre_isPullback₂ c) φ (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow A.i P) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _))
theorem isBC_specialBaseChangePhi : IsBC (specialBaseChangePhi c φ) φ (DerivedArrowOver.u (pullback.fst c.c₂ A.i)) (DerivedArrowOver.cartesianArrow A.i P) :=
  Classical.choose_spec (exists_isBC (specialFibre_isPullback₂ c) φ (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow A.i P) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _))
def specialBaseChangeTau : DerivedArrowOver (𝟙 A.Xs) 0 (done Λ A.Xs) ((derivedEtalePullback Λ A.i).obj P) :=
  Classical.choose (((DerivedArrowOver.cart_isCartesianOfDegree A.i P).bij (𝟙 _) A.i (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.u A.i).comp τ A.i 0))
theorem specialBaseChangeTau_spec : (specialBaseChangeTau τ).comp (DerivedArrowOver.cartesianArrow A.i P) A.i 0 = (DerivedArrowOver.u A.i).comp τ A.i 0 :=
  Classical.choose_spec (((DerivedArrowOver.cart_isCartesianOfDegree A.i P).bij (𝟙 _) A.i (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.u A.i).comp τ A.i 0))
def specialFibreCorr (hp : UniversalPushforwardBaseChange Λ c.c₂) (hφ : φ.IsPush) : CorrespondenceWithTrace Λ A.fs where
  C := pullback c.c₂ A.i
  c₁ := specialFirstLeg c
  c₂ := pullback.snd c.c₂ A.i
  ov := specialFirstLeg_fs c
  qs := qs_specialPullback c
  pr := isProper_specialFibre_snd c
  pbc := hp.bc (specialFibre_isPullback₂ c)
  P := (derivedEtalePullback Λ A.i).obj P
  φ := specialBaseChangePhi c φ
  hφ := by
    have := qs_specialFibre A
    exact hp.baseChangeAlong_of_properBaseChange A.i _ φ _ _ (isBC_specialBaseChangePhi c φ) (bounded_single₂ _) hφ
  τ := specialBaseChangeTau τ
theorem act_sq {X' S' X S : SmallScheme₂} {a : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X} {b : X ⟶ S} {e : X' ⟶ S}
    {K' : D Λ X'} {L' : D Λ S'} {K : D Λ X} {L : D Λ S} {α : DerivedArrowOver a 0 K' L'} {χ : DerivedArrowOver g 0 L' L} {ψ : DerivedArrowOver g' 0 K' K}
    {β : DerivedArrowOver b 0 K L} (h1 : a ≫ g = e) (h2 : g' ≫ b = e) (w : α.comp χ e 0 h1 = ψ.comp β e 0 h2) {m : ℤ} (v : EtaleHypercohomology L m) :
    α.act (χ.act v m) m = ψ.act (β.act v m) m := by
  rw [DerivedArrowOver.act_act α χ v h1 (zero_add m) (zero_add m) (add_zero 0), w,
    ← DerivedArrowOver.act_act ψ β v h2 (zero_add m) (zero_add m) (add_zero 0)]
theorem cohomologyPullback_comp₃ {X Y Z : SmallScheme₂} (a : X ⟶ Y) (a' : Y ⟶ Z) (m : ℤ) (y : EtaleHypercohomology (done Λ Z) m) :
    puL Λ a m (puL Λ a' m y) = puL Λ (a ≫ a') m y := by
  show (DerivedArrowOver.u a).act ((DerivedArrowOver.u a').act y m) m = (DerivedArrowOver.u (a ≫ a')).act y m
  rw [DerivedArrowOver.act_act _ _ y rfl (zero_add m) (zero_add m) (add_zero 0), DerivedArrowOver.cst_comp]
theorem relFwd (z : Sp (ResidueField O) ⟶ pullback c.c₂ A.i) (x' x : A.Pts) (h1 : z ≫ specialFirstLeg c = x'.1)
    (h2 : z ≫ pullback.snd c.c₂ A.i = x.1) : c.Rel x' x :=
  ⟨z ≫ pullback.fst _ _, by rw [Category.assoc, ← specialFirstLeg_i, ← Category.assoc, h1],
    by rw [Category.assoc, pullback.condition, ← Category.assoc, h2]⟩
theorem specialFibreCorr_rel_iff (hp : UniversalPushforwardBaseChange Λ c.c₂) (hφ : φ.IsPush) (x' x : A.Pts) : (specialFibreCorr c φ τ hp hφ).Rel x' x ↔ c.Rel x' x := by
  have := closedI A
  constructor
  · rintro ⟨z, h1, h2⟩
    exact relFwd c z x' x h1 h2
  · rintro ⟨z, h1, h2⟩
    refine ⟨pullback.lift z x.1 h2, ?_, pullback.lift_snd _ _ _⟩
    show _ ≫ specialFirstLeg c = x'.1
    rw [← cancel_mono A.i, Category.assoc, specialFirstLeg_i, pullback.lift_fst_assoc, h1]
theorem isProper_specialFibreCorr_fst (hp : UniversalPushforwardBaseChange Λ c.c₂) (hφ : φ.IsPush) : IsProper (specialFibreCorr c φ τ hp hφ).c₁ := by
  have := closedI A
  have : IsProper (pullback.fst c.c₂ A.i) := MorphismProperty.of_isPullback (specialFibre_isPullback₂ c).flip inferInstance
  have : IsProper (specialFirstLeg c ≫ A.i) := by rw [specialFirstLeg_i]; infer_instance
  exact IsProper.of_comp (specialFirstLeg c) A.i
theorem specialFibreCorr_op (hp : UniversalPushforwardBaseChange Λ c.c₂) (hφ : φ.IsPush) (h : (specialFibreCorr c φ τ hp hφ).Adm (ClosedPair.univ _) (ClosedPair.univ _)) {b : ℤ}
    (y : EtaleHypercohomology (done Λ A.X) b) (u : EtaleHypercohomology P b) (hu : φ.act u b = puL Λ c.c₁ b y) (z z' : LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b) :
    IsGlobalClass (puL Λ A.i b y) z → IsGlobalClass (puL Λ A.i b (τ.act u b)) z' → (specialFibreCorr c φ τ hp hφ).IsCorrespondenceImage h b z z' := by
  intro hz hz'
  refine FullLocalisation.op_univ _ h hz hz' ((DerivedArrowOver.cartesianArrow A.i P).act u b) ?_ ?_
  · show (specialBaseChangePhi c φ).act ((DerivedArrowOver.cartesianArrow A.i P).act u b) b = puL Λ (specialFirstLeg c) b (puL Λ A.i b y)
    rw [act_sq (isBC_specialBaseChangePhi c φ).sq.w.symm rfl (isBC_specialBaseChangePhi c φ).w u, hu]
    show puL Λ _ b (puL Λ c.c₁ b y) = _
    rw [cohomologyPullback_comp₃, cohomologyPullback_comp₃, specialFirstLeg_i]
  · exact act_sq (Category.id_comp _) (Category.comp_id _) (specialBaseChangeTau_spec τ) u
theorem generic_tau_eq_trace {Pe : D Λ A.Xe} {φe : DerivedArrowOver c.d₂ 0 (done Λ c.Ce) Pe} (hφe : φe.IsPush) {χ : DerivedArrowOver A.g 0 Pe P}
    (hb : IsBC φe φ (DerivedArrowOver.u c.gC) χ) {τe : DerivedArrowOver (𝟙 A.Xe) 0 (done Λ A.Xe) Pe}
    (hτ : τe.comp χ A.g 0 = (DerivedArrowOver.u A.g).comp τ A.g 0) {b : ℤ} (y : EtaleHypercohomology (done Λ A.X) b) (u : EtaleHypercohomology P b)
    (hu : φ.act u b = puL Λ c.c₁ b y) :
    puL Λ A.g b (τ.act u b) = trL hφe τe b (puL Λ c.d₁ b (puL Λ A.g b y)) := by
  have e : (LinearEquiv.ofBijective (φe.actLinearMap b b) (hφe.acyc b b (zero_add b))).symm
      (puL Λ c.d₁ b (puL Λ A.g b y)) = χ.act u b := by
    rw [LinearEquiv.symm_apply_eq]
    show _ = φe.act (χ.act u b) b
    rw [act_sq hb.sq.w.symm rfl hb.w u, hu]
    show _ = puL Λ c.gC b (puL Λ c.c₁ b y)
    rw [cohomologyPullback_comp₃, cohomologyPullback_comp₃, c.w₁]
  simp only [trL, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [e]
  exact (act_sq (Category.id_comp _) (Category.comp_id _) hτ u).symm
end SpecialFibreCorrespondence
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def CCVan1' (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (c : CorrespondenceWithTrace Λ f), c.Img → ∀ (s₂ s₁ : ClosedPair X) (h : c.Adm s₂ s₁),
  (∀ x : RationalPointOver₂ f, x.pt ∈ s₂.T → x.pt ∉ s₂.T' → {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x 0) →
  ∀ n y z, c.IsCorrespondenceImage h n y z → z = 0
def CCVan2' (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X Xb : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (fb : Xb ⟶ Sp κ) (j : X ⟶ Xb) [IsOpenImmersion j], IsProj fb → j ≫ fb = f → ∀ (n : ℕ) [SmoothOfRelativeDimension n f]
  (c : CorrespondenceWithTrace Λ f) (Y B : Set X), c.Img → IsClosed Y → IsClosed B → B ⊆ Y → (∃ m, m + 1 ≤ n ∧ TrLe f Y m) →
  (∃ m, m + 2 ≤ n ∧ TrLe f B m) → (∀ x : RationalPointOver₂ f, x.pt ∉ Y → c.IsCorrespondenceWeight x 0) →
  (∀ x : RationalPointOver₂ f, x.pt ∉ B → {x' | c.Rel x' x}.Finite) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ B → ∃ T : Set X, IsClosed T ∧ TrLe f T 1 ∧ ∀ x', c.Rel x' x → x'.pt ∈ T) →
  ∀ s₂ s₁ (h : c.Adm s₂ s₁) n y z, c.IsCorrespondenceImage h n y z → z = 0
namespace LocalisedOperatorVanishing
variable {Λ : Type} [CommRing Λ]
theorem lo_zero (hA : LocalisedArrowFunctoriality Λ) {X Y : SmallScheme₂} {s' : ClosedPair Y} {g : Y ⟶ X} {s : ClosedPair X} (h : s'.ClosedPairMapsTo g s) {m : ℤ}
    {K' : D Λ Y} {K : D Λ X} : lo h (0 : DerivedArrowOver g m K' K) = 0 := by
  have := hA.2.2.1 h (m := m) (K' := K') (K := K) (0 : Λ) 0 0 0
  simpa using this
theorem op_zero {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f) {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁)
    (hτ : lo (s' := s₂) (s := s₂) ⟨subset_rfl, subset_rfl⟩ c.τ = 0) {n : ℤ} {y : LocallyClosedCohomology Λ s₁ n} {z : LocallyClosedCohomology Λ s₂ n}
    (hz : c.IsCorrespondenceImage h n y z) : z = 0 := by
  obtain ⟨w, -, hw⟩ := hz
  rw [← hw, hτ]; exact zero_act₂ w _
def openComplement₂ {X : SmallScheme₂} (B : Set X) (hB : IsClosed B) : Scheme.Opens X := ⟨Bᶜ, hB.isOpen_compl⟩
end LocalisedOperatorVanishing
def VanLoc1 (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (c : CorrespondenceWithTrace Λ f), c.Img → ∀ s : ClosedPair X, (∀ x : RationalPointOver₂ f, x.pt ∈ s.T → x.pt ∉ s.T' → {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x 0) →
  lo (s' := s) (s := s) ⟨subset_rfl, subset_rfl⟩ c.τ = 0
theorem ccVan1' {Λ : Type} [CommRing Λ] (hL : VanLoc1 Λ) : CCVan1' Λ := by
  intro κ _ _ X f _ c hImg s₂ s₁ h hw n y z hz
  exact LocalisedOperatorVanishing.op_zero c h (hL f c hImg s₂ hw) hz
def VanBdP (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] (c : CorrespondenceWithTrace Λ f), EtaleDuality.Bd c.P
def StalkVanishingAboveTwo (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] (c : CorrespondenceWithTrace Λ f) (B : Set X), c.Img → IsClosed B →
  (∀ x : RationalPointOver₂ f, x.pt ∈ B → ∃ T : Set X, IsClosed T ∧ TrLe f T 1 ∧ ∀ x', c.Rel x' x → x'.pt ∈ T) →
  ∀ x : GPt X, x.pt ∈ B → ((derivedEtalePullback Λ x.x).obj c.P).IsLE 2
def StalkVanishingAboveZero (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (c : CorrespondenceWithTrace Λ f) (B : Set X), IsClosed B → (∀ x : RationalPointOver₂ f, x.pt ∉ B → {x' | c.Rel x' x}.Finite) →
  ∀ x : GPt X, x.pt ∉ B → ((derivedEtalePullback Λ x.x).obj c.P).IsLE 0
def VanOffY (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (c : CorrespondenceWithTrace Λ f) (Y : Set X), IsClosed Y → c.Img → (∀ x : RationalPointOver₂ f, x.pt ∉ Y → {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x 0) →
  ∀ ⦃V : SmallScheme₂⦄ (v : V ⟶ X) [IsOpenImmersion v], Set.range v ⊆ Yᶜ → (DerivedArrowOver.u v).comp c.τ v 0 = 0
namespace LocalisedOperatorVanishing
theorem trLe_pre {U X : SmallScheme₂} {κ : Type} [Field κ] (ι : U ⟶ X) [IsOpenImmersion ι] (f : X ⟶ Sp κ) (g : U ⟶ Sp κ)
    (hg : ι ≫ f = g) {Y : Set X} {d : ℕ} (h : TrLe f Y d) : TrLe g (ι.base ⁻¹' Y) d := by
  subst hg
  intro Ω _ _ x hx hp hr
  exact h Ω (x ≫ ι) (by rw [Category.assoc, hx]) inferInstance (by rintro _ ⟨p, rfl⟩; exact hr ⟨p, rfl⟩)
theorem u_comp {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) {fg : X ⟶ Z} {h : f ≫ g = fg} {hk} :
    (DerivedArrowOver.u (Λ := Λ) f).comp (DerivedArrowOver.u g) fg 0 h hk = DerivedArrowOver.u fg := DerivedArrowOver.cst_comp _ h
theorem trace_openComplement_eq_zero {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (hbd : VanBdP Λ l) (hst0 : StalkVanishingAboveZero Λ) (hoy : VanOffY Λ)
    {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {X Xb : SmallScheme₂} (fb : Xb ⟶ Sp κ) (j : X ⟶ Xb)
    [IsOpenImmersion j] [Good (j ≫ fb)] (hproj : IsProj fb) (n : ℕ) [SmoothOfRelativeDimension n (j ≫ fb)]
    (c : CorrespondenceWithTrace Λ (j ≫ fb)) (Y B : Set X) (hImg : c.Img) (hY : IsClosed Y) (hB : IsClosed B) (hBY : B ⊆ Y) (mY : ℕ)
    (hmY : mY + 1 ≤ n) (hTY : TrLe (j ≫ fb) Y mY) (hWt : ∀ x : RationalPointOver₂ (j ≫ fb), x.pt ∉ Y → c.IsCorrespondenceWeight x 0)
    (hFin : ∀ x : RationalPointOver₂ (j ≫ fb), x.pt ∉ B → {x' | c.Rel x' x}.Finite) :
    (DerivedArrowOver.u (openComplement₂ B hB).ι).comp c.τ (openComplement₂ B hB).ι 0 = 0 := by
  obtain ⟨τ', hτ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (openComplement₂ B hB).ι c.P).bij (𝟙 _) (openComplement₂ B hB).ι (Category.id_comp _) 0 0
    (add_zero 0) (done Λ _)).2 ((DerivedArrowOver.u (openComplement₂ B hB).ι).comp c.τ (openComplement₂ B hB).ι 0)
  simp only at hτ'
  have hsm : SmoothOfRelativeDimension n (((openComplement₂ B hB).ι ≫ j) ≫ fb) := by
    have := smoothOfRelativeDimension_comp 0 n (openComplement₂ B hB).ι (j ≫ fb)
    rw [zero_add, ← Category.assoc] at this; exact this
  have hT : IsClosed ((openComplement₂ B hB).ι.base ⁻¹' Y) := hY.preimage (openComplement₂ B hB).ι.base.hom.continuous
  obtain ⟨a, b, ha, hb⟩ := hbd hl (j ≫ fb) c
  have h0 : τ' = 0 := by
    refine EtaleDuality.stU Λ κ hl fb hproj ((openComplement₂ B hB).ι ≫ j) n _ hT mY 0
      (trLe_pre _ _ _ (Category.assoc _ _ _).symm hTY) (by omega) _
      ⟨a, b, by have := ha; infer_instance, by have := hb; infer_instance⟩ ?_ τ' (openComplement₂ _ hT).ι (openComplement₂ _ hT).range_ι ?_
    · intro x hx
      have hxB : (⟨x.Ω, x.x ≫ (openComplement₂ B hB).ι⟩ : GPt X).pt ∉ B := by
        have hp : (openComplement₂ B hB).ι x.pt ∈ Set.range (openComplement₂ B hB).ι := ⟨_, rfl⟩
        rw [(openComplement₂ B hB).range_ι] at hp; exact hp
      have h1 := hst0 (j ≫ fb) c B hB hFin _ hxB
      exact (DerivedCategory.TStructure.t).isLE_of_iso ((derivedPullbackCompIso Λ x.x (openComplement₂ B hB).ι _ rfl).app c.P).symm 0
    · apply ((DerivedArrowOver.cart_isCartesianOfDegree (openComplement₂ B hB).ι c.P).bij (openComplement₂ _ hT).ι ((openComplement₂ _ hT).ι ≫ (openComplement₂ B hB).ι) rfl 0 0
        (add_zero 0) (done Λ _)).1
      simp only [DerivedArrowOver.zero_comp]
      rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u (openComplement₂ _ hT).ι) τ' (DerivedArrowOver.cartesianArrow (openComplement₂ B hB).ι c.P) (Category.comp_id _) (Category.id_comp _)
        rfl (add_zero 0) (add_zero 0) (add_zero 0), hτ', ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u (openComplement₂ _ hT).ι) (DerivedArrowOver.u (openComplement₂ B hB).ι) c.τ
        rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), u_comp]
      refine hoy (j ≫ fb) c Y hY hImg (fun x hx => ⟨hFin x (fun h => hx (hBY h)), hWt x hx⟩) _ ?_
      rintro _ ⟨p, rfl⟩
      have hp : (openComplement₂ _ hT).ι p ∈ Set.range (openComplement₂ _ hT).ι := ⟨_, rfl⟩
      rw [(openComplement₂ _ hT).range_ι] at hp; exact hp
  rw [← hτ']; simp only [h0, DerivedArrowOver.zero_comp]
end LocalisedOperatorVanishing
theorem ccVan2' {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (hA : LocalisedArrowFunctoriality Λ) (hbd : VanBdP Λ l)
    (hst : StalkVanishingAboveTwo Λ l) (hst0 : StalkVanishingAboveZero Λ) (hoy : VanOffY Λ) : CCVan2' Λ l := by
  intro κ _ _ hl X Xb f _ fb j _ hproj hjf n _ c Y B hImg hY hB hBY hmY hmB hWt hFin hFib s₂ s₁ h n' y z hz
  obtain ⟨mB, hmB2, hTB⟩ := hmB
  obtain ⟨mY, hmY1, hTY⟩ := hmY
  subst hjf
  have hoffc := LocalisedOperatorVanishing.trace_openComplement_eq_zero hbd hst0 hoy hl fb j hproj n c Y B hImg hY hB hBY mY hmY1 hTY hWt hFin
  have hτ : c.τ = 0 := EtaleDuality.stU Λ κ hl fb hproj j n B hB mB 2 hTB (by omega) c.P (hbd hl _ c)
    (hst hl _ c B hImg hB hFib) c.τ (LocalisedOperatorVanishing.openComplement₂ B hB).ι (LocalisedOperatorVanishing.openComplement₂ B hB).range_ι hoffc
  exact LocalisedOperatorVanishing.op_zero c h (by rw [hτ]; exact LocalisedOperatorVanishing.lo_zero hA _) hz
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace StalkFibreCohomology
variable {Λ : Type} [CommRing Λ]
theorem stalk_fib {κ : Type} [Field κ] {X : SmallScheme₂} [IsQuasiCompactSeparated X] {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f) (x : GPt X) (b : ℤ)
    (h : ∀ n, b < n → Subsingleton (EtaleHypercohomology (done Λ (pullback c.c₂ x.x)) n)) :
    ((derivedEtalePullback Λ x.x).obj c.P).IsLE b := by
  have sq := IsPullback.of_hasPullback c.c₂ x.x
  obtain ⟨φ', hφ'⟩ := exists_isBC sq c.φ (DerivedArrowOver.u (pullback.fst c.c₂ x.x)) (DerivedArrowOver.cartesianArrow x.x c.P) (DerivedArrowOver.cst_isCartesianOfDegree _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := c.pbc.baseChangeAlong_of_properBaseChange x.x φ' c.φ _ _ hφ' (Loc.bdd_one _) c.hφ
  rw [isLE_iff_hypercohomology]
  intro n hn
  have hb := hp.acyc n n (zero_add n)
  have := h n hn
  exact ⟨fun a a' => hb.1 (Subsingleton.elim _ _)⟩
variable {l k : ℕ}
theorem natCast_ne_zero_at_geometric_point {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) (x : GPt X) (hl : (l : κ) ≠ 0) : (l : x.Ω) ≠ 0 := by
  intro h
  apply hl
  have e := map_natCast (Spec.preimage (x.x ≫ f)).hom l
  rw [h] at e
  exact (Spec.preimage (x.x ≫ f)).hom.injective (by rw [e, map_zero])
theorem stalk_isLE_of_trdeg_le [Coef Λ l k] {κ : Type} [Field κ] {X : SmallScheme₂} [IsQuasiCompactSeparated X] {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f) (x : GPt X)
    (hl : (l : κ) ≠ 0) (d : ℕ) (hd : ∀ (Ω : Type) [Field Ω] [Algebra x.Ω Ω] (y : Sp Ω ⟶ pullback c.c₂ x.x),
      y ≫ pullback.snd c.c₂ x.x = specMapOfRingHom₂ (algebraMap x.Ω Ω) → IsPreimmersion y → Algebra.trdeg x.Ω Ω ≤ d) :
    ((derivedEtalePullback Λ x.x).obj c.P).IsLE (2 * d) := by
  have sq := IsPullback.of_hasPullback c.c₂ x.x
  refine stalk_fib c x _ fun n hn => ?_
  have : IsProper (pullback.snd c.c₂ x.x) := inferInstance
  have hp : UniversalPushforwardBaseChange Λ (pullback.snd c.c₂ x.x) := c.pbc.bc sq
  have hl' : (l : x.Ω) ≠ 0 := natCast_ne_zero_at_geometric_point f x hl
  exact cohomologicalDim_proper (Λ := Λ) hl' (pullback.snd c.c₂ x.x) hp d hd (one Λ _) n hn
end StalkFibreCohomology
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def FibLe {X C : SmallScheme₂} (c₂ : C ⟶ X) (x : GPt X) (d : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra x.Ω Ω] (y : Sp Ω ⟶ pullback c₂ x.x),
    y ≫ pullback.snd c₂ x.x = specMapOfRingHom₂ (algebraMap x.Ω Ω) → IsPreimmersion y → Algebra.trdeg x.Ω Ω ≤ d
def FibBd : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] {C : SmallScheme₂} [IsQuasiCompactSeparated C]
  (c₂ : C ⟶ X) [IsProper c₂], ∃ d : ℕ, ∀ x : GPt X, FibLe c₂ x d
def CorrespondenceFibreBoundOverClosed : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] {C : SmallScheme₂} [IsQuasiCompactSeparated C]
  (c₁ c₂ : C ⟶ X) (ov : c₁ ≫ f = c₂ ≫ f) [IsProper c₂], IsClosedImmersion (pullback.lift c₁ c₂ ov) →
  ∀ B : Set X, IsClosed B → (∀ x : RationalPointOver₂ f, x.pt ∈ B → ∃ T : Set X, IsClosed T ∧ TrLe f T 1 ∧
    ∀ z : Sp κ ⟶ C, z ≫ c₂ = x.1 → (z ≫ c₁) (closedPoint κ) ∈ T) →
  ∀ x : GPt X, x.pt ∈ B → FibLe c₂ x 1
def CorrespondenceFiniteFibresOffClosed : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] {C : SmallScheme₂} [IsQuasiCompactSeparated C]
  (c₁ c₂ : C ⟶ X) (ov : c₁ ≫ f = c₂ ≫ f) [IsProper c₂], IsClosedImmersion (pullback.lift c₁ c₂ ov) →
  ∀ B : Set X, IsClosed B → (∀ x : RationalPointOver₂ f, x.pt ∉ B → {x' : RationalPointOver₂ f | ∃ z : Sp κ ⟶ C, z ≫ c₁ = x'.1 ∧ z ≫ c₂ = x.1}.Finite) →
  ∀ x : GPt X, x.pt ∉ B → FibLe c₂ x 0
def StalkVanishingAboveZeroImage (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] (c : CorrespondenceWithTrace Λ f) (B : Set X), c.Img → IsClosed B →
  (∀ x : RationalPointOver₂ f, x.pt ∉ B → {x' | c.Rel x' x}.Finite) → ∀ x : GPt X, x.pt ∉ B → ((derivedEtalePullback Λ x.x).obj c.P).IsLE 0
namespace GoodQuasiSeparated
variable {Λ : Type} [CommRing Λ] {l k : ℕ}
theorem qs_of_good₂ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [h : Good f] : IsQuasiCompactSeparated X := h.qs
end GoodQuasiSeparated
open GoodQuasiSeparated
theorem stalkVanishingAboveZero' {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hF : CorrespondenceFiniteFibresOffClosed) : StalkVanishingAboveZeroImage Λ l := by
  intro κ _ _ hl X f _ c B hImg hB hFin x hx
  have := qs_of_good₂ f
  simpa using StalkFibreCohomology.stalk_isLE_of_trdeg_le c x hl 0 (hF f c.c₁ c.c₂ c.ov hImg B hB hFin x hx)
theorem vanStkB {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hF : CorrespondenceFibreBoundOverClosed) : StalkVanishingAboveTwo Λ l := by
  intro κ _ _ hl X f _ c B hImg hB hT x hx
  have := qs_of_good₂ f
  exact StalkFibreCohomology.stalk_isLE_of_trdeg_le c x hl 1 (hF f c.c₁ c.c₂ c.ov hImg B hB (fun x' hx' => by
    obtain ⟨T, hT1, hT2, hT3⟩ := hT x' hx'
    exact ⟨T, hT1, hT2, fun z hz => hT3 ⟨z ≫ c.c₁, by rw [Category.assoc, c.ov, ← Category.assoc, hz, x'.2]⟩ ⟨z, rfl, hz⟩⟩) x hx)
theorem vanBdP {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hF : FibBd) : VanBdP Λ l := by
  intro κ _ _ hl X f _ c
  have := qs_of_good₂ f
  obtain ⟨d, hd⟩ := hF f c.c₂
  exact ⟨0, 2 * d, push_isGE c.hφ 0, isLE_of_small _ _ fun x _ => StalkFibreCohomology.stalk_isLE_of_trdeg_le c x hl d (hd x)⟩
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace TraceVanishingOffLocus
open LocalisedOperatorVanishing
theorem trace_complement_eq_zero_of_finite {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (hbd : VanBdP Λ l) (hst0 : StalkVanishingAboveZeroImage Λ l) (hoy : VanOffY Λ)
    {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {X Xb : SmallScheme₂} (fb : Xb ⟶ Sp κ) (j : X ⟶ Xb)
    [IsOpenImmersion j] [Good (j ≫ fb)] (hproj : IsProj fb) (n : ℕ) [SmoothOfRelativeDimension n (j ≫ fb)]
    (c : CorrespondenceWithTrace Λ (j ≫ fb)) (Y B : Set X) (hImg : c.Img) (hY : IsClosed Y) (hB : IsClosed B) (hBY : B ⊆ Y) (mY : ℕ)
    (hmY : mY + 1 ≤ n) (hTY : TrLe (j ≫ fb) Y mY) (hWt : ∀ x : RationalPointOver₂ (j ≫ fb), x.pt ∉ Y → c.IsCorrespondenceWeight x 0)
    (hFin : ∀ x : RationalPointOver₂ (j ≫ fb), x.pt ∉ B → {x' | c.Rel x' x}.Finite) :
    (DerivedArrowOver.u (openComplement₂ B hB).ι).comp c.τ (openComplement₂ B hB).ι 0 = 0 := by
  obtain ⟨τ', hτ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (openComplement₂ B hB).ι c.P).bij (𝟙 _) (openComplement₂ B hB).ι (Category.id_comp _) 0 0
    (add_zero 0) (done Λ _)).2 ((DerivedArrowOver.u (openComplement₂ B hB).ι).comp c.τ (openComplement₂ B hB).ι 0)
  simp only at hτ'
  have hsm : SmoothOfRelativeDimension n (((openComplement₂ B hB).ι ≫ j) ≫ fb) := by
    have := smoothOfRelativeDimension_comp 0 n (openComplement₂ B hB).ι (j ≫ fb)
    rw [zero_add, ← Category.assoc] at this; exact this
  have hT : IsClosed ((openComplement₂ B hB).ι.base ⁻¹' Y) := hY.preimage (openComplement₂ B hB).ι.base.hom.continuous
  obtain ⟨a, b, ha, hb⟩ := hbd hl (j ≫ fb) c
  have h0 : τ' = 0 := by
    refine EtaleDuality.stU Λ κ hl fb hproj ((openComplement₂ B hB).ι ≫ j) n _ hT mY 0
      (trLe_pre _ _ _ (Category.assoc _ _ _).symm hTY) (by omega) _
      ⟨a, b, by have := ha; infer_instance, by have := hb; infer_instance⟩ ?_ τ' (openComplement₂ _ hT).ι (openComplement₂ _ hT).range_ι ?_
    · intro x hx
      have hxB : (⟨x.Ω, x.x ≫ (openComplement₂ B hB).ι⟩ : GPt X).pt ∉ B := by
        have hp : (openComplement₂ B hB).ι x.pt ∈ Set.range (openComplement₂ B hB).ι := ⟨_, rfl⟩
        rw [(openComplement₂ B hB).range_ι] at hp; exact hp
      have h1 := hst0 hl (j ≫ fb) c B hImg hB hFin _ hxB
      exact (DerivedCategory.TStructure.t).isLE_of_iso ((derivedPullbackCompIso Λ x.x (openComplement₂ B hB).ι _ rfl).app c.P).symm 0
    · apply ((DerivedArrowOver.cart_isCartesianOfDegree (openComplement₂ B hB).ι c.P).bij (openComplement₂ _ hT).ι ((openComplement₂ _ hT).ι ≫ (openComplement₂ B hB).ι) rfl 0 0
        (add_zero 0) (done Λ _)).1
      simp only [DerivedArrowOver.zero_comp]
      rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u (openComplement₂ _ hT).ι) τ' (DerivedArrowOver.cartesianArrow (openComplement₂ B hB).ι c.P) (Category.comp_id _) (Category.id_comp _)
        rfl (add_zero 0) (add_zero 0) (add_zero 0), hτ', ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u (openComplement₂ _ hT).ι) (DerivedArrowOver.u (openComplement₂ B hB).ι) c.τ
        rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), u_comp]
      refine hoy (j ≫ fb) c Y hY hImg (fun x hx => ⟨hFin x (fun h => hx (hBY h)), hWt x hx⟩) _ ?_
      rintro _ ⟨p, rfl⟩
      have hp : (openComplement₂ _ hT).ι p ∈ Set.range (openComplement₂ _ hT).ι := ⟨_, rfl⟩
      rw [(openComplement₂ _ hT).range_ι] at hp; exact hp
  rw [← hτ']; simp only [h0, DerivedArrowOver.zero_comp]
end TraceVanishingOffLocus
theorem ccVan2'' {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (hA : LocalisedArrowFunctoriality Λ) (hbd : VanBdP Λ l)
    (hst : StalkVanishingAboveTwo Λ l) (hst0 : StalkVanishingAboveZeroImage Λ l) (hoy : VanOffY Λ) : CCVan2' Λ l := by
  intro κ _ _ hl X Xb f _ fb j _ hproj hjf n _ c Y B hImg hY hB hBY hmY hmB hWt hFin hFib s₂ s₁ h n' y z hz
  obtain ⟨mB, hmB2, hTB⟩ := hmB
  obtain ⟨mY, hmY1, hTY⟩ := hmY
  subst hjf
  have hoffc := TraceVanishingOffLocus.trace_complement_eq_zero_of_finite hbd hst0 hoy hl fb j hproj n c Y B hImg hY hB hBY mY hmY1 hTY hWt hFin
  have hτ : c.τ = 0 := EtaleDuality.stU Λ κ hl fb hproj j n B hB mB 2 hTB (by omega) c.P (hbd hl _ c)
    (hst hl _ c B hImg hB hFib) c.τ (LocalisedOperatorVanishing.openComplement₂ B hB).ι (LocalisedOperatorVanishing.openComplement₂ B hB).range_ι hoffc
  exact LocalisedOperatorVanishing.op_zero c h (by rw [hτ]; exact LocalisedOperatorVanishing.lo_zero hA _) hz
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing MiddleDegreeVanishing
noncomputable section
namespace DerivedPatching.PointwiseVanishingCriterion₂
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem zero_via {e : W ⟶ X} {A B : D Λ W} {L M : D Λ X} {a : DerivedArrowOver e 0 A L} (ha : a.IsCartesianOfDegree) (b : DerivedArrowOver e 0 B L)
    (ψ : DerivedArrowOver (𝟙 X) 0 L M) (h : a.comp ψ e 0 = 0) : b.comp ψ e 0 = 0 := by
  obtain ⟨b', rfl⟩ := (ha.bij (𝟙 W) e (Category.id_comp e) 0 0 (add_zero 0) B).2 b
  rw [DerivedArrowOver.comp_assoc b' a ψ (Category.id_comp e) (Category.comp_id e) (Category.comp_id e) (add_zero 0) (add_zero 0)
    (add_zero 0), h, DerivedArrowOver.comp_zero]
theorem zero_iff {e : W ⟶ X} {A : D Λ W} {P J : D Λ X} {θ : DerivedArrowOver (𝟙 X) 0 P J}
    (c : ((DerivedArrowOver.cartesianArrow e P).comp θ e 0).IsCartesianOfDegree) (d : DerivedArrowOver e 0 A P) : d.comp θ e 0 = 0 ↔ d = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, DerivedArrowOver.zero_comp]⟩
  obtain ⟨β, rfl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree e P).bij (𝟙 W) e (Category.id_comp e) 0 0 (add_zero 0) A).2 d
  rw [DerivedArrowOver.comp_assoc β (DerivedArrowOver.cartesianArrow e P) θ (Category.id_comp e) (Category.comp_id e) (Category.comp_id e) (add_zero 0)
    (add_zero 0) (add_zero 0)] at h
  have : β = 0 := (c.bij (𝟙 W) e (Category.id_comp e) 0 0 (add_zero 0) A).1 (by
    show β.comp _ e 0 _ _ = (0 : DerivedArrowOver (𝟙 W) 0 A _).comp _ e 0 _ _
    rw [h, DerivedArrowOver.zero_comp])
  simp only [this, DerivedArrowOver.zero_comp]
theorem isCartesianOfDegree_of_points₃ {e : W ⟶ X} {P J : D Λ X} (θ : DerivedArrowOver (𝟙 X) 0 P J)
    (h : ∀ y : GPt W, ((DerivedArrowOver.cartesianArrow (y.x ≫ e) P).comp θ (y.x ≫ e) 0).IsCartesianOfDegree) : ((DerivedArrowOver.cartesianArrow e P).comp θ e 0).IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_
  rw [← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x _) (DerivedArrowOver.cartesianArrow e P) θ rfl (Category.comp_id e) (Category.comp_id _) (add_zero 0)
    (add_zero 0) (add_zero 0)]
  exact (res_comp_iff (h x) _).1 (DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _)
theorem lo_zero_iff (s : ClosedPair X) {M K : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 M K) (e : W ⟶ X)
    (he : ∀ y : GPt W, (y.map e).pt ∈ s.T ∧ (y.map e).pt ∉ s.T') :
    (DerivedArrowOver.cartesianArrow e (LocalisedObject s M)).comp (lo (s' := s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ) e 0 = 0 ↔
      (DerivedArrowOver.cartesianArrow e M).comp φ e 0 = 0 := by
  obtain ⟨ψ₁, h1, h2⟩ := lo_spec (s' := s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ
  have cρ : ∀ N : D Λ X, ((DerivedArrowOver.cartesianArrow e (lc s N).P).comp (lc s N).ρ e 0).IsCartesianOfDegree := fun N =>
    isCartesianOfDegree_of_points₃ _ fun y => (lc s N).hρ.2 (y.map e) (he y).1
  have cι : ∀ N : D Λ X, ((DerivedArrowOver.cartesianArrow e (lc s N).P).comp (lc s N).ι e 0).IsCartesianOfDegree := fun N =>
    isCartesianOfDegree_of_points₃ _ fun y => (lc s N).hι.2 (y.map e) (he y).2
  have cid := Category.comp_id e
  have cx := Category.comp_id (𝟙 X)
  have ea : ((DerivedArrowOver.cartesianArrow e (lc s M).P).comp (lc s M).ι e 0).comp (lo (s' := s) (s := s) ⟨subset_rfl, subset_rfl⟩ φ) e 0 =
      ((DerivedArrowOver.cartesianArrow e (lc s M).P).comp ψ₁ e 0).comp (lc s K).ι e 0 :=
    (DerivedArrowOver.comp_assoc _ (lc s M).ι _ cid cx cid (add_zero 0) (add_zero 0) (add_zero 0)).trans
      ((congrArg (fun t => (DerivedArrowOver.cartesianArrow e (lc s M).P).comp t e 0) h2).trans
        (DerivedArrowOver.comp_assoc _ ψ₁ (lc s K).ι cid cx cid (add_zero 0) (add_zero 0) (add_zero 0)).symm)
  have eb : ((DerivedArrowOver.cartesianArrow e (lc s M).P).comp (lc s M).ρ e 0).comp φ e 0 =
      ((DerivedArrowOver.cartesianArrow e (lc s M).P).comp ψ₁ e 0).comp (lc s K).ρ e 0 :=
    (DerivedArrowOver.comp_assoc _ (lc s M).ρ φ cid cx cid (add_zero 0) (add_zero 0) (add_zero 0)).trans
      ((congrArg (fun t => (DerivedArrowOver.cartesianArrow e (lc s M).P).comp t e 0) h1.symm).trans
        (DerivedArrowOver.comp_assoc _ ψ₁ (lc s K).ρ cid cx cid (add_zero 0) (add_zero 0) (add_zero 0)).symm)
  constructor
  · intro H
    have h3 := (zero_iff (cι K) _).1 (ea.symm.trans (zero_via (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _ H))
    exact zero_via (cρ M) _ _ (eb.trans ((zero_iff (cρ K) _).2 h3))
  · intro H
    have h3 := (zero_iff (cρ K) _).1 (eb.symm.trans (zero_via (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _ H))
    exact zero_via (cι M) _ _ (ea.trans ((zero_iff (cι K) _).2 h3))
theorem vanOn_localisation (s : ClosedPair X) (K : D Λ X) : VanOn (LocalisedObject s K) {p | p ∈ s.T → p ∈ s.T'} := fun x hx => by
  by_cases h' : x.pt ∈ s.T'
  · exact (lc s K).hι.1 x h'
  · have h'' : x.pt ∉ s.T := fun hh => h' (hx hh)
    exact cpt_isZero_of_isCartesianOfDegree ((lc s K).hι.2 x h') ((lc s K).hρ.1 x h'')
theorem ofD₀_surj {K L : D Λ X} (α : DerivedArrowOver (𝟙 X) 0 K L) : ∃ m : L ⟶ K, DerivedArrowOver.ofD₀ m = α := by
  obtain ⟨b, rfl⟩ := (DerivedArrowOver.ofD_bijective K L 0).2 α
  refine ⟨b ≫ (shiftFunctorZero' (D Λ X) (0 : ℤ) rfl).hom.app K, ?_⟩
  simp [DerivedArrowOver.ofD₀, ShiftedHom.mk₀]
theorem mk₀_inj {A B : D Λ X} {m m' : A ⟶ B} (h : ShiftedHom.mk₀ (0 : ℤ) rfl m = ShiftedHom.mk₀ (0 : ℤ) rfl m') : m = m' := by
  have h' : m ≫ (shiftFunctorZero' (D Λ X) (0 : ℤ) rfl).inv.app B = m' ≫ (shiftFunctorZero' (D Λ X) (0 : ℤ) rfl).inv.app B := by
    simpa [ShiftedHom.mk₀] using h
  exact (cancel_mono _).1 h'
theorem cart_comp_ofD_hom_eq_mk_map (x : W ⟶ X) {A E : D Λ X} (m : A ⟶ E) :
    ((DerivedArrowOver.cartesianArrow x E).comp (DerivedArrowOver.ofD₀ m) x 0).hom = ShiftedHom.mk₀ (0 : ℤ) rfl ((derivedEtalePullback Λ x).map m) := by
  rw [DerivedArrowOver.ofD₀, DerivedArrowOver.comp_ofD_hom _ _ (add_zero 0), ShiftedHom.map_mk₀]
  simp [DerivedArrowOver.cartesianArrow, DerivedArrowOver.mk, DerivedArrowOver.hom]
theorem d_ext_closed {κ : Type} [Field κ] [IsAlgClosed κ] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] {A E : D Λ X}
    [A.IsLE 0] [A.IsGE 0] [E.IsLE 0] [E.IsGE 0] (m : A ⟶ E)
    (h : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → (derivedEtalePullback Λ x).map m = 0) : m = 0 := by
  obtain ⟨F, ⟨eF⟩⟩ := A.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  obtain ⟨G, ⟨eG⟩⟩ := E.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  obtain ⟨a, ha⟩ := (singleTerm₂ Λ X).map_surjective (eF.inv ≫ m ≫ eG.hom)
  have h0 : a = 0 := sh_ext_closed f a 0 fun x hx => by
    rw [Functor.map_zero]
    apply (singleTerm₂ Λ (Sp κ)).map_injective
    have n := ((pb Λ x).mapDerivedCategorySingleFunctor 0).hom.naturality a
    simp only [Functor.comp_map] at n
    rw [ha, Functor.map_comp, Functor.map_comp, h x hx] at n
    simp only [zero_comp, comp_zero] at n
    rw [Functor.map_zero]
    exact (cancel_epi _).1 (by rw [← n, comp_zero])
  rw [h0, Functor.map_zero] at ha
  have := ha.symm
  rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at this
theorem d_ext_pt {Ω : Type} [Field Ω] [IsSepClosed Ω] {Q R : D Λ (Sp Ω)} [Q.IsLE 0] [Q.IsGE 0] [R.IsLE 0] [R.IsGE 0]
    (m : Q ⟶ R) (h : ∀ w : done Λ (Sp Ω) ⟶ Q, w ≫ m = 0) : m = 0 := by
  obtain ⟨F, ⟨eF⟩⟩ := Q.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  obtain ⟨G, ⟨eG⟩⟩ := R.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  obtain ⟨a, ha⟩ := (singleTerm₂ Λ (Sp Ω)).map_surjective (eF.inv ≫ m ≫ eG.hom)
  have := one_projective_3a Λ (Ω := Ω)
  have hz : IsZero (image a) := one_gen_3a Λ (Ω := Ω) _ fun g => by
    have h1 : Projective.factorThru g (factorThruImage a) ≫ a = 0 := by
      apply (singleTerm₂ Λ (Sp Ω)).map_injective
      rw [Functor.map_comp, Functor.map_zero, ha]
      have := h ((singleTerm₂ Λ (Sp Ω)).map (Projective.factorThru g (factorThruImage a)) ≫ eF.inv)
      have h2 := congrArg (· ≫ eG.hom) this
      simpa using h2
    have h3 : g = Projective.factorThru g (factorThruImage a) ≫ factorThruImage a := (Projective.factorThru_comp _ _).symm
    rw [← cancel_mono (image.ι a), zero_comp, h3, Category.assoc, image.fac, h1]
  have h0 : a = 0 := by rw [← image.fac a, hz.eq_of_src (image.ι a) 0, comp_zero]
  rw [h0, Functor.map_zero] at ha
  have := ha.symm
  rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at this
end DerivedPatching.PointwiseVanishingCriterion₂
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing MiddleDegreeVanishing
noncomputable section
namespace DerivedPatching.PointwiseVanishingCriterion₂
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
abbrev correspondenceFibre (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) : SmallScheme₂ := pullback c.c₂ x.1
abbrev correspondenceFibreIncl (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) : correspondenceFibre c x ⟶ c.C := pullback.fst c.c₂ x.1
abbrev correspondenceFibreProj (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) : correspondenceFibre c x ⟶ Sp κ := pullback.snd c.c₂ x.1
abbrev correspondenceFibreMap (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) : correspondenceFibre c x ⟶ X := correspondenceFibreIncl c x ≫ c.c₁
theorem correspondenceFibreIncl_comp_snd (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) : correspondenceFibreIncl c x ≫ c.c₂ = correspondenceFibreProj c x ≫ x.1 := pullback.condition
theorem correspondenceFibreMap_comp (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) : correspondenceFibreMap c x ≫ f = correspondenceFibreProj c x := by
  rw [Category.assoc, c.ov, ← Category.assoc, correspondenceFibreIncl_comp_snd, Category.assoc, x.2, Category.comp_id]
theorem fib_inj (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (x : RationalPointOver₂ f) {y₁ y₂ : Sp κ ⟶ correspondenceFibre c x} (h₁ : y₁ ≫ correspondenceFibreProj c x = y₂ ≫ correspondenceFibreProj c x)
    (h₂ : y₁ ≫ correspondenceFibreMap c x = y₂ ≫ correspondenceFibreMap c x) : y₁ = y₂ := by
  have hI' : IsClosedImmersion (pullback.lift c.c₁ c.c₂ c.ov) := hI
  have e : y₁ ≫ correspondenceFibreIncl c x = y₂ ≫ correspondenceFibreIncl c x := (cancel_mono (pullback.lift c.c₁ c.c₂ c.ov)).1
    (pullback.hom_ext (by simp only [Category.assoc, pullback.lift_fst]; exact h₂) (by
      simp only [Category.assoc, pullback.lift_snd]
      rw [correspondenceFibreIncl_comp_snd, ← Category.assoc, ← Category.assoc, h₁]))
  exact pullback.hom_ext e h₁
theorem fib_cl (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] (hfin : {x' | c.Rel x' x}.Finite) :
    closedPoints (correspondenceFibre c x) = Set.univ ∧ (Set.univ : Set (correspondenceFibre c x)).Finite := by
  have := hfin.to_subtype
  have hk : ∀ q : closedPoints (correspondenceFibre c x), pointOfClosedPoint (correspondenceFibreProj c x) q.1 q.2 ≫ correspondenceFibreProj c x = 𝟙 _ := fun q =>
    pointOfClosedPoint_comp _ _ _
  have hr : ∀ q : closedPoints (correspondenceFibre c x), (pointOfClosedPoint (correspondenceFibreProj c x) q.1 q.2 ≫ correspondenceFibreMap c x) ≫ f = 𝟙 _ := fun q => by
    rw [Category.assoc, correspondenceFibreMap_comp, hk]
  have : Finite (closedPoints (correspondenceFibre c x)) := Finite.of_injective (β := {x' | c.Rel x' x})
    (fun q => ⟨⟨_, hr q⟩, pointOfClosedPoint (correspondenceFibreProj c x) q.1 q.2 ≫ correspondenceFibreIncl c x, by simp, by
      show _ = x.1
      rw [Category.assoc, correspondenceFibreIncl_comp_snd, ← Category.assoc, hk, Category.id_comp]⟩) (fun q q' h => by
      have h' := congrArg (fun t => t.1.1) h
      have e := fib_inj c hI x ((hk q).trans (hk q').symm) h'
      have e2 := congrArg (fun t : Sp κ ⟶ correspondenceFibre c x => t (closedPoint κ)) e
      exact Subtype.ext ((pointOfClosedPoint_apply _ _ _ _).symm.trans (e2.trans (pointOfClosedPoint_apply _ _ _ _))))
  have hc : IsClosed (closedPoints (correspondenceFibre c x)) := by
    rw [← Set.biUnion_of_singleton (closedPoints (correspondenceFibre c x))]
    exact (Set.toFinite _).isClosed_biUnion fun q hq => hq
  have := LocallyOfFiniteType.jacobsonSpace (correspondenceFibreProj c x)
  have e : closedPoints (correspondenceFibre c x) = Set.univ := by rw [← closure_closedPoints, hc.closure_eq]
  exact ⟨e, e ▸ Set.toFinite _⟩
theorem isFinite_correspondenceFibreMap (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] [IsSeparated f]
    (hfin : {x' | c.Rel x' x}.Finite) : IsFinite (correspondenceFibreMap c x) := by
  have hf := (fib_cl c hI x hfin).2
  have : LocallyQuasiFinite (correspondenceFibreProj c x) := .of_finite_preimage_singleton _ fun _ => hf.subset (Set.subset_univ _)
  have : IsProper (correspondenceFibreMap c x ≫ f) := by rw [correspondenceFibreMap_comp]; infer_instance
  have : LocallyQuasiFinite (correspondenceFibreMap c x ≫ f) := by rw [correspondenceFibreMap_comp]; infer_instance
  have := IsProper.of_comp (correspondenceFibreMap c x) f
  have := LocallyQuasiFinite.of_comp (correspondenceFibreMap c x) f
  exact IsFinite.of_isProper_of_locallyQuasiFinite _
def correspondenceFibreImage (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) : Set X := Set.range (correspondenceFibreMap c x)
theorem isClosed_correspondenceFibreImage (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] [IsSeparated f]
    (hfin : {x' | c.Rel x' x}.Finite) : IsClosed (correspondenceFibreImage c x) := by
  have := isFinite_correspondenceFibreMap c hI x hfin
  exact (correspondenceFibreMap c x).isClosedMap.isClosed_range
theorem fib_adm (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) (hx : IsClosed {x.pt}) (hT : IsClosed (correspondenceFibreImage c x)) :
    c.Adm (ClosedPair.pt x hx) (ClosedPair.cl (correspondenceFibreImage c x) hT) := by
  refine ⟨fun t ht => ?_, fun t ht => ht⟩
  have h1 : t ∈ Set.range (correspondenceFibreIncl c x) := by
    rw [Scheme.Pullback.range_fst]; exact ⟨closedPoint κ, Eq.symm ht⟩
  obtain ⟨q, rfl⟩ := h1
  exact ⟨q, by simp [correspondenceFibreMap]⟩
theorem fib_sec (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) {y : Sp κ ⟶ correspondenceFibre c x} (h : y ≫ correspondenceFibreIncl c x ≫ c.c₂ ≫ f = 𝟙 _) :
    y ≫ correspondenceFibreProj c x = 𝟙 _ := by
  have e : correspondenceFibreIncl c x ≫ c.c₂ ≫ f = correspondenceFibreProj c x := by
    rw [← Category.assoc, correspondenceFibreIncl_comp_snd, Category.assoc, x.2, Category.comp_id]
  rwa [e] at h
theorem acycG (hA : LocalisedArrowFunctoriality Λ) (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] [IsSeparated f]
    (hfin : {x' | c.Rel x' x}.Finite) (hT : IsClosed (correspondenceFibreImage c x))
    (h : (ClosedPair.univ (correspondenceFibre c x)).ClosedPairMapsTo (correspondenceFibreMap c x) (ClosedPair.cl (correspondenceFibreImage c x) hT)) : (lo (Λ := Λ) h (DerivedArrowOver.u (correspondenceFibreMap c x))).Acyc := by
  have := isFinite_correspondenceFibreMap c hI x hfin
  have hcl := (fib_cl c hI x hfin).1
  refine hA.2.2.2.2.2.2 f h (fun x' hx' _ => ?_) (fun y _ _ _ => ⟨⟨_, rfl⟩, fun h => h⟩)
  obtain ⟨q, hq⟩ := hx'
  have qc : q ∈ closedPoints (correspondenceFibre c x) := hcl ▸ Set.mem_univ q
  have hy0 := pointOfClosedPoint_comp (correspondenceFibreProj c x) q qc
  have e0 : pointOfClosedPoint (correspondenceFibreProj c x) q qc ≫ correspondenceFibreMap c x = x'.1 :=
    ext_of_apply_closedPoint_eq f (by rw [Category.assoc, correspondenceFibreMap_comp, hy0]) x'.2 (by
      show correspondenceFibreMap c x (pointOfClosedPoint (correspondenceFibreProj c x) q qc (closedPoint κ)) = _
      exact (congrArg (correspondenceFibreMap c x) (pointOfClosedPoint_apply (correspondenceFibreProj c x) q qc _)).trans hq)
  refine ⟨pointOfClosedPoint (correspondenceFibreProj c x) q qc, ⟨e0, trivial, fun h => h⟩, fun y hy => ?_⟩
  have e1 : y ≫ correspondenceFibreProj c x = 𝟙 _ := by rw [← correspondenceFibreMap_comp, ← Category.assoc, hy.1, x'.2]
  exact fib_inj c hI x (e1.trans hy0.symm) (hy.1.trans e0.symm)
theorem acycJ (hA : LocalisedArrowFunctoriality Λ) (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] [IsSeparated f] (hx : IsClosed {x.pt})
    (h : (ClosedPair.univ (correspondenceFibre c x)).ClosedPairMapsTo (correspondenceFibreIncl c x) (ClosedPair.pre c.c₂ (ClosedPair.pt x hx))) : (lo (Λ := Λ) h (DerivedArrowOver.u (correspondenceFibreIncl c x))).Acyc := by
  have : IsClosedImmersion (x.1 ≫ f) := by rw [x.2]; infer_instance
  have : IsClosedImmersion x.1 := .of_comp x.1 f
  refine hA.2.2.2.2.2.2 (c.c₂ ≫ f) h (fun z hz _ => ?_) (fun y hy _ _ => ?_)
  · have e : z.1 ≫ c.c₂ = x.1 := ext_of_apply_closedPoint_eq f (by rw [Category.assoc]; exact z.2) x.2 hz
    refine ⟨pullback.lift z.1 (𝟙 _) (by rw [e, Category.id_comp]), ⟨pullback.lift_fst _ _ _, trivial, fun h => h⟩,
      fun y hy => pullback.hom_ext (by rw [pullback.lift_fst]; exact hy.1) ?_⟩
    rw [pullback.lift_snd]
    refine fib_sec c x ?_
    rw [← Category.assoc, hy.1]; exact z.2
  · have e1 := fib_sec c x hy
    have e2 : (y ≫ correspondenceFibreIncl c x) ≫ c.c₂ = x.1 := by rw [Category.assoc, correspondenceFibreIncl_comp_snd, ← Category.assoc, e1, Category.id_comp]
    refine ⟨?_, fun h => h⟩
    show c.c₂ ((y ≫ correspondenceFibreIncl c x) (closedPoint κ)) = x.pt
    exact congrArg (fun t : Sp κ ⟶ X => t (closedPoint κ)) e2
theorem localisedCohomologyPullback_comp_of_le {Z Y : SmallScheme₂} {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X) (hg : g ≫ g' = gg)
    (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s) (n : ℤ) (y : LocallyClosedCohomology Λ s n) :
    localisedCohomologyPullback h n (localisedCohomologyPullback h' n y) = localisedCohomologyPullback h'' n y := by
  show (lo h (DerivedArrowOver.u g)).act ((lo h' (DerivedArrowOver.u g')).act y n) n = (lo h'' (DerivedArrowOver.u gg)).act y n
  rw [DerivedArrowOver.act_act _ _ _ hg (zero_add n) (zero_add n) (add_zero 0), LocalisedArrowComposition.lo_comp' gg hg h h' h'' _ _ (add_zero 0),
    LocalisedOperatorVanishing.u_comp]
theorem fib_surj (hA : LocalisedArrowFunctoriality Λ) (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] [IsSeparated f]
    (hx : IsClosed {x.pt}) (hfin : {x' | c.Rel x' x}.Finite) (hT : IsClosed (correspondenceFibreImage c x))
    (a : LocallyClosedCohomology Λ (ClosedPair.pre c.c₂ (ClosedPair.pt x hx)) 0) : ∃ y, localisedCohomologyPullback (fib_adm c x hx hT) 0 y = a := by
  have h2 : (ClosedPair.univ (correspondenceFibre c x)).ClosedPairMapsTo (correspondenceFibreIncl c x) (ClosedPair.pre c.c₂ (ClosedPair.pt x hx)) := by
    refine ⟨fun q _ => ?_, fun q h => h⟩
    show c.c₂ (correspondenceFibreIncl c x q) = x.pt
    rw [← Scheme.Hom.comp_apply, correspondenceFibreIncl_comp_snd, Scheme.Hom.comp_apply]
    exact congrArg x.1 (Subsingleton.elim _ _)
  have h3 : (ClosedPair.univ (correspondenceFibre c x)).ClosedPairMapsTo (correspondenceFibreMap c x) (ClosedPair.cl (correspondenceFibreImage c x) hT) := ⟨fun q _ => ⟨q, rfl⟩, fun q h => h⟩
  obtain ⟨y, hy⟩ := (acycG hA c hI x hfin hT h3 0 0 (add_zero 0)).2 (localisedCohomologyPullback h2 0 a)
  refine ⟨y, (acycJ hA c x hx h2 0 0 (add_zero 0)).1 ?_⟩
  exact (localisedCohomologyPullback_comp_of_le _ rfl h2 (fib_adm c x hx hT) h3 0 y).trans hy
theorem main_pt (hA : LocalisedArrowFunctoriality Λ) (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] [IsSeparated f]
    (hx : IsClosed {x.pt}) (hfin : {x' | c.Rel x' x}.Finite) (hw : c.IsCorrespondenceWeight x 0) (w : EtaleHypercohomology (LocalisedObject (ClosedPair.pt x hx) c.P) 0) :
    (lo (s' := ClosedPair.pt x hx) (s := ClosedPair.pt x hx) ⟨subset_rfl, subset_rfl⟩ c.τ).act w 0 = 0 := by
  have hT := isClosed_correspondenceFibreImage c hI x hfin
  obtain ⟨y, hy⟩ := fib_surj hA c hI x hx hfin hT
    ((lo (s' := ClosedPair.pre c.c₂ (ClosedPair.pt x hx)) (s := ClosedPair.pt x hx) ⟨subset_rfl, subset_rfl⟩ c.φ).act w 0)
  have hev := hw.2 hx _ hT (fib_adm c x hx hT) y _ ⟨w, hy.symm, rfl⟩
  rw [Finsupp.sum_zero_index] at hev
  have hle : (ClosedPair.univ (Sp κ)).ClosedPairMapsTo x.1 (ClosedPair.pt x hx) :=
    ⟨fun q _ => congrArg x.1 (Subsingleton.elim _ _), fun q h => h⟩
  rw [evL, dif_pos hle] at hev
  have : IsClosedImmersion (x.1 ≫ f) := by rw [x.2]; infer_instance
  have : IsClosedImmersion x.1 := .of_comp x.1 f
  have ha : (lo (Λ := Λ) hle (DerivedArrowOver.u x.1)).Acyc := by
    refine hA.2.2.2.2.2.2 f hle (fun x' hx' _ => ?_) (fun y _ _ _ => ⟨?_, fun h => h⟩)
    · have e : x.1 = x'.1 := ext_of_apply_closedPoint_eq f x.2 x'.2 (Eq.symm hx')
      refine ⟨𝟙 _, ⟨by rw [Category.id_comp, e], trivial, fun h => h⟩, fun y hy => ?_⟩
      have := congrArg (· ≫ f) hy.1
      simpa [Category.assoc, x'.2, x.2, e] using this
    · show x.1 (y (closedPoint κ)) = x.pt
      exact congrArg x.1 (Subsingleton.elim _ _)
  exact (ha 0 0 (add_zero 0)).1 (hev.trans (map_zero (localisedCohomologyPullback hle 0)).symm)
end DerivedPatching.PointwiseVanishingCriterion₂
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing MiddleDegreeVanishing
noncomputable section
namespace DerivedPatching.PointwiseVanishingCriterion₂
variable {Λ : Type} [CommRing Λ] {W X : SmallScheme₂}
theorem isLE_zero_of_isCartesianOfDegree {e : W ⟶ X} {A B : D Λ W} {L : D Λ X} {a : DerivedArrowOver e 0 A L} {b : DerivedArrowOver e 0 B L} (ha : a.IsCartesianOfDegree)
    (hb : b.IsCartesianOfDegree) [B.IsLE 0] : A.IsLE 0 := by
  obtain ⟨a', rfl⟩ := (hb.bij (𝟙 W) e (Category.id_comp e) 0 0 (add_zero 0) A).2 a
  exact EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ ha hb) 0 0 (add_zero 0)
theorem localisation_isLE_of_stalks (s : ClosedPair X) (K : D Λ X)
    (hs : ∀ x : GPt X, x.pt ∈ s.T → x.pt ∉ s.T' → ((derivedEtalePullback Λ x.x).obj K).IsLE 0) : (LocalisedObject s K).IsLE 0 :=
  isLE_of_small _ _ fun x _ => by
    by_cases h : x.pt ∈ s.T ∧ x.pt ∉ s.T'
    · have := hs x h.1 h.2
      have : ((derivedEtalePullback Λ x.x).obj (lc s K).P).IsLE 0 := isLE_zero_of_isCartesianOfDegree ((lc s K).hρ.2 x h.1) (DerivedArrowOver.cart_isCartesianOfDegree x.x K)
      exact isLE_zero_of_isCartesianOfDegree (DerivedArrowOver.cart_isCartesianOfDegree x.x (LocalisedObject s K)) ((lc s K).hι.2 x h.2)
    · exact res_isLE_zero (vanOn_localisation s K x fun a => by_contra fun b => h ⟨a, b⟩) 0
theorem localisation_isGE_zero (s : ClosedPair X) (K : D Λ X) [K.IsGE 0] : (LocalisedObject s K).IsGE 0 :=
  have := (lc s K).hρ.isGE 0
  (lc s K).hι.isGE 0
theorem localisation_isLE_zero (s : ClosedPair X) (K : D Λ X) [K.IsLE 0] : (LocalisedObject s K).IsLE 0 :=
  have := (lc s K).hρ.isLE 0
  (lc s K).hι.isLE 0
theorem ofD₀_zero {K L : D Λ X} : DerivedArrowOver.ofD₀ (0 : L ⟶ K) = 0 :=
  DerivedArrowOver.derivedArrowOver_ext (by rw [DerivedArrowOver.ofD_degreeZero_hom, comp_zero, ShiftedHom.mk₀_zero]; rfl)
theorem ofD₀_inj {K L : D Λ X} {m m' : L ⟶ K} (h : DerivedArrowOver.ofD₀ m = DerivedArrowOver.ofD₀ m') : m = m' :=
  mk₀_inj ((DerivedArrowOver.ofD_bijective K L 0).1 h)
theorem ofD₀_comp {K L M : D Λ X} (m : L ⟶ K) (w : M ⟶ L) :
    (DerivedArrowOver.ofD₀ m).comp (DerivedArrowOver.ofD₀ w) (𝟙 X) 0 = DerivedArrowOver.ofD₀ (w ≫ m) := by
  rw [DerivedArrowOver.ofD₀, DerivedArrowOver.ofD₀, DerivedArrowOver.ofD_comp _ _ (add_zero 0), DerivedArrowOver.ofD₀, ShiftedHom.mk₀_comp_mk₀]
variable {κ : Type} [Field κ] [IsAlgClosed κ] {f : X ⟶ Sp κ}
theorem fib_pre (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] (hfin : {x' | c.Rel x' x}.Finite) :
    (c.c₂ ⁻¹' {x.pt}).Finite := by
  refine ((fib_cl c hI x hfin).2.image (correspondenceFibreIncl c x)).subset fun t ht => ?_
  have h1 : t ∈ Set.range (correspondenceFibreIncl c x) := by
    rw [Scheme.Pullback.range_fst]; exact ⟨closedPoint κ, Eq.symm ht⟩
  obtain ⟨q, rfl⟩ := h1
  exact ⟨q, trivial, rfl⟩
theorem rel_finite (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] (h : (c.c₂ ⁻¹' {x.pt}).Finite) :
    {x' | c.Rel x' x}.Finite := by
  refine Set.Finite.of_finite_image (f := RationalPointOver₂.pt) ((h.image c.c₁).subset ?_) fun a _ b _ e =>
    Subtype.ext (ext_of_apply_closedPoint_eq f a.2 b.2 e)
  rintro _ ⟨a, ⟨z, h1, h2⟩, rfl⟩
  exact ⟨z (closedPoint κ), congrArg (fun t : Sp κ ⟶ X => t (closedPoint κ)) h2,
    congrArg (fun t : Sp κ ⟶ X => t (closedPoint κ)) h1⟩
theorem exists_bad (c : CorrespondenceWithTrace Λ f) (hI : c.Img) [LocallyOfFiniteType f] (s : ClosedPair X)
    (hs : ∀ x : RationalPointOver₂ f, x.pt ∈ s.T → x.pt ∉ s.T' → {x' | c.Rel x' x}.Finite) :
    ∃ B : Set X, IsClosed B ∧ (∀ x : RationalPointOver₂ f, x.pt ∉ B → {x' | c.Rel x' x}.Finite) ∧ ∀ p, p ∈ s.T → p ∉ s.T' → p ∉ B := by
  let B : Set X := {p | ¬∃ V : X.Opens, p ∈ V ∧ IsFinite (c.c₂ ∣_ V)}
  have hB : IsClosed B := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
    obtain ⟨V, hV, hf⟩ := not_not.1 hp
    exact ⟨V, fun q hq => not_not.2 ⟨V, hq, hf⟩, V.isOpen, hV⟩
  refine ⟨B, hB, fun x hx => ?_, fun p h1 h2 h3 => ?_⟩
  · obtain ⟨V, hV, hf⟩ := not_not.1 hx
    refine rel_finite c x (((c.c₂ ∣_ V).finite_preimage_singleton ⟨x.pt, hV⟩).image (c.c₂ ⁻¹ᵁ V).ι |>.subset fun t ht => ?_)
    have ht' : t ∈ c.c₂ ⁻¹ᵁ V := by
      show c.c₂ t ∈ V
      rw [show c.c₂ t = x.pt from ht]; exact hV
    exact ⟨⟨t, ht'⟩, Subtype.ext ((morphismRestrict_base_coe c.c₂ V _).trans ht), by simp⟩
  · have := LocallyOfFiniteType.jacobsonSpace f
    obtain ⟨q, ⟨⟨q1, q2⟩, q3⟩, qc⟩ := nonempty_inter_closedPoints (X := X) (Z := B ∩ s.T ∩ s.T'ᶜ) ⟨p, ⟨h3, h1⟩, h2⟩
      ((hB.inter s.cT).isLocallyClosed.inter s.cT'.isOpen_compl.isLocallyClosed)
    let x₀ : RationalPointOver₂ f := ⟨pointOfClosedPoint f q qc, pointOfClosedPoint_comp f q qc⟩
    have e : x₀.pt = q := pointOfClosedPoint_apply f q qc _
    have hf := fib_pre c hI x₀ (hs x₀ (e ▸ q2) (e ▸ q3))
    rw [e] at hf
    obtain ⟨V, hV, hV2⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton c.c₂ q hf
    exact q1 ⟨V, hV, hV2⟩
theorem pt_zero (hA : LocalisedArrowFunctoriality Λ) (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (x : RationalPointOver₂ f) [LocallyOfFiniteType f] [IsSeparated f]
    (hfin : {x' | c.Rel x' x}.Finite) (hw : c.IsCorrespondenceWeight x 0) (hst : ∀ y : GPt X, y.pt = x.pt → ((derivedEtalePullback Λ y.x).obj c.P).IsLE 0) :
    (DerivedArrowOver.cartesianArrow x.1 (done Λ X)).comp c.τ x.1 0 = 0 := by
  have hx : IsClosed {x.pt} := (pointEquivClosedPoint f x).2
  have hpt : ∀ y : GPt (Sp κ), (y.map x.1).pt = x.pt := fun y => congrArg x.1 (Subsingleton.elim _ _)
  refine (lo_zero_iff (ClosedPair.pt x hx) c.τ x.1 fun y => ⟨hpt y, fun h => h⟩).1 ?_
  have : IsClosedImmersion (x.1 ≫ f) := by rw [x.2]; infer_instance
  have : IsClosedImmersion x.1 := .of_comp x.1 f
  have hv : VanOn (LocalisedObject (ClosedPair.pt x hx) c.P) (Set.range x.1)ᶜ := fun y hy => vanOn_localisation _ _ y fun a =>
    (hy ⟨closedPoint κ, Eq.symm a⟩).elim
  have hp : (DerivedArrowOver.cartesianArrow x.1 (LocalisedObject (ClosedPair.pt x hx) c.P)).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree _ _).isPush_closed hv
  have : c.P.IsGE 0 := push_isGE c.hφ 0
  have : (LocalisedObject (ClosedPair.pt x hx) c.P).IsLE 0 := localisation_isLE_of_stalks _ _ fun y a _ => hst y a
  have : (LocalisedObject (ClosedPair.pt x hx) c.P).IsGE 0 := localisation_isGE_zero _ _
  have : (LocalisedConstant Λ (ClosedPair.pt x hx)).IsLE 0 := localisation_isLE_zero _ _
  have : (LocalisedConstant Λ (ClosedPair.pt x hx)).IsGE 0 := localisation_isGE_zero _ _
  have : ((derivedEtalePullback Λ x.1).obj (LocalisedObject (ClosedPair.pt x hx) c.P)).IsLE 0 := EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x.1 _) 0 0 (add_zero 0)
  have : ((derivedEtalePullback Λ x.1).obj (LocalisedObject (ClosedPair.pt x hx) c.P)).IsGE 0 := EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree x.1 _) 0 0 (add_zero 0)
  have : ((derivedEtalePullback Λ x.1).obj (LocalisedConstant Λ (ClosedPair.pt x hx))).IsLE 0 := EtaleCohomologyTheory.IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x.1 _) 0 0 (add_zero 0)
  have : ((derivedEtalePullback Λ x.1).obj (LocalisedConstant Λ (ClosedPair.pt x hx))).IsGE 0 := EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree x.1 _) 0 0 (add_zero 0)
  obtain ⟨t', ht⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.1 (LocalisedObject (ClosedPair.pt x hx) c.P)).bij (𝟙 _) x.1 (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow x.1 (LocalisedConstant Λ (ClosedPair.pt x hx))).comp
      (lo (s' := ClosedPair.pt x hx) (s := ClosedPair.pt x hx) ⟨subset_rfl, subset_rfl⟩ c.τ) x.1 0)
  have ht' := ht
  simp only at ht'
  obtain ⟨m, rfl⟩ := ofD₀_surj t'
  rw [← ht']
  have hm : m = 0 := d_ext_pt m fun w => by
    obtain ⟨w₁, hw₁⟩ := (PushforwardActionBijective₂.act_bij hp 0).2 (DerivedArrowOver.ofD₀ w)
    have hz := main_pt hA c hI x hx hfin hw w₁
    simp only at hw₁
    have h1 : (DerivedArrowOver.ofD₀ m).act (DerivedArrowOver.ofD₀ w) 0 = 0 := by
      rw [← hw₁, DerivedArrowOver.act_act _ _ _ (Category.id_comp x.1) (add_zero 0) (add_zero 0) (add_zero 0), ht',
        ← DerivedArrowOver.act_act _ _ _ (Category.comp_id x.1) (add_zero 0) (add_zero 0) (add_zero 0), hz]
      exact map_zero (DerivedArrowOver.actLinearMap _ 0 0)
    rw [DerivedArrowOver.act_id_map _ _ (add_zero 0), ofD₀_comp] at h1
    exact ofD₀_inj (h1.trans ofD₀_zero.symm)
  rw [hm, ofD₀_zero, DerivedArrowOver.zero_comp]
end DerivedPatching.PointwiseVanishingCriterion₂
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing MiddleDegreeVanishing DerivedPatching.PointwiseVanishingCriterion₂
noncomputable section
namespace MiddleDegreeVanishing
def VanLoc1l (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] (c : CorrespondenceWithTrace Λ f), c.Img → ∀ s : ClosedPair X,
  (∀ x : RationalPointOver₂ f, x.pt ∈ s.T → x.pt ∉ s.T' → {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x 0) →
  lo (s' := s) (s := s) ⟨subset_rfl, subset_rfl⟩ c.τ = 0
def VanishingOffClosedInvertible (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] (c : CorrespondenceWithTrace Λ f) (Y : Set X), IsClosed Y → c.Img →
  (∀ x : RationalPointOver₂ f, x.pt ∉ Y → {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x 0) →
  ∀ ⦃V : SmallScheme₂⦄ (v : V ⟶ X) [IsOpenImmersion v], Set.range v ⊆ Yᶜ → (DerivedArrowOver.u v).comp c.τ v 0 = 0
theorem vanLoc1l_of_stalkVanishing {Λ : Type} [CommRing Λ] {l : ℕ} (hA : LocalisedArrowFunctoriality Λ) (hS : StalkVanishingAboveZeroImage Λ l) : VanLoc1l Λ l := by
  intro κ _ _ hl X f hG c hI s hw
  have := hG.lft
  have := hG.sep
  obtain ⟨B, hB, hoff, hon⟩ := exists_bad c hI s fun x a b => (hw x a b).1
  have hst : ∀ x : GPt X, x.pt ∈ s.T → x.pt ∉ s.T' → ((derivedEtalePullback Λ x.x).obj c.P).IsLE 0 := fun x a b =>
    hS hl f c B hI hB hoff x (hon _ a b)
  have : c.P.IsGE 0 := push_isGE c.hφ 0
  have : (LocalisedObject s c.P).IsLE 0 := localisation_isLE_of_stalks _ _ hst
  have : (LocalisedObject s c.P).IsGE 0 := localisation_isGE_zero _ _
  have : (LocalisedConstant Λ s).IsLE 0 := localisation_isLE_zero _ _
  have : (LocalisedConstant Λ s).IsGE 0 := localisation_isGE_zero _ _
  obtain ⟨m, hm⟩ := ofD₀_surj (lo (s' := s) (s := s) ⟨subset_rfl, subset_rfl⟩ c.τ)
  have h0 : m = 0 := d_ext_closed f m fun x hx => by
    let x' : RationalPointOver₂ f := ⟨x, hx⟩
    have hpt : ∀ y : GPt (Sp κ), (y.map x).pt = x'.pt := fun y => congrArg x (Subsingleton.elim _ _)
    by_cases h : x'.pt ∈ s.T ∧ x'.pt ∉ s.T'
    · have H := (lo_zero_iff s c.τ x fun y => by rw [hpt y]; exact h).2
        (pt_zero hA c hI x' (hw x' h.1 h.2).1 (hw x' h.1 h.2).2 fun y e => hst y (e ▸ h.1) (e ▸ h.2))
      rw [← hm] at H
      have H2 := congrArg DerivedArrowOver.hom H
      rw [cart_comp_ofD_hom_eq_mk_map] at H2
      exact mk₀_inj (H2.trans (ShiftedHom.mk₀_zero _ _ _ _).symm)
    · have hz : IsZero ((derivedEtalePullback Λ x).obj (LocalisedObject s c.P)) :=
        vanOn_localisation s c.P ⟨κ, x⟩ fun a => by_contra fun b => h ⟨a, b⟩
      exact hz.eq_of_src _ _
  rw [← hm, h0, ofD₀_zero]
theorem vanishingOffClosedInvertible_of_stalkVanishing {Λ : Type} [CommRing Λ] {l : ℕ} (hA : LocalisedArrowFunctoriality Λ) (hS : StalkVanishingAboveZeroImage Λ l) : VanishingOffClosedInvertible Λ l := by
  intro κ _ _ hl X f hG c Y hY hI hw V v _ hv
  have h0 := vanLoc1l_of_stalkVanishing hA hS hl f c hI (ClosedPair.co Y hY) fun x _ b => hw x b
  have H := (lo_zero_iff (ClosedPair.co Y hY) c.τ v fun y => ⟨trivial, fun h => hv ⟨_, rfl⟩ h⟩).1 (by rw [h0, DerivedArrowOver.comp_zero])
  exact zero_via (DerivedArrowOver.cart_isCartesianOfDegree v _) _ _ H
end MiddleDegreeVanishing
end
end
