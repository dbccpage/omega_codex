import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.DerivedCategory
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J] {X Y Z : Cx p I}

namespace SphericalLifts
section
variable {B : Type} {o : B → I} {x : ∀ b, X.M (o b)} (h : X.IsBasis o x)
include h

theorem exists_basis (i : I) : ∃ β : Module.Basis (Σ b, o b ⟶ i) (ZMod p) (X.M i), ∀ s, β s = X.map s.2 (x s.1) :=
  ⟨⟨(LinearEquiv.ofBijective _ (h.basis i)).symm⟩, fun s => by simp⟩

theorem basis_ext {i : I} {M : Type} [AddCommGroup M] [Module (ZMod p) M] (f g : X.M i →ₗ[ZMod p] M)
    (e : ∀ b (φ : o b ⟶ i), f (X.map φ (x b)) = g (X.map φ (x b))) (y) : f y = g y :=
  let ⟨β, k⟩ := exists_basis h i
  LinearMap.congr_fun (β.ext fun s => by rw [k, e]) y

theorem basis_extend (E : I ⥤ ModuleCat.{0} (ZMod p)) (y : ∀ b, E.obj (o b)) : ∃ L : ∀ i, X.M i →ₗ[ZMod p] E.obj i,
    (∀ b, L _ (x b) = y b) ∧ ∀ {i j} (φ : i ⟶ j) z, L j (X.map φ z) = E.map φ (L i z) := by
  have this (i) : ∃ L : X.M i →ₗ[ZMod p] E.obj i, ∀ b (φ : o b ⟶ i), L (X.map φ (x b)) = E.map φ (y b) :=
    let ⟨β, k⟩ := exists_basis h i
    ⟨β.constr ℕ fun s => E.map s.2 (y s.1), fun b φ => by rw [← k ⟨b, φ⟩, β.constr_basis]⟩
  choose L k using this
  refine ⟨L, fun b => by simpa [X.map_id] using k _ b (𝟙 _), fun {i j} φ =>
    basis_ext h (L j ∘ₗ (X.map φ).toZModLinearMap p) ((E.map φ).hom ∘ₗ L i) fun b ψ => ?_⟩
  simp [← X.map_comp, k]
end

abbrev total (X : Cx p I) : I ⥤ ModuleCat.{0} (ZMod p) where
  obj i := .of _ (X.M i)
  map φ := ModuleCat.ofHom ((X.map φ).toZModLinearMap p)
  map_id i := ConcreteCategory.hom_ext _ _ (X.map_id i)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ (X.map_comp φ ψ)

theorem map_part (X : Cx p I) {i j} (φ : i ⟶ j) (n x) : X.map φ ((X.isDG i).part n x) = (X.isDG j).part n (X.map φ x) := by
  rw [(X.isHom φ).deg.map_part (X.isDG i) (X.isDG j), add_zero]

def retr (X : Cx p I) (n : ℤ) : Retract (((cochain p I).obj X).X n) (total X) where
  i := { app i := ModuleCat.ofHom ((X.isDG i).piece (-n)).subtype, naturality _ _ _ := rfl }
  r := { app i := ModuleCat.ofHom (pr (X.isDG i) (-n))
         naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (map_part X φ _ x).symm }
  retract := nat_ext fun i x => Subtype.ext ((X.isDG i).part_self x.2)

theorem isKProjective (h : X.Free) : ((cochain p I).obj X).IsKProjective := by
  obtain ⟨B, o, x, h⟩ := h
  have : Projective (total X) := ⟨fun {E F} f e _ => by
    choose y hy using fun b => (ModuleCat.epi_iff_surjective (e.app (o b))).1 inferInstance (f.app _ (x b))
    obtain ⟨L, a, k⟩ := basis_extend h E y
    refine ⟨{ app i := ModuleCat.ofHom (L i), naturality _ _ φ := ConcreteCategory.hom_ext _ _ (k φ) },
      nat_ext fun i => basis_ext h ((e.app i).hom ∘ₗ L i) (f.app i).hom fun b φ => ?_⟩
    rw [LinearMap.comp_apply, k, a]
    exact (e.naturality_apply φ _).trans ((congrArg (F.map φ) (hy b)).trans (f.naturality_apply φ _).symm)⟩
  have pj (n : ℤ) := (retr X n).projective
  have : ((cochain p I).obj X).IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2 fun n l =>
    (isZero_cochain X n).resolve_left fun ⟨k, (e : -(k : ℤ) = n)⟩ => by omega
  exact CochainComplex.isKProjective_of_projective _ 0

abbrev vl {n : ℤ} {i} (x : (((cochain p I).obj X).X n).obj i) : X.M i := x.1

theorem value_cochain_d {a b : ℤ} (e : a + 1 = b) {i} (x) : vl ((((cochain p I).obj X).d a b).app i x) = d (vl x) := gradedDifferential_val (X.isDG i) e x

@[elab_as_elim] theorem vl_induction_on {i} {P : X.M i → Prop} (x) (of : ∀ n (x : (((cochain p I).obj X).X n).obj i), P (vl x))
    (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  (X.isDG i).induct (neg_surjective.forall.2 fun n x m => of n ⟨x, m⟩) add x

theorem htpy_iff (f g : X ⟶ Y) (H : ∀ a b, ((cochain p I).obj X).X a ⟶ ((cochain p I).obj Y).X b) (h : ∀ i, X.M i → Y.M i)
    (k : ∀ {a b}, b + 1 = a → ∀ i x, vl ((H a b).app i x) = h i (vl x)) (n i x) :
    (((cochain p I).map f).f n).app i x = (dNext n H + prevD n H + ((cochain p I).map g).f n).app i x ↔
      f.fn i (vl x) - g.fn i (vl x) = d (h i (vl x)) + h i (d (vl x)) := by
  rw [dNext_eq H (i' := n + 1) rfl, prevD_eq H (j' := n - 1) (sub_add_cancel n 1), sub_eq_iff_eq_add, add_comm (d _),
    ← value_cochain_d rfl, ← k (sub_add_cancel n 1), ← k rfl, ← value_cochain_d (sub_add_cancel n 1)]
  exact Subtype.ext_iff

theorem null_iff (f g : X ⟶ Y) : (Null (𝟭 I) X Y 0 fun i x => f.fn i x - g.fn i x) ↔
    Nonempty (Homotopy ((cochain p I).map f) ((cochain p I).map g)) := by
  constructor
  · rintro ⟨h : ∀ i, X.M i → Y.M i, k, e⟩
    let T : total X ⟶ total Y := { app i := ModuleCat.ofHom (lm k i), naturality _ _ φ := ConcreteCategory.hom_ext _ _ (k.nat φ) }
    have v (a b i x) : vl (((retr X a).i ≫ T ≫ (retr Y b).r).app i x) = if -a + (0 + 1) = -b then h i (vl x) else 0 :=
      (Y.isDG i).part_apply _ (k.deg i x.2)
    exact ⟨fun a b => (retr X a).i ≫ T ≫ (retr Y b).r,
      fun a b (n : ¬b + 1 = a) => nat_ext fun i x => Subtype.ext ((v a b i x).trans (if_neg (by omega))),
      fun n => nat_ext fun i x => (htpy_iff f g _ h (fun _ i x => (v _ _ i x).trans (if_pos (by omega))) n i x).2 (e i _)⟩
  · rintro ⟨H⟩
    choose h e using fun i => (X.isDG i).exists_glue (N := Y.M i) fun n => (((retr X (-n)).r ≫ H.hom (-n) (-n - 1) ≫ (retr Y _).i).app i).hom
    have k {a b} (r : b + 1 = a) (i x) : vl ((H.hom a b).app i x) = h i (vl x) := by
      obtain rfl : b = a - 1 := by omega
      rw [e i (-a) _ x.2, neg_neg]
      exact congrArg (fun y => vl ((H.hom a (a - 1)).app i y)) (Subtype.ext ((X.isDG i).part_self x.2).symm)
    have nat {i j} (φ : i ⟶ j) (x) : h j (X.map φ x) = Y.map φ (h i x) := by
      induction x using vl_induction_on with
      | of n x =>
        rw [← k (sub_add_cancel n 1)]
        exact (k (sub_add_cancel n 1) j ((((cochain p I).obj X).X n).map φ x)).symm.trans (congrArg vl ((H.hom n (n - 1)).naturality_apply φ x))
      | add x y a b => simp [a, b]
    have main (i x) : f.fn i x - g.fn i x = d (h i x) + h i (d x) := by
      induction x using vl_induction_on with
      | of n x => exact (htpy_iff f g H.hom (h ·) k n i x).1 (by rw [← H.comm])
      | add x y a b =>
        simp only [map_add]
        rw [add_add_add_comm, ← a, ← b]
        exact (lm f.2.1 i - lm g.2.1 i).map_add x y
    refine ⟨fun i => h i, ⟨fun i => (h i).map_add, fun i n x m => ?_, nat⟩, main⟩
    have : h i x ∈ DifferentialGrading.X (-(-n - 1)) := by rw [e i n x m]; exact Subtype.property _
    rwa [show -(-n - 1) = n + (0 + 1) by ring] at this

end SphericalLifts
open DerivedCategory

theorem complexToDerived_map_eq_of_null {f g : X ⟶ Y} (h : Null (𝟭 I) X Y 0 fun i x => f.fn i x - g.fn i x) : (cxD p I).map f = (cxD p I).map g :=
  Q_map_eq_of_homotopy _ ((SphericalLifts.null_iff f g).1 h).some

theorem complexToDerived_map_add {f g k : X ⟶ Y} (h : ∀ i x, k.fn i x = f.fn i x + g.fn i x) : (cxD p I).map k = (cxD p I).map f + (cxD p I).map g := by
  have : (cochain p I).map k = (cochain p I).map f + (cochain p I).map g :=
    HomologicalComplex.hom_ext _ _ fun _ => SphericalLifts.nat_ext fun i x => Subtype.ext (h i x.1)
  exact (congrArg Q.map this).trans Q.map_add

theorem SphericalLifts.Q_facts {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (K L : CochainComplex C ℤ) (_ : K.IsKProjective) :
    (∀ φ : Q.obj K ⟶ Q.obj L, ∃ f, Q.map f = φ) ∧ ∀ f g : K ⟶ L, Q.map f = Q.map g → Nonempty (Homotopy f g) := by
  have b := CochainComplex.IsKProjective.Qh_map_bijective K ((HomotopyCategory.quotient _ _).obj L)
  refine ⟨fun φ => ?_, fun f g e => ⟨HomotopyCategory.homotopyOfEq _ _ (b.1 ?_)⟩⟩
  · obtain ⟨f, e⟩ := b.2 ((quotientCompQhIso C).hom.app K ≫ φ ≫ (quotientCompQhIso C).inv.app L)
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
    exact ⟨f, (cancel_mono _).1 ((cancel_epi _).1 ((NatIso.naturality_2 (quotientCompQhIso C) f).trans e))⟩
  · exact (NatIso.naturality_2 (quotientCompQhIso C) f).symm.trans (e ▸ NatIso.naturality_2 (quotientCompQhIso C) g)

theorem complexToDerived_map_surjective (h : X.Free) (φ : (cxD p I).obj X ⟶ (cxD p I).obj Y) : ∃ f, (cxD p I).map f = φ := by
  obtain ⟨F, rfl⟩ := (SphericalLifts.Q_facts _ ((cochain p I).obj Y) (SphericalLifts.isKProjective h)).1 φ
  choose f e using fun i => (X.isDG i).exists_glue (N := Y.M i) fun n => (((SphericalLifts.retr X (-n)).r ≫ F.f (-n) ≫ (SphericalLifts.retr Y _).i).app i).hom
  have k (a i x) : f i (SphericalLifts.vl x) = SphericalLifts.vl ((F.f a).app i x) := by
    rw [e i (-a) _ x.2, neg_neg]
    exact congrArg (fun y => SphericalLifts.vl ((F.f a).app i y)) (Subtype.ext ((X.isDG i).part_self x.2))
  have nat {i j} (φ : i ⟶ j) (x) : f j (X.map φ x) = Y.map φ (f i x) := by
    induction x using SphericalLifts.vl_induction_on with
    | of n x => rw [k]; exact (k n j ((((cochain p I).obj X).X n).map φ x)).trans (congrArg SphericalLifts.vl ((F.f n).naturality_apply φ x))
    | add x y a b => simp [a, b]
  have comm (i x) : d (f i x) = f i (d x) := by
    induction x using SphericalLifts.vl_induction_on with
    | of n x => rw [k, ← SphericalLifts.value_cochain_d rfl, ← SphericalLifts.value_cochain_d rfl, k]; exact congrArg (fun t => SphericalLifts.vl (t.app i x)) (F.comm n (n + 1))
    | add x y a b => simp [a, b]
  have deg (i) : Deg 0 (f i) := fun n x m => by
    have : f i x ∈ DifferentialGrading.X (- -n) := by rw [e i n x m]; exact Subtype.property _
    simpa using this
  exact ⟨⟨fun i => f i, ⟨fun i => (f i).map_add, deg, nat⟩, comm⟩,
    congrArg Q.map (HomologicalComplex.hom_ext _ F fun n => SphericalLifts.nat_ext fun i x => Subtype.ext (k n i x))⟩

theorem null_of_complexToDerived_map_eq (h : X.Free) {f g : X ⟶ Y} (e : (cxD p I).map f = (cxD p I).map g) :
    Null (𝟭 I) X Y 0 fun i x => f.fn i x - g.fn i x :=
  (SphericalLifts.null_iff f g).2 ((SphericalLifts.Q_facts _ ((cochain p I).obj Y) (SphericalLifts.isKProjective h)).2 _ _ e)

theorem Tot.exactAt_iff {R : Type} [CommRing R] (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    IsZero (C.homology n) ↔ ExactAt (Tot C) n := by
  have inj (n) : Function.Injective (of C n) := Function.LeftInverse.injective (get_of n)
  rw [← C.exactAt_iff_isZero_homology, C.exactAt_iff' (n + 1) n (n - 1) (by simp) (by cases n <;> simp), ShortComplex.moduleCat_exact_iff]
  change (∀ x : C.X n, C.d n (n - 1) x = 0 → ∃ y : C.X (n + 1), C.d (n + 1) n y = x) ↔ _
  refine ⟨fun h x m c => ?_, fun h x c => ?_⟩
  · obtain ⟨x, rfl⟩ := mem_nat.1 m
    obtain ⟨y, rfl⟩ := h x (inj _ (by rw [← d_of, c, map_zero]))
    exact ⟨_, d_of_succ _ _⟩
  · obtain ⟨y, m, e⟩ := (isDifferentialGraded_tot C).exists_homog (of_mem n x) (h _ (of_mem n x) (by rw [d_of, c, map_zero]))
    obtain ⟨y, rfl⟩ := (mem_nat (n := n + 1)).1 m
    exact ⟨y, inj _ (by rw [← e, d_of_succ])⟩

theorem acyclic_iff_tot (A : GSp) : Acyclic (ZMod p) A ↔ ∀ y : Tot ((ch (ZMod p)).obj A), d y = 0 → ∃ z, d z = y := by
  refine (forall_congr' (Tot.exactAt_iff ((ch (ZMod p)).obj A))).trans ⟨fun h y c => ?_, fun h _ x _ => h x⟩
  have k := Tot.isDifferentialGraded_tot ((ch (ZMod p)).obj A)
  refine SphericalLifts.of_parts k (P := fun y => ∃ z, d z = y) y ⟨0, map_zero _⟩ ?_ ?_
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, map_add _ _ _⟩
  · rintro (n | n)
    · exact h n _ (k.part_mem _ _) (by rw [k.d_part, c, map_zero])
    · exact ⟨0, (map_zero _).trans (Eq.symm (k.part_mem (.negSucc n) y))⟩

@[reassoc] theorem GammaLift.iso_spec (a : GammaLift X) :
    (cxD p I).map (complexHomMk a.quasiIso_toComplex.1) ≫ a.iso.hom = (cxD p I).map (complexHomMk a.quasiIso_toSpace.1) ≫ (chainComplexDerivedIso p a.sp).hom :=
  a.quasiIso_toComplex.iso.hom_inv_id_assoc _

theorem GammaLift.iso_eq (a : GammaLift X) {φ} (h : (cxD p I).map (complexHomMk a.quasiIso_toComplex.1) ≫ φ = (cxD p I).map (complexHomMk a.quasiIso_toSpace.1) ≫ (chainComplexDerivedIso p a.sp).hom) :
    a.iso.hom = φ := (cancel_epi a.quasiIso_toComplex.iso.hom).1 (a.iso_spec.trans h.symm)

theorem GammaLift.self_iso (A : I ⥤ GSp) : (self p A).iso = chainComplexDerivedIso p A := Iso.ext (iso_eq _ rfl)

theorem GammaLift.push_iso (a : GammaLift X) {f} (h : IsDiagramQuasiIso X Y f) : (a.push h).iso = h.iso.symm ≪≫ a.iso := by
  refine Iso.ext (iso_eq _ (Eq.trans ?_ a.iso_spec))
  change (cxD p I).map (complexHomMk a.quasiIso_toComplex.1 ≫ complexHomMk h.1) ≫ h.iso.inv ≫ a.iso.hom = (cxD p I).map (complexHomMk a.quasiIso_toComplex.1) ≫ a.iso.hom
  rw [Functor.map_comp, ← h.iso_hom, Category.assoc, Iso.hom_inv_id_assoc]

theorem SphericalLifts.res_aux {A A' B B' C C' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B'] [Category* C] [Category* C']
    (c : A ⥤ B) (q : B ⥤ C) (q' : B' ⥤ C') (h : A ⥤ C) (h' : A' ⥤ C') (u : A ⥤ A') (v : B ⥤ B') (F : C ⥤ C') (α : q ⋙ F ≅ v ⋙ q')
    (e : c ⋙ q ≅ h) (e' : c ⋙ v ⋙ q' ≅ u ⋙ h') : ∃ β : h ⋙ F ≅ u ⋙ h', ∀ (a : A) (m x : B) (f : m ⟶ x) (g : m ⟶ c.obj a)
      (i : q.obj x ⟶ h.obj a) (i' : q'.obj (v.obj x) ⟶ h'.obj (u.obj a)), IsIso (q.map f) → q.map f ≫ i = q.map g ≫ e.hom.app a →
      q'.map (v.map f) ≫ i' = q'.map (v.map g) ≫ e'.hom.app a → F.map i ≫ β.hom.app a = α.hom.app x ≫ i' := by
  refine ⟨Functor.isoWhiskerRight e.symm F ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft c α ≪≫ e', fun a m x f g i i' _ k k' => ?_⟩
  have n {x} (f : m ⟶ x) : F.map (q.map f) ≫ α.hom.app x = α.hom.app m ≫ q'.map (v.map f) := α.hom.naturality f
  rw [← cancel_epi (F.map (q.map f)), reassoc_of% n, k', ← reassoc_of% n, ← F.map_comp_assoc, k]
  simp [-Functor.map_comp, ← F.map_comp_assoc]

variable (p) in
theorem exists_derivedRestriction (u : I ⥤ J) : ∃ (F : D (ZMod p) J ⥤ D (ZMod p) I) (α : cxD p J ⋙ F ≅ comapF p u ⋙ cxD p I)
    (β : chD (ZMod p) J ⋙ F ≅ (Functor.whiskeringLeft _ _ _).obj u ⋙ chD (ZMod p) I), F.Additive ∧
    ∀ (X : Cx p J) (a : GammaLift X), F.map a.iso.hom ≫ β.hom.app a.sp = α.hom.app X ≫ (a.comap u).iso.hom := by
  let R := (Functor.whiskeringLeft I J (ModuleCat.{0} (ZMod p))).obj u
  have : R.Additive := ⟨rfl⟩
  have α : cxD p J ⋙ R.mapDerivedCategory ≅ comapF p u ⋙ cxD p I := Functor.isoWhiskerLeft (cochain p J) R.mapDerivedCategoryFactors
  obtain ⟨β, h⟩ := SphericalLifts.res_aux (each J (ch (ZMod p)) ⋙ complexOfFunctor p J) (cxD p J) (cxD p I) (chD _ J) (chD _ I) ((Functor.whiskeringLeft _ _ _).obj u) _ _ α
    (NatIso.ofComponents (chainComplexDerivedIso p) chainComplexDerivedIso_nat) (NatIso.ofComponents (fun A => chainComplexDerivedIso p (u ⋙ A)) fun φ => chainComplexDerivedIso_nat (Functor.whiskerLeft u φ))
  exact ⟨_, α, β, inferInstance, fun X a =>
    h a.sp a.mid X (complexHomMk a.quasiIso_toComplex.1) (complexHomMk a.quasiIso_toSpace.1) _ _ a.quasiIso_toComplex.iso.isIso_hom a.iso_spec (a.comap u).iso_spec⟩

end ArtinAllFields.GammaSpaceModel
