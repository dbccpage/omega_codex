import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FreeComplexes
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwistedChainsLefschetz
open CategoryTheory Opposite ArtinAllFields.Tr

variable {A R R' : Type} [CommGroup A] [CommRing R] [CommRing R']

section Red
variable (χ : A →* R) (r : R →+* R')

open ChangeOfRings

def redFwd (S : Type) [MulAction A S] : TwistedCoefficientModule χ S →ₛₗ[r] TwistedCoefficientModule ((r : R →* R').comp χ) S :=
  letI : Module R (TwistedCoefficientModule ((r : R →* R').comp χ) S) := Module.compHom _ r
  { toFun := TwistedCoefficientModule.lift χ (M := TwistedCoefficientModule ((r : R →* R').comp χ) S)
      (fun s => TwistedCoefficientModule.of ((r : R →* R').comp χ) s) fun a s => TwistedCoefficientModule.of_smul ((r : R →* R').comp χ) a s
    map_add' := map_add _
    map_smul' := fun c x => map_smul (TwistedCoefficientModule.lift χ (M := TwistedCoefficientModule ((r : R →* R').comp χ) S) _ _) c x }

theorem redFwd_of (S : Type) [MulAction A S] (s : S) :
    redFwd χ r S (TwistedCoefficientModule.of χ s) = TwistedCoefficientModule.of ((r : R →* R').comp χ) s :=
  letI : Module R (TwistedCoefficientModule ((r : R →* R').comp χ) S) := Module.compHom _ r
  TwistedCoefficientModule.lift_of χ (M := TwistedCoefficientModule ((r : R →* R').comp χ) S) _ (fun a s => TwistedCoefficientModule.of_smul ((r : R →* R').comp χ) a s) s

def redObj (S : Type) [MulAction A S] : ModuleCat R' := (ModuleCat.extendScalars r).obj (ModuleCat.of R (TwistedCoefficientModule χ S))

set_option backward.isDefEq.respectTransparency false in
theorem one_tmul_smul {M : ModuleCat.{0} R} (c : R) (m : M) :
    ((1 : R') ⊗ₜ[R,r] (c • m) : (ModuleCat.extendScalars r).obj M) = r c • ((1 : R') ⊗ₜ[R,r] m : (ModuleCat.extendScalars r).obj M) := by
  rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  let _ : Algebra R R' := r.toAlgebra
  show (1 : R') ⊗ₜ[R] (c • m) = (r c) ⊗ₜ[R] m
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rfl

def redGen (S : Type) [MulAction A S] (s : S) : redObj χ r S := (1 : R') ⊗ₜ[R,r] TwistedCoefficientModule.of χ s

theorem redGen_smul (S : Type) [MulAction A S] (a : A) (s : S) :
    redGen χ r S (a • s) = ((r : R →* R').comp χ) a • redGen χ r S s := by
  unfold redGen
  rw [TwistedCoefficientModule.of_smul]
  exact one_tmul_smul r (M := ModuleCat.of R (TwistedCoefficientModule χ S)) (χ a) (TwistedCoefficientModule.of χ s)

theorem tw_induction {S : Type} [MulAction A S] {P : TwistedCoefficientModule χ S → Prop} (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (c : R) s, P (c • TwistedCoefficientModule.of χ s)) (m : TwistedCoefficientModule χ S) : P m := by
  obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective (twRel χ S) m
  induction l using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact ha _ _ hx hy
  | single s c =>
    have := hs c s
    rwa [TwistedCoefficientModule.of, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one] at this

def redIsoApp (S : Type) [MulAction A S] :
    (ModuleCat.extendScalars r).obj (ModuleCat.of R (TwistedCoefficientModule χ S)) ≅ ModuleCat.of R' (TwistedCoefficientModule ((r : R →* R').comp χ) S) where
  hom := ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars r
    (ModuleCat.semilinearMapAddEquiv r (ModuleCat.of R (TwistedCoefficientModule χ S)) (ModuleCat.of R' (TwistedCoefficientModule ((r : R →* R').comp χ) S))
      (redFwd χ r S))
  inv := ModuleCat.ofHom (Y := redObj χ r S) (TwistedCoefficientModule.lift _ (redGen χ r S) (redGen_smul χ r S))
  hom_inv_id := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change (TwistedCoefficientModule.lift ((r : R →* R').comp χ) (redGen χ r S) (redGen_smul χ r S)) ((1 : R') • redFwd χ r S m) =
      ((1 : R') ⊗ₜ[R,r] m : redObj χ r S)
    rw [one_smul]
    induction m using tw_induction χ with
    | h0 => rw [map_zero, map_zero]; exact (TensorProduct.tmul_zero _ _).symm
    | ha x y hx hy => rw [map_add, map_add, hx, hy]; exact (TensorProduct.tmul_add _ _ _).symm
    | hs c s =>
      rw [map_smulₛₗ, map_smul, redFwd_of, TwistedCoefficientModule.lift_of]
      exact (one_tmul_smul r (M := ModuleCat.of R (TwistedCoefficientModule χ S)) c (TwistedCoefficientModule.of χ s)).symm
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply TwistedCoefficientModule.hom_ext _
    intro s
    refine (congrArg (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars r
      (ModuleCat.semilinearMapAddEquiv r (ModuleCat.of R (TwistedCoefficientModule χ S)) (ModuleCat.of R' (TwistedCoefficientModule ((r : R →* R').comp χ) S))
        (redFwd χ r S))) (TwistedCoefficientModule.lift_of _ (redGen χ r S) (redGen_smul χ r S) s)).trans ?_
    change (1 : R') • redFwd χ r S (TwistedCoefficientModule.of χ s) = TwistedCoefficientModule.of ((r : R →* R').comp χ) s
    rw [one_smul, redFwd_of]

theorem redIsoApp_naturality {S T : Type} [MulAction A S] [MulAction A T] (f : S → T)
    (hf : ∀ (a : A) s, f (a • s) = a • f s) :
    (ModuleCat.extendScalars r).map (ModuleCat.ofHom (TwistedCoefficientModule.map χ f hf)) ≫ (redIsoApp χ r T).hom =
      (redIsoApp χ r S).hom ≫ ModuleCat.ofHom (TwistedCoefficientModule.map ((r : R →* R').comp χ) f hf) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change (1 : R') • redFwd χ r T (TwistedCoefficientModule.map χ f hf m) =
    TwistedCoefficientModule.map ((r : R →* R').comp χ) f hf ((1 : R') • redFwd χ r S m)
  rw [one_smul, one_smul]
  induction m using tw_induction χ with
  | h0 => simp
  | ha x y hx hy => simp [hx, hy]
  | hs c s => simp [map_smulₛₗ, redFwd_of]

instance instAdditiveModuleCatExtendScalars : (ModuleCat.extendScalars r).Additive := (ModuleCat.extendRestrictScalarsAdj r).left_adjoint_additive

theorem chains_red : Nonempty (chains χ ⋙ red r ≅ chains ((r : R →* R').comp χ)) :=
  ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (linearize χ) (eqToIso (AlgebraicTopology.map_alternatingFaceMapComplex (ModuleCat.extendScalars r))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents (fun X => NatIso.ofComponents (fun n => redIsoApp χ r (X.V.obj n))
      (fun φ => redIsoApp_naturality χ r _ (face_smul φ))) (fun f => NatTrans.ext (funext fun _ => redIsoApp_naturality χ r _ (hom_smul f)))) _⟩

end Red

theorem sum_hom_apply {M N : ModuleCat.{0} R} {ι : Type} (t : Finset ι) (c : ι → ℤ) (f : ι → (M ⟶ N)) (x : M) :
    (∑ i ∈ t, c i • f i : M ⟶ N).hom x = ∑ i ∈ t, c i • (f i).hom x := by
  simp

theorem chains_d_of (χ : A →* R) (X : Space A) (n : ℕ) (s : X.V.obj (op (SimplexCategory.mk (n + 1)))) :
    ((chains χ).obj X).d (n + 1) n (TwistedCoefficientModule.of χ s) = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • TwistedCoefficientModule.of χ (X.V.δ i s) := by
  change (AlgebraicTopology.AlternatingFaceMapComplex.obj ((linearize χ).obj X)).d (n + 1) n (TwistedCoefficientModule.of χ s) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  refine (sum_hom_apply (M := ((linearize χ).obj X).obj (op (SimplexCategory.mk (n + 1))))
    (N := ((linearize χ).obj X).obj (op (SimplexCategory.mk n))) Finset.univ
    (fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ)) (fun i => ((linearize χ).obj X).δ i) (TwistedCoefficientModule.of χ s)).trans ?_
  exact Finset.sum_congr rfl fun i _ => congrArg _ (TwistedCoefficientModule.map_of χ _ (face_smul _) s)

theorem pInfty_eq_zero (χ : A →* R) {X : Space A} (d : ℕ) [X.V.HasDimensionLT d] (n : ℕ) (h : d ≤ n + 1) :
    (AlgebraicTopology.DoldKan.PInfty (X := (linearize χ).obj X)).f (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply TwistedCoefficientModule.hom_ext χ
  intro s
  have hs : s ∈ X.V.degenerate (n + 1) := by rw [SSet.degenerate_eq_univ_of_hasDimensionLT X.V d (n + 1) h]; trivial
  rw [SSet.degenerate_eq_iUnion_range_σ] at hs
  obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 hs
  have := ConcreteCategory.congr_hom (AlgebraicTopology.DoldKan.σ_comp_PInfty ((linearize χ).obj X) i) (TwistedCoefficientModule.of χ y)
  refine Eq.trans ?_ this
  exact congrArg (fun z => (AlgebraicTopology.DoldKan.PInfty (X := (linearize χ).obj X)).f (n + 1) z) (TwistedCoefficientModule.map_of χ _ (face_smul _) y).symm

theorem eq_d_comp {C : Type*} [Category C] [Preadditive C] {P Q S T : C} {d : P ⟶ Q} {h : Q ⟶ P} {h' : P ⟶ S}
    {d' : S ⟶ P} {φ : P ⟶ T} (hc : 0 = d ≫ h + h' ≫ d' + 𝟙 P) (hφ : d' ≫ φ = 0) : d ≫ (-(h ≫ φ)) = φ := by
  have := congrArg (fun u => u ≫ φ) hc
  simp only [Limits.zero_comp, Preadditive.add_comp, Category.assoc, hφ, Limits.comp_zero, add_zero, Category.id_comp] at this
  rw [Preadditive.comp_neg, neg_eq_iff_add_eq_zero, ← this]

theorem coh_bounded (χ : A →* R) {X : Space A} (h : FinDim X) :
    ∃ d, ∀ i, d ≤ i → Subsingleton ((coh R i).obj (op ((chains χ).obj X))) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d + 1, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  suffices hex : ((cochains R).obj (op ((chains χ).obj X))).ExactAt (j + 1) from
    ModuleCat.subsingleton_of_isZero hex.isZero_homology
  rw [HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 2) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro φ hφ
  let H := AlgebraicTopology.DoldKan.homotopyPInftyToId ((linearize χ).obj X)
  have hc := H.comm (j + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, pInfty_eq_zero χ d j (by omega)] at hc
  let φ' : ((chains χ).obj X).X (j + 1) ⟶ ModuleCat.of R R := φ
  refine ⟨(-(H.hom j (j + 1) ≫ φ') : ((chains χ).obj X).X j ⟶ ModuleCat.of R R), ?_⟩
  exact eq_d_comp (φ := φ') hc hφ

section Semilinear
variable (e : R ≃+* R') {N : Type} [AddCommGroup N] [Module R N] {N' : Type} [AddCommGroup N'] [Module R' N']

def basisTransfer (L : N ≃+ N') (hL : ∀ (r : R) x, L (r • x) = e r • L x) {ι : Type} [Fintype ι] (b : Module.Basis ι R N) :
    Module.Basis ι R' N' :=
  Module.Basis.ofEquivFun
    { toFun := fun y i => e (b.equivFun (L.symm y) i)
      invFun := fun c => L (b.equivFun.symm fun i => e.symm (c i))
      map_add' := fun x y => by funext i; simp
      map_smul' := fun r y => by
        have : L.symm (r • y) = e.symm r • L.symm y := L.injective (by simp [hL])
        funext i; simp [this]
      left_inv := fun y => by simp
      right_inv := fun c => by funext i; simp only [AddEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] }

theorem trace_transfer (L : N ≃+ N') (hL : ∀ (r : R) x, L (r • x) = e r • L x) (g : N →ₗ[R] N) (g' : N' →ₗ[R'] N')
    (hg : ∀ x, g' (L x) = L (g x)) : LinearMap.trace R' N' g' = e (LinearMap.trace R N g) := by
  classical
  by_cases H : ∃ s : Finset N, Nonempty (Module.Basis s R N)
  · obtain ⟨s, ⟨b⟩⟩ := H
    have hb : ∀ j, basisTransfer e L hL b j = L (b j) := fun j => by
      rw [basisTransfer, Module.Basis.coe_ofEquivFun]
      refine congrArg L ?_
      rw [LinearEquiv.symm_apply_eq]
      funext i
      rw [Module.Basis.equivFun_self]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    rw [LinearMap.trace_eq_matrix_trace R' (basisTransfer e L hL b), LinearMap.trace_eq_matrix_trace R b]
    simp only [Matrix.trace, map_sum, Matrix.diag_apply, LinearMap.toMatrix_apply, hb, hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [basisTransfer, Module.Basis.equivFun_apply]
  · have H' : ¬ ∃ s : Finset N', Nonempty (Module.Basis s R' N') := by
      rintro ⟨s, ⟨b⟩⟩
      have hL' : ∀ (r : R') x, L.symm (r • x) = e.symm r • L.symm x := fun r x => L.injective (by simp [hL])
      exact H ⟨_, ⟨(basisTransfer e.symm L.symm hL' b).reindexFinsetRange⟩⟩
    rw [LinearMap.trace, dif_neg H', LinearMap.trace, dif_neg H]; simp

theorem finite_transfer (L : N ≃+ N') (hL : ∀ (r : R) x, L (r • x) = e r • L x) :
    Module.Finite R N ↔ Module.Finite R' N' := by
  constructor <;> intro h
  · have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
    exact Module.Finite.of_surjective
      ({ toFun := L, map_add' := map_add L, map_smul' := hL } : N →ₛₗ[e.toRingHom] N') L.surjective
  · have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
    exact Module.Finite.of_surjective
      ({ toFun := L.symm, map_add' := map_add L.symm
         map_smul' := fun r x => L.injective (by simp [hL]) } : N' →ₛₗ[e.symm.toRingHom] N) L.symm.surjective

theorem tr_transfer (L : N ≃+ N') (hL : ∀ (r : R) x, L (r • x) = e r • L x) (g : N →ₗ[R] N) (g' : N' →ₗ[R'] N')
    (hg : ∀ x, g' (L x) = L (g x)) : ArtinAllFields.Tr.tr g' = e (ArtinAllFields.Tr.tr g) := by
  have hL' : ∀ (r : R') x, L.symm (r • x) = e.symm r • L.symm x := fun r x => L.injective (by simp [hL])
  let D : Module.Dual R N ≃+ Module.Dual R' N' :=
    { toFun := fun φ =>
        { toFun := fun y => e (φ (L.symm y))
          map_add' := fun x y => by simp
          map_smul' := fun r y => by simp [hL'] }
      invFun := fun ψ =>
        { toFun := fun x => e.symm (ψ (L x))
          map_add' := fun x y => by simp
          map_smul' := fun r x => by simp [hL] }
      left_inv := fun φ => by ext x; simp
      right_inv := fun ψ => by ext x; simp
      map_add' := fun φ ψ => by ext x; simp }
  refine trace_transfer e D (fun r φ => by ext y; simp [D]) g.dualMap g'.dualMap fun φ => ?_
  ext y
  have : L.symm (g' y) = g (L.symm y) := L.injective (by simp [← hg])
  simp [D, this]

end Semilinear

section Twist
variable (e : R ≃+* R') (χ : A →* R)

def twEquiv (S : Type) [MulAction A S] : (TwistedCoefficientModule χ S →ₗ[R] R) ≃+ (TwistedCoefficientModule ((e : R →* R').comp χ) S →ₗ[R'] R') where
  toFun φ := TwistedCoefficientModule.lift _ (fun s => e (φ (TwistedCoefficientModule.of χ s))) fun a s => by simp [TwistedCoefficientModule.of_smul]
  invFun ψ := TwistedCoefficientModule.lift _ (fun s => e.symm (ψ (TwistedCoefficientModule.of _ s))) fun a s => by simp [TwistedCoefficientModule.of_smul]
  left_inv φ := TwistedCoefficientModule.hom_ext _ fun s => by simp [-MonoidHom.coe_comp]; erw [TwistedCoefficientModule.lift_of]; simp
  right_inv ψ := TwistedCoefficientModule.hom_ext _ fun s => by simp
  map_add' φ ψ := TwistedCoefficientModule.hom_ext _ fun s => by rw [LinearMap.add_apply]; erw [TwistedCoefficientModule.lift_of, TwistedCoefficientModule.lift_of, TwistedCoefficientModule.lift_of]; simp

theorem twEquiv_of (S : Type) [MulAction A S] (φ : TwistedCoefficientModule χ S →ₗ[R] R) (s : S) :
    twEquiv e χ S φ (TwistedCoefficientModule.of ((e : R →* R').comp χ) s) = e (φ (TwistedCoefficientModule.of χ s)) :=
  TwistedCoefficientModule.lift_of _ _ (fun a s => by simp [TwistedCoefficientModule.of_smul]) s

theorem twEquiv_smul (S : Type) [MulAction A S] (c : R) (φ : TwistedCoefficientModule χ S →ₗ[R] R) :
    twEquiv e χ S (c • φ) = e c • twEquiv e χ S φ :=
  TwistedCoefficientModule.hom_ext _ fun s => by simp [twEquiv_of]

def cochainMap (X : Space A) (n : ℕ) :
    ((cochains R).obj (op ((chains χ).obj X))).X n →ₛₗ[e.toRingHom]
      ((cochains R').obj (op ((chains ((e : R →* R').comp χ)).obj X))).X n where
  toFun φ := ModuleCat.ofHom (twEquiv e χ (X.V.obj (op (SimplexCategory.mk n))) φ.hom)
  map_add' φ ψ := ModuleCat.hom_ext (map_add (twEquiv e χ _) φ.hom ψ.hom)
  map_smul' c φ := ModuleCat.hom_ext (twEquiv_smul e χ _ c φ.hom)

theorem cochainMap_bijective (X : Space A) (n : ℕ) : Function.Bijective (cochainMap e χ X n) := by
  constructor
  · intro φ ψ h
    exact ModuleCat.hom_ext ((twEquiv e χ _).injective (congrArg ModuleCat.Hom.hom h))
  · intro ψ
    refine ⟨ModuleCat.ofHom ((twEquiv e χ _).symm ψ.hom), ?_⟩
    exact ModuleCat.hom_ext ((twEquiv e χ _).apply_symm_apply ψ.hom)

def cochainIsoApp (X : Space A) (n : ℕ) :
    ((cochains R).obj (op ((chains χ).obj X))).X n ≅
      (ModuleCat.restrictScalars e.toRingHom).obj (((cochains R').obj (op ((chains ((e : R →* R').comp χ)).obj X))).X n) :=
  (LinearEquiv.ofBijective (ModuleCat.semilinearMapAddEquiv e.toRingHom _ _ (cochainMap e χ X n)).hom
    (cochainMap_bijective e χ X n)).toModuleIso

def cochainIso (X : Space A) :
    (cochains R).obj (op ((chains χ).obj X)) ≅
      ((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex _).obj
        ((cochains R').obj (op ((chains ((e : R →* R').comp χ)).obj X))) :=
  HomologicalComplex.Hom.isoOfComponents (cochainIsoApp e χ X) (by
    rintro i j (rfl : i + 1 = j)
    apply ModuleCat.hom_ext; refine LinearMap.ext fun φ => ?_
    apply ModuleCat.hom_ext; refine TwistedCoefficientModule.hom_ext _ fun s => ?_
    change twEquiv e χ _ φ.hom ((((chains ((e : R →* R').comp χ)).obj X).d (i + 1) i) (TwistedCoefficientModule.of _ s)) =
      twEquiv e χ _ ((((chains χ).obj X).d (i + 1) i) ≫ φ).hom (TwistedCoefficientModule.of _ s)
    refine (congrArg (twEquiv e χ _ φ.hom) (chains_d_of ((e : R →* R').comp χ) X i s)).trans
      (Eq.trans ?_ (twEquiv_of e χ _ _ s).symm)
    rw [map_sum]
    refine Eq.trans ?_ (congrArg (fun z => e (φ.hom z)) (chains_d_of χ X i s)).symm
    erw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [map_zsmul, map_zsmul, map_zsmul, twEquiv_of]
    rfl)

theorem cochainIso_naturality {X Y : Space A} (f : X ⟶ Y) :
    (cochains R).map ((chains χ).map f).op ≫ (cochainIso e χ X).hom =
      (cochainIso e χ Y).hom ≫ ((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex _).map
        ((cochains R').map ((chains ((e : R →* R').comp χ)).map f).op) := by
  ext i : 1
  apply ModuleCat.hom_ext; refine LinearMap.ext fun φ => ?_
  apply ModuleCat.hom_ext; refine TwistedCoefficientModule.hom_ext _ fun s => ?_
  change twEquiv e χ _ ((((chains χ).map f).f i) ≫ φ).hom (TwistedCoefficientModule.of _ s) =
    twEquiv e χ _ φ.hom (((chains ((e : R →* R').comp χ)).map f).f i (TwistedCoefficientModule.of _ s))
  have h1 : ((chains ((e : R →* R').comp χ)).map f).f i (TwistedCoefficientModule.of ((e : R →* R').comp χ) s) =
      TwistedCoefficientModule.of ((e : R →* R').comp χ) (f.hom.app _ s) := TwistedCoefficientModule.map_of _ _ (hom_smul f) s
  have h2 : ((chains χ).map f).f i (TwistedCoefficientModule.of χ s) = TwistedCoefficientModule.of χ (f.hom.app _ s) := TwistedCoefficientModule.map_of _ _ (hom_smul f) s
  refine (twEquiv_of e χ _ _ s).trans (Eq.trans ?_ ((congrArg (twEquiv e χ _ φ.hom) h1).trans (twEquiv_of e χ _ _ _)).symm)
  exact congrArg (fun z => e (φ.hom z)) h2

def cohTwist (X : Space A) (i : ℕ) :
    (coh R i).obj (op ((chains χ).obj X)) ≅
      (ModuleCat.restrictScalars e.toRingHom).obj ((coh R' i).obj (op ((chains ((e : R →* R').comp χ)).obj X))) :=
  HomologicalComplex.homologyMapIso (cochainIso e χ X) i ≪≫
    (((cochains R').obj (op ((chains ((e : R →* R').comp χ)).obj X))).sc i).mapHomologyIso
      (ModuleCat.restrictScalars e.toRingHom)

theorem cohTwist_naturality {X Y : Space A} (f : X ⟶ Y) (i : ℕ) :
    (coh R i).map ((chains χ).map f).op ≫ (cohTwist e χ X i).hom =
      (cohTwist e χ Y i).hom ≫ (ModuleCat.restrictScalars e.toRingHom).map
        ((coh R' i).map ((chains ((e : R →* R').comp χ)).map f).op) := by
  have h := congrArg (fun u => HomologicalComplex.homologyMap u i) (cochainIso_naturality e χ f)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have h2 := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} R') (ComplexShape.up ℕ) i).map
      ((cochains R').map ((chains ((e : R →* R').comp χ)).map f).op)) (ModuleCat.restrictScalars e.toRingHom)
  have h3 : ∀ {P Q S₁ : ModuleCat.{0} R} {T : ModuleCat.{0} R} {a : P ⟶ Q} {b : Q ⟶ S₁} {c : P ⟶ T} {d : T ⟶ S₁} {U : ModuleCat.{0} R}
      {x : S₁ ⟶ U} {V : ModuleCat.{0} R} {y : T ⟶ V} {z : V ⟶ U},
      a ≫ b = c ≫ d → d ≫ x = y ≫ z → a ≫ b ≫ x = (c ≫ y) ≫ z := fun {_ _ _ _ _ _ _ _ _ _ _ _ _} h₁ h₂ => by
    rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]
  exact h3 h h2

def cohTwistEquiv (X : Space A) (i : ℕ) :
    (coh R i).obj (op ((chains χ).obj X)) ≃+ (coh R' i).obj (op ((chains ((e : R →* R').comp χ)).obj X)) :=
  (cohTwist e χ X i).toLinearEquiv.toAddEquiv

theorem finiteCoh_twist (X : Space A) :
    FiniteCoh ((chains ((e : R →* R').comp χ)).obj X) ↔ FiniteCoh ((chains χ).obj X) := by
  have hs : ∀ i (r : R) x, cohTwistEquiv e χ X i (r • x) = e r • cohTwistEquiv e χ X i x := fun i r x =>
    (cohTwist e χ X i).toLinearEquiv.map_smul r x
  constructor <;> rintro ⟨hf, d, hd⟩
  · exact ⟨fun i => (finite_transfer e _ (hs i)).2 (hf i),
      d, fun i hi => have := hd i hi; (cohTwistEquiv e χ X i).toEquiv.subsingleton⟩
  · exact ⟨fun i => (finite_transfer e _ (hs i)).1 (hf i),
      d, fun i hi => have := hd i hi; (cohTwistEquiv e χ X i).symm.toEquiv.subsingleton⟩

theorem lefschetz_twist {X : Space A} (f : X ⟶ X) :
    lefschetzNumber ((chains ((e : R →* R').comp χ)).map f) = e (lefschetzNumber ((chains χ).map f)) := by
  unfold lefschetzNumber
  refine Eq.trans (finsum_congr fun i => ?_) (AddEquiv.map_finsum (e : R ≃+ R') _).symm
  have ht : tr ((coh R' i).map ((chains ((e : R →* R').comp χ)).map f).op).hom =
      e (tr ((coh R i).map ((chains χ).map f).op).hom) :=
    tr_transfer e (cohTwistEquiv e χ X i) (fun r x => (cohTwist e χ X i).toLinearEquiv.map_smul r x) _ _
      fun x => (ConcreteCategory.congr_hom (cohTwist_naturality e χ f i) x).symm
  simp [ht]

end Twist

end ArtinAllFieldsProofs.TwistedChainsLefschetz
