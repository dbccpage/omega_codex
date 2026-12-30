import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.GroupRingLinkage.AugmentationQuotient
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.AugmentedRing
open IsLocalRing Ideal ArtinAllFields ArtinAllFields.CyclicPatchedModules

variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] {f : A →+* B} [IsLocalHom f]
variable {J : Ideal A} {x y : A}

theorem faithful (fl : f.Flat) : @Module.FaithfullyFlat A B _ _ f.toAlgebra.toModule := by
  letI := f.toAlgebra
  haveI : Module.Flat A B := fl
  haveI : IsLocalHom (algebraMap A B) := ‹IsLocalHom f›
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem mem_map_iff (fl : f.Flat) : f x ∈ J.map f ↔ x ∈ J := by
  letI := f.toAlgebra
  haveI := faithful fl
  exact ⟨fun h => by rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) J]; exact h, mem_map_of_mem f⟩

theorem colon_map (fl : f.Flat) {I : Ideal A} (h : ∀ z, x * z ∈ J → z ∈ I) {z : B} (hz : f x * z ∈ J.map f) :
    z ∈ I.map f := by
  letI := f.toAlgebra
  haveI : Module.Flat A B := fl
  exact ArtinSoluble.FlatColon.mem h hz

theorem map_sup_single : (J ⊔ span {x}).map f = J.map f ⊔ span {f x} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]

theorem map_sup_pair {p : ℕ} : (J ⊔ span {(p : A), x}).map f = J.map f ⊔ span {(p : B), f x} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_pair, map_natCast]

theorem map_sup_triple {p : ℕ} : (J ⊔ span {(p : A), x, y}).map f = J.map f ⊔ span {(p : B), f x, f y} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_insert_eq, Set.image_pair, map_natCast]

theorem map_inj (fl : f.Flat) {I : Ideal A} : I.map f = J.map f ↔ I = J :=
  ⟨fun h => Ideal.ext fun a => by rw [← mem_map_iff (J := I) fl, h, mem_map_iff fl], fun h => h ▸ rfl⟩

theorem reg_map' (fl : f.Flat) : Reg (J.map f) (f x) ↔ Reg J x :=
  ⟨fun h z hz => (mem_map_iff fl).1 (h _ (by rw [← map_mul]; exact mem_map_of_mem f hz)), fun h _ hz => colon_map fl h hz⟩

theorem ann_map (fl : f.Flat) : Ann (J.map f) (f x) (f y) ↔ Ann J x y := by
  constructor
  · intro h z
    rw [← mem_map_iff (J := J) fl, map_mul, h, ← map_sup_single, mem_map_iff fl]
  · intro h
    refine ann_mk (by rw [← map_mul]; exact mem_map_of_mem f (mul_mem_of_ann h)) fun z hz => ?_
    rw [← map_sup_single]
    exact colon_map fl (fun z => (h z).1) hz

noncomputable def quotBase (J : Ideal A) :
    letI := f.toAlgebra
    letI := (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).toAlgebra
    TensorProduct A (A ⧸ J) B ≃ₗ[A ⧸ J] B ⧸ J.map f :=
  letI := f.toAlgebra
  letI := (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).toAlgebra
  haveI : IsScalarTower A (A ⧸ J) (B ⧸ J.map f) := IsScalarTower.of_algebraMap_eq fun a => rfl
  LinearEquiv.extendScalarsOfSurjective (R := A) Ideal.Quotient.mk_surjective
    ((TensorProduct.comm A (A ⧸ J) B).trans ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B J).symm.toLinearEquiv.restrictScalars A))

theorem cm_map [IsNoetherianRing A] [IsNoetherianRing B] [IsCM B] (fl : f.Flat) :
    IsCM (B ⧸ J.map f) ↔ IsCM (A ⧸ J) := by
  by_cases top : J = ⊤
  · subst top
    exact iff_of_true (cm_cast (Ideal.map_top f).symm cm_top) cm_top
  letI := f.toAlgebra
  haveI : Module.Flat A B := fl
  haveI : IsLocalHom (algebraMap A B) := ‹IsLocalHom f›
  have fib : IsCM (B ⧸ (maximalIdeal A).map f) := ((IsCM.iff_flat A B).1 inferInstance).2
  have mtop : J.map f ≠ ⊤ := fun e => top ((map_inj fl).1 (e.trans (Ideal.map_top f).symm))
  haveI : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.2 top
  haveI : IsLocalRing (A ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  haveI : Nontrivial (B ⧸ J.map f) := Ideal.Quotient.nontrivial_iff.2 mtop
  haveI : IsLocalRing (B ⧸ J.map f) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let g : A ⧸ J →+* B ⧸ J.map f := Ideal.quotientMap _ f Ideal.le_comap_map
  haveI : IsLocalHom g := ⟨fun a ha => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : IsUnit (Ideal.Quotient.mk (J.map f) (f a)) := by simpa [g] using ha
    haveI : IsLocalHom (Ideal.Quotient.mk (J.map f)) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    exact ((isUnit_of_map_unit f a (isUnit_of_map_unit _ _ h1)).map _)⟩
  letI : Algebra (A ⧸ J) (B ⧸ J.map f) := g.toAlgebra
  haveI : IsScalarTower A (A ⧸ J) (B ⧸ J.map f) := IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI : IsLocalHom (algebraMap (A ⧸ J) (B ⧸ J.map f)) := ‹IsLocalHom g›
  haveI : Module.Flat (A ⧸ J) (B ⧸ J.map f) :=
    Module.Flat.of_linearEquiv (quotBase (f := f) J).symm
  have e : (maximalIdeal (A ⧸ J)).map g = ((maximalIdeal A).map f).map (Ideal.Quotient.mk (J.map f)) := by
    rw [Ideal.map_map, show (Ideal.Quotient.mk (J.map f)).comp f = g.comp (Ideal.Quotient.mk J) from rfl, ← Ideal.map_map,
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [IsCM.iff_flat (A ⧸ J) (B ⧸ J.map f)]
  refine and_iff_left ?_
  haveI := fib
  refine IsCM.of_equiv (A := B ⧸ (maximalIdeal A).map f) ?_
  exact ((DoubleQuot.quotQuotEquivQuotOfLE (Ideal.map_mono (le_maximalIdeal top))).symm).trans (Ideal.quotEquivOfEq e.symm)

set_option maxHeartbeats 1600000 in
theorem flat_of_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (g : S →+* T)
    (hf : @Module.FaithfullyFlat S T _ _ g.toAlgebra.toModule) (h : (g.comp φ).Flat) : φ.Flat := by
  letI : Algebra R S := φ.toAlgebra
  letI : Algebra R T := (g.comp φ).toAlgebra
  letI : Algebra S T := g.toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI : Module.Flat R T := h
  haveI := hf
  show Module.Flat R S
  refine Module.Flat.of_forall_isTrivialRelation fun {l r x} hrx => ?_
  let fB : Fin l → T := fun i => g (x i)
  have hB : ∑ i, r i • fB i = 0 := by
    have := congrArg g hrx
    rw [map_sum, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by simp [fB, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  obtain ⟨k, a, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := T) (f := r) (x := fB) hB
  let col : Fin k → (Fin l → S) := fun j i => φ (a i j)
  let W := Submodule.span S (Set.range col)
  have hx : x ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero W]
    refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := S) (B := T) ((Fin l → S) ⧸ W) ?_
    rw [map_zero]
    show (1 : T) ⊗ₜ[S] W.mkQ x = 0
    have h1' : ∀ i, x i • (1 : T) = ∑ j, col j i • y j := fun i => by
      rw [show x i • (1 : T) = fB i by simp [fB, Algebra.smul_def, RingHom.algebraMap_toAlgebra], h1 i]
      exact Finset.sum_congr rfl fun j _ => by simp [col, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    have sum_single : ∀ v : Fin l → S, W.mkQ v = ∑ i, v i • W.mkQ (Pi.single i 1) := fun v => by
      simp only [← map_smul, ← map_sum]
      congr 1
      simpa using pi_eq_sum_univ' v
    rw [sum_single x, TensorProduct.tmul_sum]
    simp only [← TensorProduct.smul_tmul, h1', TensorProduct.sum_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum, ← sum_single, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨j, rfl⟩), TensorProduct.tmul_zero]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  refine ⟨k, a, c, fun i => ?_, h2⟩
  rw [← hc]
  simp [col, Finset.sum_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]

theorem faithful_quot (fl : f.Flat) :
    @Module.FaithfullyFlat (A ⧸ J) (B ⧸ J.map f) _ _ (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).toAlgebra.toModule := by
  letI := f.toAlgebra
  haveI := faithful fl
  letI := (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).toAlgebra
  exact Module.FaithfullyFlat.of_linearEquiv (A ⧸ J) _ (quotBase (f := f) J).symm

theorem flatOver_map' (fl : f.Flat) {G : Type} [CommGroup G] (χ : G →* A) :
    FlatOver (J.map f) (f.toMonoidHom.comp χ) ↔ FlatOver J χ := by
  have hf := faithful_quot (J := J) fl
  have hg : (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).Flat :=
    @Module.FaithfullyFlat.toFlat _ _ _ _ (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).toAlgebra.toModule hf
  have hc : (Ideal.Quotient.mk (J.map f)).comp (MonoidAlgebra.lift ℤ B G (f.toMonoidHom.comp χ)).toRingHom =
      (Ideal.quotientMap (J.map f) f Ideal.le_comap_map).comp ((Ideal.Quotient.mk J).comp (MonoidAlgebra.lift ℤ A G χ).toRingHom) :=
    MonoidAlgebra.ringHom_ext (fun r => by simp) (fun m => by simp)
  unfold FlatOver
  rw [hc]
  exact ⟨flat_of_comp _ _ hf, fun h => h.comp hg⟩

end ArtinAllFieldsProofs.AugmentedRing
