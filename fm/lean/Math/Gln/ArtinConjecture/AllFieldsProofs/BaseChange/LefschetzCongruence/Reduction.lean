import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzCongruence.HomologyModPowers
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FreeComplexes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzTraceCongruence
open CategoryTheory ArtinAllFields.Tr
open scoped TensorProduct ChangeOfRings

section Homology
variable {R : Type} [CommRing R] (E : ModuleComplexCategory R) (i : ℕ)

theorem next_eq : (ComplexShape.down ℕ).next i = i - 1 := by
  cases i
  · exact ChainComplex.next_nat_zero
  · exact ChainComplex.next_nat_succ _

def cycIn : ModuleCat.of R (LinearMap.ker (E.d i (i - 1)).hom) ⟶ E.cycles i :=
  E.liftCycles (ModuleCat.ofHom (LinearMap.ker (E.d i (i - 1)).hom).subtype) (i - 1) (next_eq i)
    (by ext x; exact x.2)

theorem cycIn_i (x : LinearMap.ker (E.d i (i - 1)).hom) : (E.iCycles i).hom ((cycIn E i).hom x) = x.1 :=
  (ModuleCat.comp_apply _ _ _).symm.trans (by rw [cycIn, HomologicalComplex.liftCycles_i]; rfl)

def cls : LinearMap.ker (E.d i (i - 1)).hom →ₗ[R] E.homology i := (cycIn E i ≫ E.homologyπ i).hom

theorem iCycles_inj : Function.Injective (E.iCycles i).hom := (ModuleCat.mono_iff_injective _).1 inferInstance

theorem cls_surjective : Function.Surjective (cls E i) := by
  intro y
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (E.homologyπ i)).1 inferInstance y
  have hz : (E.iCycles i).hom z ∈ LinearMap.ker (E.d i (i - 1)).hom :=
    (ModuleCat.comp_apply _ _ _).symm.trans (by rw [E.iCycles_d]; rfl)
  refine ⟨⟨_, hz⟩, ?_⟩
  show (E.homologyπ i).hom ((cycIn E i).hom ⟨_, hz⟩) = (E.homologyπ i).hom z
  exact congrArg _ (iCycles_inj E i (cycIn_i E i ⟨_, hz⟩))

theorem cls_eq_zero (x : LinearMap.ker (E.d i (i - 1)).hom) :
    cls E i x = 0 ↔ x.1 ∈ LinearMap.range (E.d (i + 1) i).hom := by
  have hex : (ShortComplex.mk (E.toCycles (i + 1) i) (E.homologyπ i) (E.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (E.homologyIsCokernel (i + 1) i (ChainComplex.prev ℕ i))
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have ht : ∀ z, (E.iCycles i).hom ((E.toCycles (i + 1) i).hom z) = (E.d (i + 1) i).hom z := fun z =>
    (ModuleCat.comp_apply _ _ _).symm.trans (by rw [HomologicalComplex.toCycles_i])
  constructor
  · intro h
    obtain ⟨z, hz⟩ := hex ((cycIn E i).hom x) h
    exact ⟨z, by rw [← ht, ← cycIn_i E i x]; exact congrArg _ hz⟩
  · rintro ⟨z, hz⟩
    have : (E.toCycles (i + 1) i).hom z = (cycIn E i).hom x := iCycles_inj E i (by rw [ht, hz, cycIn_i])
    show (E.homologyπ i).hom ((cycIn E i).hom x) = 0
    rw [← this]
    exact (ModuleCat.comp_apply _ _ _).symm.trans (by rw [E.toCycles_comp_homologyπ]; rfl)

theorem cls_map {E' : ModuleComplexCategory R} (v : E ⟶ E') (x : LinearMap.ker (E.d i (i - 1)).hom)
    (hx : (v.f i).hom x.1 ∈ LinearMap.ker (E'.d i (i - 1)).hom) :
    (HomologicalComplex.homologyMap v i).hom (cls E i x) = cls E' i ⟨_, hx⟩ := by
  have : (HomologicalComplex.cyclesMap v i).hom ((cycIn E i).hom x) = (cycIn E' i).hom ⟨_, hx⟩ :=
    iCycles_inj E' i (by
      rw [cycIn_i]
      exact (ModuleCat.comp_apply _ _ _).symm.trans (by
        rw [HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply, cycIn_i]))
  show (HomologicalComplex.homologyMap v i).hom ((E.homologyπ i).hom ((cycIn E i).hom x)) =
    (E'.homologyπ i).hom ((cycIn E' i).hom ⟨_, hx⟩)
  rw [← this]
  exact ((ModuleCat.comp_apply _ _ _).symm.trans (by rw [HomologicalComplex.homologyπ_naturality])).trans
    (ModuleCat.comp_apply _ _ _)

end Homology

section Red
variable {W R : Type} [CommRing W] [CommRing R] (φ : W →+* R)

def mk (M : ModuleCat.{0} W) : M →ₛₗ[φ] (ModuleCat.extendScalars φ).obj M where
  toFun x := (1 : R) ⊗ₜ[W, φ] x
  map_add' x y := by
    letI := φ.toAlgebra
    exact TensorProduct.tmul_add (R := W) (1 : R) x y
  map_smul' w x := by
    letI := φ.toAlgebra
    show (1 : R) ⊗ₜ[W] (w • x) = φ w • ((1 : R) ⊗ₜ[W] x)
    rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
    congr 1

theorem mk_surjective (hs : Function.Surjective φ) (M : ModuleCat.{0} W) : Function.Surjective (mk φ M) := by
  letI := φ.toAlgebra
  intro t
  change ∃ a, (1 : R) ⊗ₜ[W] a = t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
  | tmul r x =>
    obtain ⟨w, rfl⟩ := hs r
    refine ⟨w • x, ?_⟩
    rw [← TensorProduct.smul_tmul]
    congr 1
    show φ w * 1 = φ w
    rw [mul_one]
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', TensorProduct.tmul_add _ _ _⟩

theorem mk_eq_zero {c : W} (hker : RingHom.ker φ = Ideal.span {c}) (M : ModuleCat.{0} W) [Module.Free W M]
    (x : M) : mk φ M x = 0 ↔ x ∈ cm c M := by
  classical
  constructor
  · intro h
    letI := φ.toAlgebra
    let b := Module.Free.chooseBasis W M
    change (1 : R) ⊗ₜ[W] x = 0 at h
    have hc : ∀ l, ∃ y, b.repr x l = c * y := by
      intro l
      have e : (b.baseChange R).repr ((1 : R) ⊗ₜ[W] x) l = 0 := by rw [h, map_zero]; rfl
      rw [Module.Basis.baseChange_repr_tmul] at e
      have : b.repr x l ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker]
        simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using e
      rw [hker, Ideal.mem_span_singleton] at this
      exact this
    choose y hy using hc
    refine mem_cm.2 ⟨Finsupp.linearCombination W b (Finsupp.onFinset (b.repr x).support
      (fun l => if b.repr x l = 0 then 0 else y l) (fun l hl => Finsupp.mem_support_iff.2 fun h0 => hl (if_pos h0))), ?_⟩
    apply b.repr.injective
    rw [map_smul, Module.Basis.repr_linearCombination]
    ext l
    simp only [Finsupp.smul_apply, Finsupp.onFinset_apply, smul_eq_mul]
    split
    · rename_i h0; rw [mul_zero, h0]
    · exact (hy l).symm
  · intro hx
    obtain ⟨y, rfl⟩ := mem_cm.1 hx
    rw [LinearMap.map_smulₛₗ, show φ c = 0 from RingHom.mem_ker.1 (hker ▸ Ideal.mem_span_singleton_self c), zero_smul]

theorem mk_map {M N : ModuleCat.{0} W} (f : M ⟶ N) (x : M) :
    ((ModuleCat.extendScalars φ).map f).hom (mk φ M x) = mk φ N (f.hom x) := rfl

variable {C P : ModuleComplexCategory W}

theorem mk_d (a b : ℕ) (x : C.X a) :
    (((red φ).obj C).d a b).hom (mk φ (C.X a) x) = mk φ (C.X b) ((C.d a b).hom x) := rfl

variable {c : W} [∀ i, Module.Free W (C.X i)]

theorem mk_cycle (hker : RingHom.ker φ = Ideal.span {c}) {i : ℕ} {x : C.X i} :
    mk φ (C.X i) x ∈ LinearMap.ker (((red φ).obj C).d i (i - 1)).hom ↔ x ∈ CyclesModulo C c i := by
  show (((red φ).obj C).d i (i - 1)).hom (mk φ (C.X i) x) = 0 ↔ _
  rw [mk_d]
  exact mk_eq_zero φ hker _ _

def homologyClassModulo (hker : RingHom.ker φ = Ideal.span {c}) (i : ℕ) : CyclesModulo C c i →ₛₗ[φ] ((red φ).obj C).homology i where
  toFun x := cls ((red φ).obj C) i ⟨mk φ (C.X i) x.1, (mk_cycle φ hker).2 x.2⟩
  map_add' x y := by
    rw [← map_add]; exact congrArg _ (Subtype.ext (map_add (mk φ (C.X i)) x.1 y.1))
  map_smul' w x := by
    rw [← map_smul]; exact congrArg _ (Subtype.ext ((mk φ (C.X i)).map_smulₛₗ w x.1))

theorem homologyClassModulo_surjective (hs : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {c}) (i : ℕ) :
    Function.Surjective (homologyClassModulo φ (C := C) hker i) := by
  intro h
  obtain ⟨⟨e, he⟩, rfl⟩ := cls_surjective ((red φ).obj C) i h
  obtain ⟨x, rfl⟩ := mk_surjective φ hs (C.X i) e
  exact ⟨⟨x, (mk_cycle φ hker).1 he⟩, rfl⟩

theorem homologyClassModulo_eq_zero_iff (hs : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {c}) (i : ℕ)
    (x : CyclesModulo C c i) : homologyClassModulo φ hker i x = 0 ↔ x.1 ∈ BoundariesModulo C c i := by
  refine (cls_eq_zero _ i _).trans ?_
  rw [mem_boundariesModulo]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨z, rfl⟩ := mk_surjective φ hs (C.X (i + 1)) e
    rw [mk_d] at he
    have h0 : mk φ (C.X i) (x.1 - (C.d (i + 1) i).hom z) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 he.symm
    obtain ⟨w, hw⟩ := mem_cm.1 ((mk_eq_zero φ hker _ _).1 h0)
    exact ⟨z, w, by rw [hw]; abel⟩
  · rintro ⟨z, w, h⟩
    refine ⟨mk φ (C.X (i + 1)) z, ?_⟩
    rw [mk_d]
    show _ = mk φ (C.X i) x.1
    rw [h, map_add, (mk_eq_zero φ hker _ (c • w)).2 (mem_cm.2 ⟨w, rfl⟩), add_zero]

theorem homologyMap_homologyClassModulo [∀ i, Module.Free W (P.X i)] (hker : RingHom.ker φ = Ideal.span {c}) (u : C ⟶ P) (i : ℕ)
    (x : CyclesModulo C c i) : (HomologicalComplex.homologyMap ((red φ).map u) i).hom (homologyClassModulo φ hker i x)
      = homologyClassModulo φ hker i ⟨(u.f i).hom x.1, map_mem_cyclesModulo u x.2⟩ :=
  cls_map _ i ((red φ).map u) ⟨mk φ (C.X i) x.1, (mk_cycle φ hker).2 x.2⟩ _

theorem subsingleton_iff (hs : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {c}) (i : ℕ) :
    Subsingleton (((red φ).obj C).homology i) ↔ CyclesModulo C c i ≤ BoundariesModulo C c i := by
  constructor
  · intro h x hx
    exact (homologyClassModulo_eq_zero_iff φ hs hker i ⟨x, hx⟩).1 (Subsingleton.elim _ _)
  · intro h
    refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨x, rfl⟩ := homologyClassModulo_surjective φ hs hker i y
    exact (homologyClassModulo_eq_zero_iff φ hs hker i x).2 (h x.2)

theorem finite_of_fgMod [IsNoetherianRing W] (hs : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {c})
    (i : ℕ) (h : HomologyModFinite C c i) : Module.Finite R (((red φ).obj C).homology i) := by
  classical
  obtain ⟨S, hS, hle⟩ := h
  haveI : Module.Finite W S := Module.Finite.iff_fg.2 hS
  haveI : RingHomSurjective φ := ⟨hs⟩
  let Q := (S ⊔ BoundariesModulo C c i).map (BoundariesModulo C c i).mkQ
  haveI : Module.Finite W Q := by
    refine Module.Finite.iff_fg.2 ?_
    show ((S ⊔ BoundariesModulo C c i).map (BoundariesModulo C c i).mkQ).FG
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
    exact hS.map _
  haveI : IsNoetherian W Q := isNoetherian_of_isNoetherianRing_of_finite W _
  let Z' : Submodule W Q := LinearMap.range (((BoundariesModulo C c i).mkQ ∘ₗ (CyclesModulo C c i).subtype).codRestrict Q
    fun x => ⟨x.1, hle x.2, rfl⟩)
  obtain ⟨s, hsp⟩ := IsNoetherian.noetherian Z'
  choose f hf using fun q : s => (show q.1 ∈ Z' from hsp ▸ Submodule.subset_span q.2)
  refine Module.finite_def.2 (Submodule.fg_def.2 ⟨Set.range fun q => homologyClassModulo φ hker i (f q), Set.finite_range _, ?_⟩)
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := homologyClassModulo_surjective φ hs hker i y
  have hz : (⟨(BoundariesModulo C c i).mkQ x.1, ⟨x.1, hle x.2, rfl⟩⟩ : Q) ∈ Z' := ⟨x, rfl⟩
  rw [← hsp, show (s : Set Q) = Set.range (fun q : s => q.1) from Subtype.range_coe.symm,
    Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨a, ha⟩ := hz
  have he : x.1 - (∑ q, a q • f q : CyclesModulo C c i).1 ∈ BoundariesModulo C c i := by
    refine (Submodule.Quotient.eq _).1 ?_
    have := congrArg Subtype.val ha
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at this ⊢
    refine this.symm.trans ?_
    rw [← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul]
    congr 1
    exact (congrArg Subtype.val (hf q)).symm
  have : homologyClassModulo φ hker i x = homologyClassModulo φ hker i (∑ q, a q • f q) :=
    sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((homologyClassModulo_eq_zero_iff φ hs hker i _).2 he))
  rw [this, map_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [LinearMap.map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

theorem fgMod_of_finite (hs : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {c})
    (i : ℕ) (h : Module.Finite R (((red φ).obj C).homology i)) : HomologyModFinite C c i := by
  classical
  obtain ⟨n, s, hsp⟩ := Module.Finite.exists_fin (R := R) (M := ((red φ).obj C).homology i)
  choose f hf using fun l => homologyClassModulo_surjective φ hs hker i (s l)
  refine ⟨Submodule.span W (Set.range fun l => (f l).1), Submodule.fg_span (Set.finite_range _), fun x hx => ?_⟩
  have hy : homologyClassModulo φ hker i ⟨x, hx⟩ ∈ Submodule.span R (Set.range s) := hsp ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hy
  choose b hb using fun l => hs (a l)
  have h0 : homologyClassModulo φ hker i (⟨x, hx⟩ - ∑ l, b l • f l) = 0 := by
    rw [map_sub, map_sum, ← ha]
    simp only [LinearMap.map_smulₛₗ, hb, hf, sub_self]
  have h1 := (homologyClassModulo_eq_zero_iff φ hs hker i _).1 h0
  rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum] at h1
  rw [show x = (∑ l, b l • (f l).1) + (x - ∑ l, b l • (f l).1) from (add_sub_cancel _ _).symm]
  exact Submodule.add_mem_sup (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)) h1

variable [∀ i, Module.Free W (P.X i)]

theorem homologyModSurjective_of_quasiIso (hs : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {c}) (u : C ⟶ P)
    (h : QuasiIso ((red φ).map u)) : HomologyModSurjective u c := by
  intro i p hp
  obtain ⟨y, hy⟩ := ((ConcreteCategory.isIso_iff_bijective (HomologicalComplex.homologyMap ((red φ).map u) i)).1
    inferInstance).2 (homologyClassModulo φ hker i ⟨p, hp⟩)
  obtain ⟨x, rfl⟩ := homologyClassModulo_surjective φ hs hker i y
  refine ⟨x.1, x.2, ?_⟩
  have := (homologyMap_homologyClassModulo φ hker u i x).symm.trans hy
  exact (homologyClassModulo_eq_zero_iff φ hs hker i ((⟨_, map_mem_cyclesModulo u x.2⟩ : CyclesModulo P c i) - ⟨p, hp⟩)).1
    (by rw [map_sub, sub_eq_zero]; exact this)

theorem homologyModInjective_of_quasiIso (hs : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.span {c}) (u : C ⟶ P)
    (h : QuasiIso ((red φ).map u)) : HomologyModInjective u c := by
  intro i x hx hux
  refine (homologyClassModulo_eq_zero_iff φ hs hker i ⟨x, hx⟩).1 ?_
  refine ((ConcreteCategory.isIso_iff_bijective (HomologicalComplex.homologyMap ((red φ).map u) i)).1
    inferInstance).1 ?_
  exact (homologyMap_homologyClassModulo φ hker u i ⟨x, hx⟩).trans (((homologyClassModulo_eq_zero_iff φ hs hker i _).2 hux).trans (map_zero _).symm)

end Red
end ArtinAllFieldsProofs.LefschetzTraceCongruence
