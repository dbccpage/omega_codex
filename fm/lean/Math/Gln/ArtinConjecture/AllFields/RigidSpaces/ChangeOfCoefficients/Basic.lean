import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
noncomputable section
namespace ArtinAllFields.OperatorCalculus.CoefficientChange
open CategoryTheory

section
variable {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}

theorem map_mem {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] (g : M →ₛₗ[φ] N) {I : Ideal A} {J : Ideal B}
    (h : ∀ a ∈ I, φ a ∈ J) {m : M} (hm : m ∈ I • (⊤ : Submodule A M)) : g m ∈ J • (⊤ : Submodule B N) := by
  refine Submodule.smul_induction_on hm (fun a ha n _ => ?_) fun _ _ a b => ?_
  · rw [g.map_smulₛₗ]; exact Submodule.smul_mem_smul (h a ha) trivial
  · rw [map_add]; exact add_mem a b

theorem mem_of_map {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] (g : M →ₛₗ[φ] N) {I : Ideal A} {J : Ideal B}
    (h : ∀ b ∈ J, ∃ a ∈ I, φ a = b) (s : Function.Surjective g) (k : ∀ m, g m = 0 → m ∈ I • (⊤ : Submodule A M))
    {m : M} (hm : g m ∈ J • (⊤ : Submodule B N)) : m ∈ I • (⊤ : Submodule A M) := by
  obtain ⟨n, hn, e⟩ : ∃ n ∈ I • (⊤ : Submodule A M), g n = g m := by
    refine Submodule.smul_induction_on hm (fun b hb n _ => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := h b hb
      obtain ⟨n, rfl⟩ := s n
      exact ⟨a • n, Submodule.smul_mem_smul ha trivial, g.map_smulₛₗ _ _⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨_, add_mem ha hb, map_add _ _ _⟩
  simpa using add_mem (k (m - n) (by simp [e])) hn

variable (C : Coeff φ) {M N : ModuleCat.{0} A}

def hom : (M ⟶ N) →ₛₗ[φ] (C.F.obj M ⟶ C.F.obj N) where
  toFun := C.F.map
  map_add' _ _ := C.F.map_add
  map_smul' := C.smul

def pt : M →ₗ[A] (ModuleCat.of A A ⟶ M) where
  toFun m := ModuleCat.ofHom (LinearMap.toSpanSingleton A M m)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def vec : M →ₛₗ[φ] C.F.obj M where
  toFun m := (C.F.map (pt m)).hom (C.unit.some.inv.hom 1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [C.smul]

def form (s : M →ₗ[A] A) : C.F.obj M →ₗ[B] B := (C.F.map (X := M) (ModuleCat.ofHom s) ≫ C.unit.some.hom).hom

theorem map_vec (f : M ⟶ N) (m : M) : (C.F.map f).hom (vec C m) = vec C (f.hom m) := by
  have : pt (f.hom m) = pt m ≫ f := by ext; simp [pt]
  simp [vec, this]

theorem form_map (f : M ⟶ N) (s : N →ₗ[A] A) (v) : form C s ((C.F.map f).hom v) = form C (s ∘ₗ f.hom) v := by
  simp [form]

theorem form_vec (s : M →ₗ[A] A) (m : M) : form C s (vec C m) = φ (s m) := by
  change C.unit.some.hom.hom ((C.F.map (X := M) (ModuleCat.ofHom s)).hom (vec C m)) = _
  have : pt (M := .of A A) (s m) = s m • 𝟙 _ := by ext; simp [pt]
  rw [map_vec]
  simp [vec, this, C.smul]

theorem map_of_sum {r : ℕ} (f : M ⟶ N) (s : Fin r → M →ₗ[A] A) (t : Fin r → N) (h : ∀ m, f.hom m = ∑ k, s k m • t k) (v) :
    (C.F.map f).hom v = ∑ k, form C (s k) v • vec C (t k) := by
  have : f = ∑ k, (ModuleCat.ofHom (s k) : M ⟶ _) ≫ pt (t k) := by ext m; simp [h, pt]
  rw [this, C.F.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = _ • (C.F.map (pt (t k))).hom (C.unit.some.inv.hom 1)
  rw [← map_smul, ← map_smul]
  simp [form]

def free (r : ℕ) : C.F.obj (.of A (Fin r → A)) ≅ .of B (Fin r → B) where
  hom := ModuleCat.ofHom (LinearMap.pi fun k => form C (M := .of A (Fin r → A)) (LinearMap.proj k))
  inv := ModuleCat.ofHom (Fintype.linearCombination B fun k => vec C (M := .of A (Fin r → A)) (Pi.single k 1))
  hom_inv_id := by
    rw [← C.F.map_id]; ext v
    exact (map_of_sum C (𝟙 (ModuleCat.of A (Fin r → A))) (fun k => LinearMap.proj k) (fun k => Pi.single k 1)
      (fun m => by ext k; simp [Pi.single_apply]) v).symm
  inv_hom_id := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun k => ?_)
    change form C (M := .of A (Fin r → A)) (LinearMap.proj k) (∑ l, v l • vec C (M := .of A (Fin r → A)) (Pi.single l 1)) = v k
    have := form_vec C (M := .of A (Fin r → A))
    dsimp only at this
    simp [this, Pi.single_apply]

open CochainComplex HomComplex in
theorem exists_fibre {Y Y₂ : Cx A} (g : Y ⟶ Y₂) : ∃ (V : Cx A) (p : V ⟶ Y), Htpy (p ≫ g) 0 ∧
    ∀ (W : Cx B) (k : W ⟶ C.cx.obj Y), Htpy (k ≫ C.cx.map g) 0 → ∃ l, k = l ≫ C.cx.map p := by
  refine ⟨_, mappingCocone.fst g, ⟨(Cochain.equivHomotopy _ _).symm
    ⟨-mappingCocone.descCochain g (0 : Cochain Y Y₂ (-1)) (.ofHom (𝟙 _)) (by simp), ?_⟩⟩, fun W k ⟨h⟩ => ?_⟩
  · rw [δ_neg, mappingCocone.δ_descCochain _ _ _ _ 1 (by simp)]
    simp [Cochain.ofHom_comp]
  obtain ⟨i, h1, h2⟩ : ∃ i : Cochain Y (mappingCocone g) 0, i.comp (.ofHom (mappingCocone.fst g)) (add_zero _) = .ofHom (𝟙 _) ∧
      δ 0 1 i = -(Cochain.ofHom g).comp (mappingCocone.inr g).1 (zero_add _) := by
    refine ⟨mappingCocone.liftCochain g (.ofHom (𝟙 _)) (0 : Cochain Y Y₂ (-1)) (by simp), by simp, ?_⟩
    rw [mappingCocone.δ_liftCochain _ _ _ _ 1 (by simp)]
    simp
  have h3 : (mappingCocone.inr g).1.comp (.ofHom (mappingCocone.fst g)) (add_zero _) = 0 := by
    ext1; simp
  refine ⟨(Cocycle.mk ((Cochain.ofHom k).comp (i.map C.F) (zero_add _) -
    (Cochain.ofHomotopy h).comp ((mappingCocone.inr g).1.map C.F) (by simp)) 1 (by simp) ?_).homOf, Cochain.ofHom_injective ?_⟩
  · rw [δ_sub, δ_ofHom_comp, δ_comp _ _ _ 0 2 1 (by simp) (by simp) (by simp), δ_map, δ_map, h2]
    simp [Cochain.ofHom_comp]
  · rw [Cochain.ofHom_comp, Cocycle.cochain_ofHom_homOf_eq_coe, Cocycle.mk_coe, Cochain.sub_comp,
      Cochain.comp_assoc_of_third_is_zero_cochain, Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.map_ofHom,
      ← Cochain.map_comp, ← Cochain.map_comp, h1, h3]
    simp

open TensorProduct in
theorem tens_surjective (s : Function.Surjective φ) [Module.Projective A M] : Function.Surjective ((tens φ).F.map (X := M) (Y := N)) := by
  letI := φ.toAlgebra
  have (f : B ⊗[A] M →ₗ[B] B ⊗[A] N) : ∃ g : M →ₗ[A] N, g.baseChange B = f := by
    obtain ⟨g, hg⟩ := Module.projective_lifting_property (mk A B N 1) (f.restrictScalars A ∘ₗ mk A B M 1) (mk_surjective A N B s)
    exact ⟨g, by ext m; exact congr($hg m)⟩
  intro f
  obtain ⟨g, hg⟩ := this f.hom
  exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩

theorem mem_iff_sum {M : Type} [AddCommGroup M] [Module A M] {n : ℕ} (g : Fin n → A) (m : M) :
    m ∈ Ideal.span (Set.range g) • (⊤ : Submodule A M) ↔ ∃ u : Fin n → M, ∑ k, g k • u k = m := by
  refine ⟨fun hm => ?_, ?_⟩
  refine Submodule.smul_induction_on hm (fun b hb n _ => ?_) ?_
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hb
    exact ⟨fun k => c k • n, by simp [Finset.sum_smul, smul_smul, mul_comm]⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [Finset.sum_add_distrib]⟩
  · rintro ⟨u, rfl⟩
    exact sum_mem fun k _ => Submodule.smul_mem_smul (Ideal.subset_span ⟨k, rfl⟩) trivial

theorem mem_of_range [Module.Projective A M] {I : Ideal A} (fg : I.FG) (f : M ⟶ N) (h : ∀ m, f.hom m ∈ I • (⊤ : Submodule A N)) :
    f ∈ I • (⊤ : Submodule A (M ⟶ N)) := by
  obtain ⟨n, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  let p : (Fin n → N) →ₗ[A] N := ∑ k, g k • LinearMap.proj k
  obtain ⟨u, hu⟩ := Module.projective_lifting_property p.rangeRestrict
    (f.hom.codRestrict _ fun m => by simpa [p] using (mem_iff_sum g _).1 (h m)) p.surjective_rangeRestrict
  refine (mem_iff_sum g _).2 ⟨fun k => ModuleCat.ofHom (LinearMap.proj k ∘ₗ u), ?_⟩
  ext m
  have : p (u m) = f.hom m := congr(($hu m).1)
  simpa [p] using this

open TensorProduct in
theorem tens_ker (s : Function.Surjective φ) (f : M ⟶ N) (h : (tens φ).F.map f = 0) (m : M) :
    f.hom m ∈ RingHom.ker φ • (⊤ : Submodule A N) := by
  letI := φ.toAlgebra
  have h : (1 : B) ⊗ₜ[A] f.hom m = 0 := congr(($h).hom ((1 : B) ⊗ₜ[A] m))
  have e : B →ₐ[A] A ⧸ RingHom.ker φ := (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) s).symm.toAlgHom
  have := congr(quotTensorEquivQuotSMul N (RingHom.ker φ) (e.toLinearMap.rTensor N $h))
  simpa using this

theorem rankAt_iff {x : A →+* B} {Y Y' : Cx A} {f : Y ⟶ Y'} {i : ℤ} {r : ℕ} (e : M ≅ .of A (Fin r → A)) : RankAt x f i r ↔
    ∃ h : A, IsUnit (x h) ∧ ∃ (a : Y.X i ⟶ Y'.X (i - 1)) (b : Y.X (i + 1) ⟶ Y'.X i) (s : Y.X i ⟶ M) (t : M ⟶ Y'.X i),
    h • f.f i - a ≫ Y'.d _ _ - Y.d _ _ ≫ b - s ≫ t ∈ RingHom.ker x • (⊤ : Submodule A (Y.X i ⟶ Y'.X i)) :=
  ⟨fun ⟨h, u, a, b, s, t, k⟩ => ⟨h, u, a, b, s ≫ e.inv, e.hom ≫ t, by simpa using k⟩,
    fun ⟨h, u, a, b, s, t, k⟩ => ⟨h, u, a, b, s ≫ e.hom, e.inv ≫ t, by simpa using k⟩⟩

theorem hom_defect {P Q T : ModuleCat.{0} A} (h : A) (f : M ⟶ N) (a : M ⟶ P) (d : P ⟶ N) (d' : M ⟶ Q) (b : Q ⟶ N) (s : M ⟶ T) (t : T ⟶ N) :
    hom C (h • f - a ≫ d - d' ≫ b - s ≫ t) =
      φ h • C.F.map f - C.F.map a ≫ C.F.map d - C.F.map d' ≫ C.F.map b - C.F.map s ≫ C.F.map t := by
  simp [hom, C.smul]

theorem map_eq_iff {Y : Cx A} {Y' : Cx B} (L : Lift φ Y Y') (f : Y ⟶ Y) (f' : Y' ⟶ Y') :
    L.map f = f' ↔ ∀ i v, (L.e.hom.f i).hom ((L.C.F.map (f.f i)).hom v) = (f'.f i).hom ((L.e.hom.f i).hom v) :=
  (L.e.inv_comp_eq (f := L.C.cx.map f ≫ L.e.hom) (g := f')).trans
    ⟨fun h i v => congr((($h).f i).hom v), fun h => by ext i v; exact h i v⟩

end

variable {I R : Type} {A : I → Type} [∀ i, CommRing (A i)] [CommRing R] {M N : ∀ i, ModuleCat.{0} (A i)}

variable (M N) in
def piHom : (∀ i, M i ⟶ N i) →ₗ[∀ i, A i] (piMod.obj M ⟶ piMod.obj N) where
  toFun f := piMod.map (X := M) (Y := N) f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (M N) in
theorem piHom_bijective : Function.Bijective (piHom M N) := by
  classical
  constructor
  · intro f g h
    ext i m
    have (v : ∀ i, M i) : (f i).hom (v i) = (g i).hom (v i) := congr(($h).hom v i)
    simpa using this (Pi.single i m)
  have (f : (∀ i, M i) →ₗ[∀ i, A i] ∀ i, N i) (i) : ∃ g : M i →ₗ[A i] N i, ∀ v, g (v i) = f v i := by
    have k (a : A i) (v : ∀ i, M i) : f (Pi.single i (a • v i)) i = a • f v i := by
      have : Pi.single i (a • v i) = (Pi.single i a : ∀ i, A i) • v := by
        ext j; rcases eq_or_ne j i with rfl | h <;> simp [*]
      simp [this]
    exact ⟨⟨⟨fun m => f (Pi.single i m) i, by simp [Pi.single_add]⟩, fun a m => by simpa using k a (Pi.single i m)⟩,
      fun v => by simpa using k 1 v⟩
  intro f
  choose g hg using this f.hom
  exact ⟨fun i => ModuleCat.ofHom (g i), ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => hg i v)⟩

open TensorProduct in
def one {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (W : ModuleCat.{0} A) : W →ₛₗ[φ] (tens φ).F.obj W :=
  letI := φ.toAlgebra
  (⟨⟨fun y => 1 ⊗ₜ y, tmul_add _⟩, fun a _ => (tmul_smul a _ _).trans (algebraMap_smul B a _).symm⟩ : W →ₛₗ[φ] B ⊗[A] W)

open TensorProduct in
theorem one_bijective {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (W : ModuleCat.{0} A) (P : ModuleCat.{0} B) :
    Function.Bijective fun g : (tens φ).F.obj W ⟶ P => g.hom.comp (one φ W) := by
  letI := φ.toAlgebra
  refine ⟨fun f g h => ModuleCat.hom_ext ((isBaseChange A W B).algHom_ext f.hom g.hom (LinearMap.congr_fun h)), fun g => ?_⟩
  letI := Module.compHom P φ
  have : IsScalarTower A B P := .of_algebraMap_smul fun _ _ => rfl
  exact ⟨ModuleCat.ofHom (LinearMap.liftBaseChange B (⟨g.toAddHom, g.map_smulₛₗ⟩ : W →ₗ[A] P)), LinearMap.ext fun y => one_smul B (g y)⟩

def unit (W : ModuleCat.{0} (∀ i, A i)) : W ⟶ piMod.obj fun i => (tens (Pi.evalRingHom A i)).F.obj W :=
  ModuleCat.ofHom (Y := ∀ i, (tens (Pi.evalRingHom A i)).F.obj W)
    ⟨⟨fun w i => one (Pi.evalRingHom A i) W w, fun _ _ => funext fun _ => map_add _ _ _⟩,
      fun a w => funext fun i => (one (Pi.evalRingHom A i) W).map_smulₛₗ a w⟩

theorem unit_bijective (W : ModuleCat.{0} (∀ i, A i)) (M : ∀ i, ModuleCat.{0} (A i)) : Function.Bijective fun g => unit W ≫ piHom _ M g := by
  refine ⟨fun f g h => funext fun i => (one_bijective _ W _).1 (LinearMap.ext fun w => congr(($h).hom w i)), fun f => ?_⟩
  choose g hg using fun i => (one_bijective (Pi.evalRingHom A i) W (M i)).2
    ⟨⟨fun w => f.hom w i, fun v w => congrFun (f.hom.map_add v w) i⟩, fun a w => congrFun (f.hom.map_smul a w) i⟩
  exact ⟨g, ModuleCat.hom_ext (LinearMap.ext fun w => funext fun i => LinearMap.congr_fun (hg i) w)⟩

theorem pi_mem {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (A i) (M i)] {𝔞 : Ideal (∀ i, A i)} (fg : 𝔞.FG) (m : ∀ i, M i)
    (h : ∀ i, m i ∈ 𝔞.map (Pi.evalRingHom A i) • (⊤ : Submodule (A i) (M i))) : m ∈ 𝔞 • (⊤ : Submodule (∀ i, A i) (∀ i, M i)) := by
  obtain ⟨n, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  simp only [Ideal.submodule_span_eq, Ideal.map_span, ← Set.range_comp, mem_iff_sum] at h ⊢
  choose u hu using h
  exact ⟨fun k i => u i k, funext fun i => by simpa using hu i⟩

theorem rankAt_pi_iff {x : (∀ i, A i) →+* R} {Y Y' : ∀ i, Cx (A i)} {f : ∀ i, Y i ⟶ Y' i} {n : ℤ} {r : ℕ} : RankAt x (piMap f) n r ↔
    ∃ h, IsUnit (x h) ∧ ∃ (a : ∀ i, (Y i).X n ⟶ (Y' i).X (n - 1)) (b : ∀ i, (Y i).X (n + 1) ⟶ (Y' i).X n)
      (s : ∀ i, (Y i).X n ⟶ .of (A i) (Fin r → A i)) (t : ∀ i, ModuleCat.of (A i) (Fin r → A i) ⟶ (Y' i).X n),
    (fun i => h i • (f i).f n - a i ≫ (Y' i).d _ _ - (Y i).d _ _ ≫ b i - s i ≫ t i) ∈
      RingHom.ker x • (⊤ : Submodule (∀ i, A i) (∀ i, (Y i).X n ⟶ (Y' i).X n)) := by
  let e : (∀ i, Fin r → A i) ≃ₗ[∀ i, A i] (Fin r → ∀ i, A i) :=
    { Equiv.piComm _ with map_add' _ _ := rfl, map_smul' _ _ := rfl }
  rw [rankAt_iff (M := piMod.obj fun i => .of (A i) (Fin r → A i)) e.toModuleIso]
  constructor <;> rintro ⟨h, u, a, b, s, t, k⟩
  · obtain ⟨a, rfl⟩ := (piHom_bijective _ _).2 a
    obtain ⟨b, rfl⟩ := (piHom_bijective _ _).2 b
    obtain ⟨s, rfl⟩ := (piHom_bijective _ _).2 s
    obtain ⟨t, rfl⟩ := (piHom_bijective _ _).2 t
    refine ⟨h, u, a, b, s, t, mem_of_map (piHom _ _) (fun b hb => ⟨b, hb, rfl⟩) (piHom_bijective _ _).2 (fun m hm => ?_) k⟩
    rw [(map_eq_zero_iff _ (piHom_bijective _ _).1).1 hm]; exact zero_mem _
  · exact ⟨h, u, piHom _ _ a, piHom _ _ b, piHom _ _ s, piHom _ _ t, map_mem (piHom _ _) (fun _ h => h) k⟩

open TensorProduct in
theorem exists_lift {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B} {Y : Cx A} {Y' : Cx B} (η : ∀ i, Y.X i →ₛₗ[φ] Y'.X i)
    (d : ∀ i j y, η j ((Y.d i j).hom y) = (Y'.d i j).hom (η i y)) (sp : ∀ i, Submodule.span B (Set.range (η i)) = ⊤)
    (h : ∀ i (P : ModuleCat.{0} B) (g : Y.X i →ₛₗ[φ] P), ∃ k : Y'.X i →ₗ[B] P, ∀ y, k (η i y) = g y) :
    ∃ L : Lift φ Y Y', L.C = tens φ ∧ ∀ f f', L.map f = f' ↔ ∀ i y, η i ((f.f i).hom y) = (f'.f i).hom (η i y) := by
  letI := φ.toAlgebra
  have ex {M : ModuleCat.{0} A} {P : Type} [AddCommGroup P] [Module B P] (f g : B ⊗[A] M →ₗ[B] P)
      (h : ∀ m, f (1 ⊗ₜ m) = g (1 ⊗ₜ m)) : f = g := (isBaseChange A M B).algHom_ext f g h
  have this (i) : ∃ e : B ⊗[A] Y.X i ≃ₗ[B] Y'.X i, ∀ y, e (1 ⊗ₜ y) = η i y := by
    obtain ⟨k, hk⟩ : ∃ k : Y'.X i →ₗ[B] B ⊗[A] Y.X i, ∀ y, k (η i y) = 1 ⊗ₜ y := h i (.of B (B ⊗[A] Y.X i))
      ⟨⟨fun y => 1 ⊗ₜ y, tmul_add _⟩, fun a y => (tmul_smul a _ _).trans (algebraMap_smul B a _).symm⟩
    obtain ⟨e, he⟩ : ∃ e : B ⊗[A] Y.X i →ₗ[B] Y'.X i, ∀ y, e (1 ⊗ₜ y) = η i y := by
      letI := Module.compHom (Y'.X i) φ
      have : IsScalarTower A B (Y'.X i) := .of_algebraMap_smul fun _ _ => rfl
      exact ⟨LinearMap.liftBaseChange B ⟨(η i).toAddHom, (η i).map_smulₛₗ⟩, fun y => one_smul B _⟩
    exact ⟨.ofLinear e k (LinearMap.ext_on_range (sp i) (by simp [hk, he])) (ex _ _ (by simp [hk, he])), he⟩
  choose e he using this
  have key {i j} (f : Y.X i →ₗ[A] Y.X j) (f' : Y'.X i →ₗ[B] Y'.X j) :
      (∀ v, e j (f.baseChange B v) = f' (e i v)) ↔ ∀ y, η j (f y) = f' (η i y) :=
    ⟨fun h y => by simpa [he] using h (1 ⊗ₜ y), fun h => LinearMap.congr_fun
      (ex ((e j).toLinearMap ∘ₗ f.baseChange B) (f' ∘ₗ (e i).toLinearMap) (by simpa [he] using h))⟩
  refine ⟨⟨tens φ, HomologicalComplex.Hom.isoOfComponents (fun i => (e i).toModuleIso) fun i j _ =>
    ModuleCat.hom_ext (LinearMap.ext fun v => ((key _ _).2 (d i j) v).symm)⟩, rfl, fun f f' => ?_⟩
  exact (map_eq_iff _ f f').trans (forall_congr' fun i => key (f.f i).hom (f'.f i).hom)

end ArtinAllFields.OperatorCalculus.CoefficientChange
