import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
section
namespace LocallySymmetricDeRham
namespace FunctionalFactorsThroughMap
theorem factor {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : W →ₗ[K] V) (F : W →ₗ[K] K) (hF : ∀ w, A w = 0 → F w = 0) : ∃ H : V →ₗ[K] K, ∀ w, H (A w) = F w := by
  have hle : LinearMap.ker A ≤ LinearMap.ker F := fun w hw => hF w hw
  let F2 : LinearMap.range A →ₗ[K] K := ((LinearMap.ker A).liftQ F hle).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨H, hH⟩ := LinearMap.exists_extend F2
  refine ⟨H, fun w => ?_⟩
  have h1 : H (A w) = F2 ⟨A w, w, rfl⟩ := by
    rw [← hH]; rfl
  rw [h1]
  have h2 : A.quotKerEquivRange.symm ⟨A w, w, rfl⟩ = Submodule.Quotient.mk w := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [F2, LinearMap.comp_apply, LinearEquiv.coe_coe, h2, Submodule.liftQ_apply]
end FunctionalFactorsThroughMap
end LocallySymmetricDeRham
end
section
set_option linter.unusedSectionVars false
open scoped TensorProduct
noncomputable section
namespace ArithmeticGroupCohomology
namespace CompleteFiltrationCohomologyTorsion

section cpl
variable {M M' : Type} [AddCommGroup M] [AddCommGroup M']

def IsIterateComplete (u : M →+ M) : Prop :=
  (∀ x, (∀ n, ∃ y, x = u^[n] y) → x = 0) ∧
  ∀ f : ℕ → M, (∀ n, ∃ y, f n - f (n + 1) = u^[n] y) → ∃ L, ∀ n, ∃ y, f n - L = u^[n] y

theorem sub_mem_range_iterate_telescope (u : M →+ M) (f : ℕ → M) (h : ∀ n, ∃ y, f n - f (n + 1) = u^[n] y) (m k : ℕ) :
    ∃ y, f m - f (m + k) = u^[m] y := by
  induction k with
  | zero => exact ⟨0, by simp [iterate_map_zero]⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := h (m + k)
    refine ⟨y + u^[k] z, ?_⟩
    rw [iterate_map_add, ← Function.iterate_add_apply, ← hy, ← hz, ← add_assoc]
    abel

theorem IsIterateComplete.of_equiv {u : M →+ M} {u' : M' →+ M'} (hc : IsIterateComplete u) (e : M ≃+ M') (h : ∀ x, e (u x) = u' (e x)) :
    IsIterateComplete u' := by
  have hs : ∀ n x, e (u^[n] x) = u'^[n] (e x) := fun n x =>
    (Function.Semiconj.iterate_right (f := e) (ga := u) (gb := u') h n) x
  have hs' : ∀ n y, e.symm (u'^[n] y) = u^[n] (e.symm y) := fun n y => by
    apply e.injective; rw [hs]; simp
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · have := hc.1 (e.symm x) fun n => by
      obtain ⟨y, rfl⟩ := hx n
      exact ⟨e.symm y, hs' n y⟩
    simpa using this
  · obtain ⟨L, hL⟩ := hc.2 (fun n => e.symm (f n)) fun n => by
      obtain ⟨y, hy⟩ := hf n
      exact ⟨e.symm y, by rw [← hs', ← hy, map_sub]⟩
    refine ⟨e L, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hL n
    refine ⟨e y, ?_⟩
    rw [← hs, ← hy]
    simp

def piMap (ι : Type) (u : M →+ M) : (ι → M) →+ (ι → M) where
  toFun x i := u (x i)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem piMap_iter (ι : Type) (u : M →+ M) (n : ℕ) (x : ι → M) (i : ι) : (piMap ι u)^[n] x i = u^[n] (x i) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

theorem IsIterateComplete.pi {u : M →+ M} (hc : IsIterateComplete u) (ι : Type) : IsIterateComplete (piMap ι u) := by
  refine ⟨fun x hx => funext fun i => hc.1 _ fun n => ?_, fun f hf => ?_⟩
  · obtain ⟨y, hy⟩ := hx n
    exact ⟨y i, by rw [hy, piMap_iter]⟩
  · have h1 : ∀ i, ∃ L, ∀ n, ∃ y, f n i - L = u^[n] y := fun i => hc.2 (fun n => f n i) fun n => by
      obtain ⟨y, hy⟩ := hf n
      exact ⟨y i, by rw [← piMap_iter, ← hy]; rfl⟩
    choose L hL using h1
    refine ⟨L, fun n => ?_⟩
    choose y hy using fun i => hL i n
    exact ⟨y, funext fun i => by rw [piMap_iter, ← hy]; rfl⟩

end cpl

section smul
variable {T M : Type} [CommRing T] [AddCommGroup M] [Module T M]

abbrev su (M : Type) [AddCommGroup M] [Module T M] (r : T) : M →+ M := DistribSMul.toAddMonoidHom M r

theorem iterate_smul_eq_pow_smul (r : T) (n : ℕ) (y : M) : (su M r)^[n] y = r ^ n • y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]; rfl

theorem mem_span_pow (r : T) (n : ℕ) (x : M) :
    x ∈ ((Ideal.span {r}) ^ n • ⊤ : Submodule T M) ↔ ∃ y, x = r ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, _, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, trivial, h.symm⟩⟩

theorem adic_iff (r : T) : IsAdicComplete (Ideal.span {r}) M ↔ IsIterateComplete (su M r) := by
  constructor
  · intro h
    refine ⟨fun x hx => h.toIsHausdorff.haus' x fun n => ?_, fun f hf => ?_⟩
    · rw [SModEq.zero, mem_span_pow]
      obtain ⟨y, hy⟩ := hx n
      exact ⟨y, by rw [hy, iterate_smul_eq_pow_smul]⟩
    · obtain ⟨L, hL⟩ := h.toIsPrecomplete.prec' f (fun {m n} hmn => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        rw [SModEq.sub_mem, mem_span_pow]
        obtain ⟨y, hy⟩ := sub_mem_range_iterate_telescope _ f hf m k
        exact ⟨y, by rw [hy, iterate_smul_eq_pow_smul]⟩)
      refine ⟨L, fun n => ?_⟩
      have := hL n
      rw [SModEq.sub_mem, mem_span_pow] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, by rw [hy, iterate_smul_eq_pow_smul]⟩
  · intro h
    refine { haus' := fun x hx => h.1 x fun n => ?_, prec' := fun f hf => ?_ }
    · have := hx n
      rw [SModEq.zero, mem_span_pow] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, by rw [hy, iterate_smul_eq_pow_smul]⟩
    · obtain ⟨L, hL⟩ := h.2 f fun n => by
        have := hf (Nat.le_succ n)
        rw [SModEq.sub_mem, mem_span_pow] at this
        obtain ⟨y, hy⟩ := this
        exact ⟨y, by rw [hy, iterate_smul_eq_pow_smul]⟩
      refine ⟨L, fun n => ?_⟩
      rw [SModEq.sub_mem, mem_span_pow]
      obtain ⟨y, hy⟩ := hL n
      exact ⟨y, by rw [hy, iterate_smul_eq_pow_smul]⟩

theorem IsIterateComplete.quot {A B : Type} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B] (r : T) (d : A →ₗ[T] B)
    (hA : IsIterateComplete (su A r)) (hB : IsIterateComplete (su B r))
    (strict : ∀ (n : ℕ) (a : A), (∃ y, d a = r ^ n • y) → ∃ a' c, a = r ^ n • a' + c ∧ d c = 0) :
    IsIterateComplete (su (B ⧸ LinearMap.range d) r) := by
  have mk_iter : ∀ n (y : B), (su (B ⧸ LinearMap.range d) r)^[n] (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (r ^ n • y) := fun n y => by
    rw [iterate_smul_eq_pow_smul]; rfl
  refine ⟨fun x hx => ?_, fun f hf => ?_⟩
  · obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : ∀ n, ∃ (a : A) (b' : B), b = d a + r ^ n • b' := fun n => by
      obtain ⟨y, hy⟩ := hx n
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [mk_iter, Submodule.Quotient.eq] at hy
      obtain ⟨a, ha⟩ := hy
      exact ⟨a, y, by rw [ha]; abel⟩
    choose a b' hab using h1
    have h2 : ∀ n, ∃ a' c, a n - a (n + 1) = r ^ n • a' + c ∧ d c = 0 := fun n =>
      strict n _ ⟨r • b' (n + 1) - b' n, by
        have := (hab n).symm.trans (hab (n + 1))
        rw [map_sub, smul_sub, ← mul_smul, ← pow_succ]
        have e1 : d (a n) = d (a (n + 1)) + r ^ (n + 1) • b' (n + 1) - r ^ n • b' n := by
          rw [← this]; abel
        rw [e1]; abel⟩
    choose a' c hac hc using h2
    let s : ℕ → A := fun n => a n + ∑ i ∈ Finset.range n, c i
    have hs : ∀ n, ∃ y, s n - s (n + 1) = (su A r)^[n] y := fun n =>
      ⟨a' n, by
        rw [iterate_smul_eq_pow_smul]
        simp only [s, Finset.sum_range_succ]
        have := hac n
        rw [sub_eq_iff_eq_add] at this
        rw [this]; abel⟩
    obtain ⟨L, hL⟩ := hA.2 s hs
    have hds : ∀ n, d (s n) = d (a n) := fun n => by
      simp [s, map_sum, hc]
    have : b - d L = 0 := hB.1 _ fun n => by
      obtain ⟨y, hy⟩ := hL n
      rw [iterate_smul_eq_pow_smul] at hy
      refine ⟨b' n + d y, ?_⟩
      rw [iterate_smul_eq_pow_smul, smul_add, ← map_smul, ← hy, map_sub, hds, hab n]
      abel
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨L, (sub_eq_zero.1 this).symm⟩
  ·
    have h1 : ∀ n (g : B), Submodule.Quotient.mk (p := LinearMap.range d) g = f n →
        ∃ g' : B, Submodule.Quotient.mk (p := LinearMap.range d) g' = f (n + 1) ∧ ∃ y, g - g' = r ^ n • y := fun n g hg => by
      obtain ⟨y, hy⟩ := hf n
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine ⟨g - r ^ n • y, ?_, y, by abel⟩
      rw [mk_iter] at hy
      rw [Submodule.Quotient.mk_sub, hg, ← hy]; abel
    obtain ⟨g₀, hg₀⟩ := Submodule.Quotient.mk_surjective (LinearMap.range d) (f 0)
    let G : ∀ n, {g : B // Submodule.Quotient.mk (p := LinearMap.range d) g = f n} := fun n =>
      Nat.rec ⟨g₀, hg₀⟩ (fun n g => ⟨(h1 n g.1 g.2).choose, (h1 n g.1 g.2).choose_spec.1⟩) n
    have hG : ∀ n, ∃ y, (G n).1 - (G (n + 1)).1 = (su B r)^[n] y := fun n => by
      obtain ⟨y, hy⟩ := (h1 n (G n).1 (G n).2).choose_spec.2
      exact ⟨y, by rw [iterate_smul_eq_pow_smul]; exact hy⟩
    obtain ⟨L, hL⟩ := hB.2 (fun n => (G n).1) hG
    refine ⟨Submodule.Quotient.mk L, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hL n
    refine ⟨Submodule.Quotient.mk y, ?_⟩
    rw [mk_iter, ← (G n).2, ← Submodule.Quotient.mk_sub, ← iterate_smul_eq_pow_smul, ← hy]

end smul

theorem finite_adic {O M : Type} [CommRing O] [IsNoetherianRing O] (I : Ideal O) [IsAdicComplete I O]
    [AddCommGroup M] [Module O M] [Module.Finite O M] : IsAdicComplete I M := by
  rw [← AdicCompletion.of_bijective_iff]
  let e : O ≃ₗ[O] AdicCompletion I O := AdicCompletion.ofLinearEquiv I O
  let ψ : M ≃ₗ[O] AdicCompletion I M :=
    (TensorProduct.lid O M).symm ≪≫ₗ (e.rTensor M) ≪≫ₗ
      (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).restrictScalars O
  have h1 : AdicCompletion.of I O 1 = 1 := rfl
  have : ⇑(AdicCompletion.of I M) = ψ := by
    funext x
    show _ = AdicCompletion.ofTensorProduct I M (AdicCompletion.of I O 1 ⊗ₜ[O] x)
    rw [AdicCompletion.ofTensorProduct_tmul, h1, one_smul]
  rw [this]
  exact ψ.bijective

end CompleteFiltrationCohomologyTorsion
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace KernelRepresentationShift
variable {T Γ : Type} [CommRing T] [Group Γ]

def kerSub {X Y : Rep.{0} T Γ} (f : X ⟶ Y) : Subrepresentation X.ρ where
  toSubmodule := LinearMap.ker f.hom.toLinearMap
  apply_mem_toSubmodule g v hv := by
    have h : f.hom v = 0 := hv
    show f.hom (X.ρ g v) = 0
    rw [Rep.hom_comm_apply, h, map_zero]

def kerRep {X Y : Rep.{0} T Γ} (f : X ⟶ Y) : Rep.{0} T Γ := Rep.of (kerSub f).toRepresentation

def kerIncl {X Y : Rep.{0} T Γ} (f : X ⟶ Y) : kerRep f ⟶ X :=
  Rep.ofHom ⟨(kerSub f).toSubmodule.subtype, fun g => by ext v; rfl⟩

def kerLift {W X Y : Rep.{0} T Γ} (f : X ⟶ Y) (g : W ⟶ X) (h : ∀ w, f.hom (g.hom w) = 0) : W ⟶ kerRep f :=
  Rep.ofHom ⟨LinearMap.codRestrict (kerSub f).toSubmodule g.hom.toLinearMap h, fun a => by
    ext v
    exact Rep.hom_comm_apply g a v⟩

theorem kerIncl_apply {X Y : Rep.{0} T Γ} (f : X ⟶ Y) (z : kerRep f) : (kerIncl f).hom z = z.1 := rfl
theorem kerIncl_zero {X Y : Rep.{0} T Γ} (f : X ⟶ Y) (z : kerRep f) : f.hom ((kerIncl f).hom z) = 0 := z.2
theorem kerLift_apply {W X Y : Rep.{0} T Γ} (f : X ⟶ Y) (g : W ⟶ X) (h : ∀ w, f.hom (g.hom w) = 0) (w : W) :
    (kerIncl f).hom ((kerLift f g h).hom w) = g.hom w := rfl
theorem kerIncl_inj {X Y : Rep.{0} T Γ} (f : X ⟶ Y) : Function.Injective (kerIncl f).hom :=
  Subtype.val_injective
theorem kerIncl_range {X Y : Rep.{0} T Γ} (f : X ⟶ Y) (v : X) (h : f.hom v = 0) : v ∈ Set.range (kerIncl f).hom :=
  ⟨⟨v, h⟩, rfl⟩

theorem shortExact_of (S : ShortComplex (Rep.{0} T Γ)) (inj : Function.Injective S.f.hom)
    (surj : Function.Surjective S.g.hom) (ex : ∀ v, S.g.hom v = 0 → v ∈ Set.range S.f.hom) : S.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful S (forget₂ (Rep.{0} T Γ) (ModuleCat T)),
      ShortComplex.moduleCat_exact_iff]
    intro v hv
    exact ex v hv
  mono_f := (Rep.mono_iff_injective _).2 inj
  epi_g := (Rep.epi_iff_surjective _).2 surj

structure AcyclicResolution₂ (T Γ : Type) [CommRing T] [Group Γ] : Type 1 where
  M : Rep.{0} T Γ
  X : ℕ → Rep.{0} T Γ
  d : ∀ k, X k ⟶ X (k + 1)
  e : M ⟶ X 0
  sq : ∀ k v, (d (k + 1)).hom ((d k).hom v) = 0
  inj : Function.Injective e.hom
  ex0 : ∀ v, (d 0).hom v = 0 ↔ v ∈ Set.range e.hom
  ex : ∀ k v, (d (k + 1)).hom v = 0 → v ∈ Set.range (d k).hom
  ac : ∀ k j (x : groupCohomology (X k) (j + 1)), x = 0

def AcyclicResolution₂.shift (Q : AcyclicResolution₂ T Γ) : AcyclicResolution₂ T Γ where
  M := kerRep (Q.d 1)
  X k := Q.X (k + 1)
  d k := Q.d (k + 1)
  e := kerIncl (Q.d 1)
  sq k v := Q.sq (k + 1) v
  inj := kerIncl_inj _
  ex0 v := ⟨fun h => kerIncl_range _ v h, fun ⟨z, hz⟩ => hz ▸ kerIncl_zero _ z⟩
  ex k v h := Q.ex (k + 1) v h
  ac k := Q.ac (k + 1)

def AcyclicResolution₂.proj (Q : AcyclicResolution₂ T Γ) : Q.X 0 ⟶ Q.shift.M := kerLift (Q.d 1) (Q.d 0) (Q.sq 0)

theorem AcyclicResolution₂.proj_apply (Q : AcyclicResolution₂ T Γ) (u : Q.X 0) : Q.shift.e.hom (Q.proj.hom u) = (Q.d 0).hom u := rfl

theorem AcyclicResolution₂.proj_e (Q : AcyclicResolution₂ T Γ) : Q.e ≫ Q.proj = 0 := by
  ext m
  apply Q.shift.inj
  show Q.shift.e.hom (Q.proj.hom (Q.e.hom m)) = Q.shift.e.hom 0
  rw [Q.proj_apply, map_zero, (Q.ex0 _).2 ⟨m, rfl⟩]
  rfl

theorem AcyclicResolution₂.proj_ker (Q : AcyclicResolution₂ T Γ) (v : Q.X 0) (h : Q.proj.hom v = 0) : v ∈ Set.range Q.e.hom := by
  apply (Q.ex0 v).1
  rw [← Q.proj_apply, h, map_zero]
  rfl

def AcyclicResolution₂.resolutionShortComplex (Q : AcyclicResolution₂ T Γ) : ShortComplex (Rep.{0} T Γ) := ShortComplex.mk Q.e Q.proj Q.proj_e

theorem AcyclicResolution₂.resolutionShortComplex_shortExact (Q : AcyclicResolution₂ T Γ) : Q.resolutionShortComplex.ShortExact := by
  refine shortExact_of _ Q.inj ?_ ?_
  · intro z
    obtain ⟨u, hu⟩ := Q.ex 0 (Q.shift.e.hom z) (kerIncl_zero _ z)
    exact ⟨u, Q.shift.inj (by show Q.shift.e.hom (Q.proj.hom u) = _; rw [Q.proj_apply, hu])⟩
  · exact fun v hv => Q.proj_ker v hv

def AcyclicResolution₂.IsClosedInvariant₂ (Q : AcyclicResolution₂ T Γ) (k : ℕ) (v : Q.X k) : Prop := (∀ γ, (Q.X k).ρ γ v = v) ∧ (Q.d k).hom v = 0

theorem AcyclicResolution₂.exists_invariant_of_isClosedInvariant_zero (Q : AcyclicResolution₂ T Γ) (v : Q.X 0) (h : Q.IsClosedInvariant₂ 0 v) : ∃ m : Q.M.ρ.invariants, Q.e.hom m.1 = v := by
  obtain ⟨m, hm⟩ := (Q.ex0 v).1 h.2
  refine ⟨⟨m, fun γ => Q.inj ?_⟩, hm⟩
  rw [Rep.hom_comm_apply, hm, h.1]

def AcyclicResolution₂.cl0 (Q : AcyclicResolution₂ T Γ) (v : Q.X 0) : groupCohomology Q.M 0 := by
  classical
  exact if h : ∃ m : Q.M.ρ.invariants, Q.e.hom m.1 = v then (H0Iso Q.M).inv h.choose else 0

theorem AcyclicResolution₂.class_zero_augmentation_eq_H0Iso_inv (Q : AcyclicResolution₂ T Γ) (m : Q.M.ρ.invariants) : Q.cl0 (Q.e.hom m.1) = (H0Iso Q.M).inv m := by
  have h : ∃ m' : Q.M.ρ.invariants, Q.e.hom m'.1 = Q.e.hom m.1 := ⟨m, rfl⟩
  have e : h.choose = m := Subtype.ext (Q.inj h.choose_spec)
  rw [AcyclicResolution₂.cl0, dif_pos h, e]

def AcyclicResolution₂.cl : ∀ (k : ℕ) (Q : AcyclicResolution₂ T Γ), Q.X k → groupCohomology Q.M k
  | 0, Q => Q.cl0
  | k + 1, Q => fun v => δ Q.resolutionShortComplex_shortExact k (k + 1) rfl (AcyclicResolution₂.cl k Q.shift v)

theorem map_H0 {A B : Rep.{0} T Γ} (f : A ⟶ B) (m : A.ρ.invariants) (m' : B.ρ.invariants)
    (h : f.hom m.1 = m'.1) : map (.id Γ) f 0 ((H0Iso A).inv m) = (H0Iso B).inv m' := by
  apply (ModuleCat.mono_iff_injective (H0Iso B).hom).1 inferInstance
  rw [map_id_comp_H0Iso_hom_apply]
  simp only [Iso.inv_hom_id_apply]
  exact Subtype.ext h

theorem H0Iso_inv_injective (A : Rep.{0} T Γ) : Function.Injective (H0Iso A).inv :=
  (ModuleCat.mono_iff_injective (H0Iso A).inv).1 inferInstance

theorem AcyclicResolution₂.zero_of (Q : AcyclicResolution₂ T Γ) (j : ℕ) : Limits.IsZero (groupCohomology Q.resolutionShortComplex.X₂ (j + 1)) :=
  haveI : Subsingleton (groupCohomology Q.resolutionShortComplex.X₂ (j + 1)) :=
    ⟨fun a b => (Q.ac 0 j a).trans (Q.ac 0 j b).symm⟩
  ModuleCat.isZero_of_subsingleton _

theorem AcyclicResolution₂.isClosedInvariant_augmentation (Q : AcyclicResolution₂ T Γ) (m : Q.M.ρ.invariants) : Q.IsClosedInvariant₂ 0 (Q.e.hom m.1) :=
  ⟨fun γ => by rw [← Rep.hom_comm_apply, m.2 γ], (Q.ex0 _).2 ⟨_, rfl⟩⟩

def AcyclicResolution₂.invariantsToShiftInvariants (Q : AcyclicResolution₂ T Γ) (u : (Q.X 0).ρ.invariants) : Q.shift.M.ρ.invariants :=
  ⟨Q.proj.hom u.1, fun γ => by rw [← Rep.hom_comm_apply, u.2 γ]⟩

theorem mod_lin {A B : ModuleCat.{0} T} (f : A ⟶ B) (t : T) (a b : A) : f (t • a + b) = t • f a + f b := by
  simp

theorem cl_surj : ∀ (k : ℕ) (Q : AcyclicResolution₂ T Γ) (x : groupCohomology Q.M k), ∃ v, Q.IsClosedInvariant₂ k v ∧ AcyclicResolution₂.cl k Q v = x
  | 0, Q, x => by
    induction x using H0_induction_on with
    | h m => exact ⟨Q.e.hom m.1, Q.isClosedInvariant_augmentation m, Q.class_zero_augmentation_eq_H0Iso_inv m⟩
  | k + 1, Q, x => by
    have h : Epi (δ Q.resolutionShortComplex_shortExact k (k + 1) rfl) := epi_δ_of_isZero Q.resolutionShortComplex_shortExact k (Q.zero_of k)
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).1 h x
    obtain ⟨v, hv, e⟩ := cl_surj k Q.shift y
    exact ⟨v, hv, by rw [← hy, ← e]; rfl⟩

theorem cl_lin : ∀ (k : ℕ) (Q : AcyclicResolution₂ T Γ) (v v' : Q.X k) (t : T), Q.IsClosedInvariant₂ k v → Q.IsClosedInvariant₂ k v' →
    AcyclicResolution₂.cl k Q (t • v + v') = t • AcyclicResolution₂.cl k Q v + AcyclicResolution₂.cl k Q v'
  | 0, Q, v, v', t, hv, hv' => by
    obtain ⟨m, rfl⟩ := Q.exists_invariant_of_isClosedInvariant_zero v hv
    obtain ⟨m', rfl⟩ := Q.exists_invariant_of_isClosedInvariant_zero v' hv'
    have e : t • Q.e.hom m.1 + Q.e.hom m'.1 = Q.e.hom (t • m + m').1 := by simp
    show Q.cl0 _ = t • Q.cl0 _ + Q.cl0 _
    rw [e, Q.class_zero_augmentation_eq_H0Iso_inv, Q.class_zero_augmentation_eq_H0Iso_inv, Q.class_zero_augmentation_eq_H0Iso_inv, map_add, map_smul]
  | k + 1, Q, v, v', t, hv, hv' => by
    show δ Q.resolutionShortComplex_shortExact k (k + 1) rfl (AcyclicResolution₂.cl k Q.shift (t • v + v')) =
      t • δ Q.resolutionShortComplex_shortExact k (k + 1) rfl (AcyclicResolution₂.cl k Q.shift v) + δ Q.resolutionShortComplex_shortExact k (k + 1) rfl (AcyclicResolution₂.cl k Q.shift v')
    refine (congrArg (fun x => δ Q.resolutionShortComplex_shortExact k (k + 1) rfl x) (cl_lin k Q.shift v v' t hv hv')).trans ?_
    exact mod_lin _ t _ _

theorem cl_zero (Q : AcyclicResolution₂ T Γ) (v : Q.X 0) (h : Q.IsClosedInvariant₂ 0 v) (h0 : AcyclicResolution₂.cl 0 Q v = 0) : v = 0 := by
  obtain ⟨m, rfl⟩ := Q.exists_invariant_of_isClosedInvariant_zero v h
  have e : (H0Iso Q.M).inv m = (H0Iso Q.M).inv 0 := by
    rw [← Q.class_zero_augmentation_eq_H0Iso_inv, map_zero]; exact h0
  rw [H0Iso_inv_injective _ e]; simp

theorem cl_ker : ∀ (k : ℕ) (Q : AcyclicResolution₂ T Γ) (v : Q.X (k + 1)), Q.IsClosedInvariant₂ (k + 1) v →
    (AcyclicResolution₂.cl (k + 1) Q v = 0 ↔ ∃ u, (∀ γ, (Q.X k).ρ γ u = u) ∧ (Q.d k).hom u = v)
  | 0, Q, v, hv => by
    obtain ⟨z, rfl⟩ := Q.shift.exists_invariant_of_isClosedInvariant_zero v hv
    have hc : AcyclicResolution₂.cl 1 Q (Q.shift.e.hom z.1) = δ Q.resolutionShortComplex_shortExact 0 1 rfl ((H0Iso Q.shift.M).inv z) := by
      show δ Q.resolutionShortComplex_shortExact 0 1 rfl (Q.shift.cl0 _) = _
      rw [Q.shift.class_zero_augmentation_eq_H0Iso_inv]
    have hX := mapShortComplex₃_exact Q.resolutionShortComplex_shortExact (i := 0) rfl
    rw [hc]
    constructor
    · intro h
      obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 hX _ h
      induction w using H0_induction_on with
      | h u =>
        have hw' : map (.id Γ) Q.proj 0 ((H0Iso (Q.X 0)).inv u) = (H0Iso Q.shift.M).inv z := hw
        rw [map_H0 Q.proj u (Q.invariantsToShiftInvariants u) rfl] at hw'
        have e := H0Iso_inv_injective _ hw'
        refine ⟨u.1, u.2, ?_⟩
        exact (Q.proj_apply u.1).symm.trans (congrArg (fun y => Q.shift.e.hom y.1) e)
    · rintro ⟨u, hu, e⟩
      have e2 : Q.invariantsToShiftInvariants ⟨u, hu⟩ = z := Subtype.ext (Q.shift.inj (by rw [← e]; exact Q.proj_apply u))
      rw [← e2, ← map_H0 Q.proj ⟨u, hu⟩ (Q.invariantsToShiftInvariants ⟨u, hu⟩) rfl]
      exact ConcreteCategory.congr_hom (mapShortComplex₃ Q.resolutionShortComplex_shortExact (i := 0) rfl).zero _
  | k + 1, Q, v, hv => by
    have h : Mono (δ Q.resolutionShortComplex_shortExact (k + 1) (k + 2) rfl) := mono_δ_of_isZero Q.resolutionShortComplex_shortExact (k + 1) (Q.zero_of k)
    have hi := (ModuleCat.mono_iff_injective _).1 h
    refine Iff.trans ?_ (cl_ker k Q.shift v hv)
    exact map_eq_zero_iff _ hi

structure AcyclicResolution₂.Mor (Q Q' : AcyclicResolution₂ T Γ) where
  fM : Q.M ⟶ Q'.M
  f : ∀ k, Q.X k ⟶ Q'.X k
  comm : ∀ k v, (f (k + 1)).hom ((Q.d k).hom v) = (Q'.d k).hom ((f k).hom v)
  comm_e : ∀ m, (f 0).hom (Q.e.hom m) = Q'.e.hom (fM.hom m)

variable {Q Q' : AcyclicResolution₂ T Γ}

def AcyclicResolution₂.Mor.shift (F : AcyclicResolution₂.Mor Q Q') : AcyclicResolution₂.Mor Q.shift Q'.shift where
  fM := kerLift (Q'.d 1) (kerIncl (Q.d 1) ≫ F.f 1) (fun (w : kerRep (Q.d 1)) => by
    show (Q'.d 1).hom ((F.f 1).hom ((kerIncl (Q.d 1)).hom w)) = 0
    rw [← F.comm, kerIncl_zero, map_zero])
  f k := F.f (k + 1)
  comm k v := F.comm (k + 1) v
  comm_e m := rfl

def AcyclicResolution₂.Mor.shortExactMap (F : AcyclicResolution₂.Mor Q Q') : Q.resolutionShortComplex ⟶ Q'.resolutionShortComplex where
  τ₁ := F.fM
  τ₂ := F.f 0
  τ₃ := F.shift.fM
  comm₁₂ := by
    ext m
    exact (F.comm_e m).symm
  comm₂₃ := by
    ext u
    apply Q'.shift.inj
    exact ((Q'.proj_apply _).trans (F.comm 0 u).symm)

theorem cl_nat : ∀ (k : ℕ) (Q Q' : AcyclicResolution₂ T Γ) (F : AcyclicResolution₂.Mor Q Q') (v : Q.X k), Q.IsClosedInvariant₂ k v →
    AcyclicResolution₂.cl k Q' ((F.f k).hom v) = map (.id Γ) F.fM k (AcyclicResolution₂.cl k Q v)
  | 0, Q, Q', F, v, hv => by
    obtain ⟨m, rfl⟩ := Q.exists_invariant_of_isClosedInvariant_zero v hv
    let m' : Q'.M.ρ.invariants := ⟨F.fM.hom m.1, fun γ => by rw [← Rep.hom_comm_apply, m.2 γ]⟩
    show Q'.cl0 _ = map (.id Γ) F.fM 0 (Q.cl0 _)
    rw [F.comm_e, Q.class_zero_augmentation_eq_H0Iso_inv, map_H0 F.fM m m' rfl, ← Q'.class_zero_augmentation_eq_H0Iso_inv]
  | k + 1, Q, Q', F, v, hv => by
    have e := cl_nat k Q.shift Q'.shift F.shift v hv
    have n := ConcreteCategory.congr_hom
      (δ_naturality Q.resolutionShortComplex_shortExact Q'.resolutionShortComplex_shortExact F.shortExactMap k (k + 1) rfl) (AcyclicResolution₂.cl k Q.shift v)
    exact (congrArg (fun x => δ Q'.resolutionShortComplex_shortExact k (k + 1) rfl x) e).trans n.symm

end KernelRepresentationShift
end LocallySymmetricDeRham
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ContractionAcyclic
variable {T Γ : Type} [CommRing T] [Group Γ]

theorem contract_zero {k : ℕ} (a : Γ) (g : Fin (k + 1) → Γ) :
    Fin.contractNth (0 : Fin (k + 2)) (· * ·) (Fin.cons a g : Fin (k + 2) → Γ) =
      Fin.cons (a * g 0) (fun i => g i.succ) := by
  funext m
  refine Fin.cases ?_ (fun m' => ?_) m
  · simp [Fin.contractNth]
  · simp [Fin.contractNth]

theorem contract_succ {k : ℕ} (a : Γ) (g : Fin (k + 1) → Γ) (j : Fin (k + 1)) :
    Fin.contractNth j.succ (· * ·) (Fin.cons a g : Fin (k + 2) → Γ) =
      Fin.cons a (Fin.contractNth j (· * ·) g) := by
  funext m
  refine Fin.cases ?_ (fun m' => ?_) m
  · simp [Fin.contractNth]
  · have e : (Fin.castSucc m'.succ : Fin (k + 2)) = (Fin.castSucc m').succ := rfl
    simp [Fin.contractNth, e]

theorem sigma_sign (M : Rep.{0} T Γ) (σ : (Γ → M) →+ M) (n : ℕ) (F : Γ → M) :
    σ (fun γ => (-1 : T) ^ n • F γ) = (-1 : T) ^ n • σ F := by
  rcases neg_one_pow_eq_or T n with h | h
  · simp [h]
  · rw [h]
    have : (fun γ => (-1 : T) • F γ) = -F := by funext γ; simp
    rw [this, map_neg]; simp

theorem rho_inv (M : Rep.{0} T Γ) (γ : Γ) (v : M) : M.ρ γ (M.ρ γ⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul]; simp

theorem hom_eq (M : Rep.{0} T Γ) (σ : (Γ → M) →+ M)
    (h1 : ∀ (F : Γ → M) γ₀, σ (fun γ => M.ρ γ₀ (F (γ₀⁻¹ * γ))) = M.ρ γ₀ (σ F))
    (h2 : ∀ v, σ (fun _ => v) = v) (k : ℕ) (c : (Fin (k + 1) → Γ) → M)
    (hc : inhomogeneousCochains.d M (k + 1) c = 0) :
    inhomogeneousCochains.d M k
      (fun g' => σ (fun γ => M.ρ γ (c (Fin.cons γ⁻¹ g')))) = c := by
  funext g
  have key : ∀ γ : Γ, c g = M.ρ γ (c (Fin.cons (γ⁻¹ * g 0) (fun i => g i.succ))) +
      ∑ j : Fin (k + 1), (-1 : T) ^ ((j : ℕ) + 1) • M.ρ γ (c (Fin.cons γ⁻¹ (Fin.contractNth j (· * ·) g))) := by
    intro γ
    have e := congr_fun hc (Fin.cons γ⁻¹ g)
    simp only [inhomogeneousCochains.d_hom_apply] at e
    have t : (fun i => (Fin.cons γ⁻¹ g : Fin (k + 2) → Γ) (Fin.succ i)) = g := by funext i; simp
    rw [Fin.sum_univ_succ, contract_zero] at e
    simp only [contract_succ, Fin.cons_zero, t] at e
    have e2 := congrArg (M.ρ γ) e
    simp only [map_add, map_sum, map_smul] at e2
    simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_one, pow_succ (-1 : T) (_ + 1), mul_neg_one, neg_smul, one_smul, Finset.sum_neg_distrib] at e2
    have e3 := e2.trans (map_zero (M.ρ γ))
    rw [rho_inv] at e3
    have e4 := eq_neg_of_add_eq_zero_left e3
    rw [e4, neg_add, neg_neg, neg_neg]
  have s2 : σ (fun _ => c g) = c g := h2 _
  simp only [inhomogeneousCochains.d_hom_apply]
  have a1 : M.ρ (g 0) (σ fun γ => M.ρ γ (c (Fin.cons γ⁻¹ fun i => g i.succ))) =
      σ (fun γ => M.ρ γ (c (Fin.cons (γ⁻¹ * g 0) fun i => g i.succ))) := by
    rw [← h1]
    congr 1
    funext γ
    rw [← Module.End.mul_apply, ← map_mul]
    simp [mul_inv_rev]
  rw [a1]
  simp_rw [← sigma_sign]
  rw [← map_sum, ← map_add, ← s2]
  congr 1
  funext γ
  simp only [Pi.add_apply, Finset.sum_apply]
  exact (key γ).symm

theorem acyc_core (M : Rep.{0} T Γ) (σ : (Γ → M) →+ M)
    (h1 : ∀ (F : Γ → M) γ₀, σ (fun γ => M.ρ γ₀ (F (γ₀⁻¹ * γ))) = M.ρ γ₀ (σ F))
    (h2 : ∀ v, σ (fun _ => v) = v) (k : ℕ) (x : groupCohomology M (k + 1)) : x = 0 := by
  induction x using groupCohomology_induction_on with
  | h z =>
    have hc : inhomogeneousCochains.d M (k + 1) (iCocycles M (k + 1) z) = 0 := by
      have e1 := ConcreteCategory.congr_hom ((groupCohomology.inhomogeneousCochains M).iCycles_d (k + 1) (k + 2)) z
      simpa [CochainComplex.of.d] using! e1
    have hb := hom_eq M σ h1 h2 k _ hc
    have hz : z = toCocycles M k (k + 1) (fun g' => σ (fun γ => M.ρ γ ((iCocycles M (k + 1) z) (Fin.cons γ⁻¹ g')))) := by
      apply (ModuleCat.mono_iff_injective (iCocycles M (k + 1))).1 inferInstance
      have e1 := ConcreteCategory.congr_hom ((groupCohomology.inhomogeneousCochains M).toCycles_i k (k + 1)) (fun g' => σ (fun γ => M.ρ γ ((iCocycles M (k + 1) z) (Fin.cons γ⁻¹ g'))))
      refine hb.symm.trans (Eq.trans ?_ (Eq.symm (show _ = _ from e1)))
      rw [inhomogeneousCochains.d_def]
    rw [hz]
    exact ConcreteCategory.congr_hom ((groupCohomology.inhomogeneousCochains M).toCycles_comp_homologyπ k (k + 1)) _

end ContractionAcyclic
end LocallySymmetricDeRham
end
end
