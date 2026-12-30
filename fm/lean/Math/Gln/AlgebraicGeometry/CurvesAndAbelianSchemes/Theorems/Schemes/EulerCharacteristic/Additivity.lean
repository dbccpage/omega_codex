import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.DifferentialSquareZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.VanishingAboveCoverSize
section
namespace FermatProofs.S_LinearMap_sum_neg_one_pow_mul_finrank_eq_zero_of_exact

set_option autoImplicit false

open Module

universe u v

namespace AlternatingFinrankExact

variable {k : Type u} [DivisionRing k]

theorem finrank_eq_range_add_ker {M N : Type v} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [Module.Finite k M] (f : M →ₗ[k] N) :
    finrank k M = finrank k (LinearMap.range f) + finrank k (LinearMap.ker f) :=
  (LinearMap.finrank_range_add_finrank_ker f).symm

theorem main
    (A B C : ℕ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, Module.Finite k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] [∀ i, Module.Finite k (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] [∀ i, Module.Finite k (C i)]
    (f : ∀ i, A i →ₗ[k] B i) (g : ∀ i, B i →ₗ[k] C i) (δ : ∀ i, C i →ₗ[k] A (i + 1))
    (hf0 : Function.Injective (f 0))
    (hfg : ∀ i, Function.Exact (f i) (g i))
    (hgδ : ∀ i, Function.Exact (g i) (δ i))
    (hδf : ∀ i, Function.Exact (δ i) (f (i + 1)))
    (N : ℕ) (hN : Subsingleton (A N)) :
    ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
        ((finrank k (A i) : ℤ) - finrank k (B i) + finrank k (C i)) = 0 := by

  set a : ℕ → ℕ := fun i => finrank k (LinearMap.range (f i)) with ha
  set b : ℕ → ℕ := fun i => finrank k (LinearMap.range (g i)) with hb
  set r : ℕ → ℕ := fun i => finrank k (LinearMap.range (δ i)) with hr

  have hB : ∀ i, finrank k (B i) = b i + a i := fun i => by
    rw [finrank_eq_range_add_ker (g i), (LinearMap.exact_iff.mp (hfg i))]
  have hC : ∀ i, finrank k (C i) = r i + b i := fun i => by
    rw [finrank_eq_range_add_ker (δ i), (LinearMap.exact_iff.mp (hgδ i))]
  have hA : ∀ i, finrank k (A (i + 1)) = a (i + 1) + r i := fun i => by
    rw [finrank_eq_range_add_ker (f (i + 1)), (LinearMap.exact_iff.mp (hδf i))]
  have hA0 : finrank k (A 0) = a 0 := by
    rw [finrank_eq_range_add_ker (f 0), LinearMap.ker_eq_bot.mpr hf0, finrank_bot, add_zero]

  set t : ℕ → ℤ := fun i => Nat.rec (motive := fun _ => ℤ) 0 (fun j _ => (r j : ℤ)) i with ht
  have ht0 : t 0 = 0 := rfl
  have htS : ∀ i, t (i + 1) = r i := fun i => rfl
  have hterm : ∀ i, ((finrank k (A i) : ℤ) - finrank k (B i) + finrank k (C i)) = t i + t (i + 1) := by
    intro i
    cases i with
    | zero =>
      rw [hA0, hB 0, hC 0, ht0, htS]
      push_cast
      ring
    | succ j =>
      rw [hA j, hB (j + 1), hC (j + 1), htS, htS]
      push_cast
      ring

  have htel : ∀ i, (-1 : ℤ) ^ i * (t i + t (i + 1))
      = (-1 : ℤ) ^ i * t i - (-1 : ℤ) ^ (i + 1) * t (i + 1) := fun i => by
    rw [pow_succ]
    ring
  simp_rw [hterm, htel]
  rw [Finset.sum_range_sub' (fun i => (-1 : ℤ) ^ i * t i) N, ht0, mul_zero, zero_sub, neg_eq_zero]

  cases N with
  | zero => rw [ht0, mul_zero]
  | succ m =>
    rw [htS]
    have : r m = 0 := by
      simp only [hr]
      haveI : Subsingleton (LinearMap.range (δ m)) := inferInstance
      exact Module.finrank_zero_of_subsingleton
    rw [this, Nat.cast_zero, mul_zero]

end AlternatingFinrankExact

theorem solution
    {k : Type u} [DivisionRing k] (A B C : ℕ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, Module.Finite k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] [∀ i, Module.Finite k (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] [∀ i, Module.Finite k (C i)]
    (f : ∀ i, A i →ₗ[k] B i) (g : ∀ i, B i →ₗ[k] C i) (δ : ∀ i, C i →ₗ[k] A (i + 1))
    (hf0 : Function.Injective (f 0))
    (hfg : ∀ i, Function.Exact (f i) (g i))
    (hgδ : ∀ i, Function.Exact (g i) (δ i))
    (hδf : ∀ i, Function.Exact (δ i) (f (i + 1)))
    (N : ℕ) (hN : Subsingleton (A N)) :
    ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
        ((Module.finrank k (A i) : ℤ) - Module.finrank k (B i) + Module.finrank k (C i)) = 0 :=
  AlternatingFinrankExact.main A B C f g δ hf0 hfg hgδ hδf N hN
end S_LinearMap_sum_neg_one_pow_mul_finrank_eq_zero_of_exact
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem LinearMap.sum_neg_one_pow_mul_finrank_eq_zero_of_exact
    {k : Type u} [DivisionRing k] (A B C : ℕ → Type v)
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, Module.Finite k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] [∀ i, Module.Finite k (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] [∀ i, Module.Finite k (C i)]
    (f : ∀ i, A i →ₗ[k] B i) (g : ∀ i, B i →ₗ[k] C i) (δ : ∀ i, C i →ₗ[k] A (i + 1))
    (hf0 : Function.Injective (f 0))
    (hfg : ∀ i, Function.Exact (f i) (g i))
    (hgδ : ∀ i, Function.Exact (g i) (δ i))
    (hδf : ∀ i, Function.Exact (δ i) (f (i + 1)))
    (N : ℕ) (hN : Subsingleton (A N)) :
    ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
        ((Module.finrank k (A i) : ℤ) - Module.finrank k (B i) + Module.finrank k (C i)) = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_LinearMap_sum_neg_one_pow_mul_finrank_eq_zero_of_exact.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_eq_add_of_affSES

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace EulerCharAdditivity

open AlgebraicGeometry.OModulePresheaf

variable {k : Type u} [Field k] {V : Scheme.{u}} {π : V ⟶ Spec (.of k)}

noncomputable def cx (F : OModulePresheaf π) (K : V.OrderedAffineCover) : CochainComplex (ModuleCat.{u} k) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of k (F.cochain K i)) (fun i => ModuleCat.ofHom (F.d K i))
    (fun i => ModuleCat.hom_ext (by
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_zero]
      exact F.d_comp_d K i))

theorem cechComplex_d_hom (F : OModulePresheaf π) (K : V.OrderedAffineCover) (i : ℕ) :
    ((cx F K).d i (i + 1)).hom = F.d K i := by
  simp [cx]

theorem cechComplex_d_zero_zero_hom (F : OModulePresheaf π) (K : V.OrderedAffineCover) :
    ((cx F K).d 0 0).hom = 0 := by
  have : (cx F K).d 0 0 = 0 := (cx F K).shape 0 0 (by simp)
  rw [this]
  rfl

variable [IsSeparated π]

noncomputable def cxMap {F G : OModulePresheaf π} (φ : AffHom F G) (K : V.OrderedAffineCover) :
    cx F K ⟶ cx G K :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (φ.cochainMap K i)) (fun i => ModuleCat.hom_ext (by
    simp only [ModuleCat.hom_comp, cechComplex_d_hom]
    exact (φ.cochainMap_comp_d K i).symm))

theorem cxMap_f_hom {F G : OModulePresheaf π} (φ : AffHom F G) (K : V.OrderedAffineCover) (i : ℕ) :
    ((cxMap φ K).f i).hom = φ.cochainMap K i := rfl

variable {F₁ F₂ F₃ : OModulePresheaf π} (S : AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover)

omit [IsSeparated π] in
theorem proj_inc_apply (U : V.affineOpens) (x : F₁.obj U.1) : S.proj.app U (S.inc.app U x) = 0 :=
  LinearMap.mem_ker.mp ((S.exact U) ▸ LinearMap.mem_range_self (S.inc.app U) x)

theorem cochainMap_injective (i : ℕ) : Function.Injective (S.inc.cochainMap K i) :=
  fun _ _ h => funext fun s => S.injective (K.affineInter π s) (congrFun h s)

theorem cochainMap_surjective (i : ℕ) : Function.Surjective (S.proj.cochainMap K i) := fun y =>
  ⟨fun s => (S.surjective (K.affineInter π s) (y s)).choose,
    funext fun s => (S.surjective (K.affineInter π s) (y s)).choose_spec⟩

theorem cochainMap_exact (i : ℕ) : Function.Exact (S.inc.cochainMap K i) (S.proj.cochainMap K i) := by
  intro y
  constructor
  · intro hy
    have hs : ∀ s : K.Idx i, y s ∈ LinearMap.range (S.inc.app (K.affineInter π s)) := fun s => by
      rw [S.exact]
      exact LinearMap.mem_ker.mpr (congrFun hy s)
    exact ⟨fun s => (hs s).choose, funext fun s => (hs s).choose_spec⟩
  · rintro ⟨x, rfl⟩
    exact funext fun s => proj_inc_apply S (K.affineInter π s) (x s)

noncomputable def T : ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk (cxMap S.inc K) (cxMap S.proj K) (by
    ext i : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => ?_)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, ModuleCat.hom_comp, ModuleCat.hom_zero,
      cxMap_f_hom, LinearMap.comp_apply, LinearMap.zero_apply]
    exact proj_inc_apply S (K.affineInter π s) (x s))

theorem T_shortExact : (T S K).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  exact ModuleCat.shortComplex_shortExact _ (cochainMap_exact S K i) (cochainMap_injective S K i)
    (cochainMap_surjective S K i)

section Ident

omit [IsSeparated π]

theorem quotEquiv_aux {M N P : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] (f f' : M →ₗ[k] N) (g g' : N →ₗ[k] P) (hf : f' = f) (hg : g' = g)
    (h' : ∀ x, g' (f' x) = 0) :
    Nonempty ((LinearMap.ker g' ⧸ LinearMap.range (f'.codRestrict (LinearMap.ker g') h')) ≃ₗ[k]
      (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype)) := by
  subst hf hg
  exact ⟨Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _)⟩

theorem quotEquiv_aux₀ {M N P : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P] (f' : M →ₗ[k] N) (g g' : N →ₗ[k] P) (hf : f' = 0) (hg : g' = g)
    (h' : ∀ x, g' (f' x) = 0) :
    Nonempty ((LinearMap.ker g' ⧸ LinearMap.range (f'.codRestrict (LinearMap.ker g') h')) ≃ₗ[k]
      LinearMap.ker g) := by
  subst hf hg
  refine ⟨Submodule.quotEquivOfEqBot _ ?_⟩
  rw [LinearMap.range_eq_bot]
  ext x
  rfl

variable (F : OModulePresheaf π)

theorem nonempty_homology_equiv_HSucc (i : ℕ) : Nonempty (((cx F K).homology (i + 1)) ≃ₗ[k] F.HSucc K i) := by
  let e₁ := ((cx F K).homologyIsoSc' i (i + 1) (i + 2) (CochainComplex.prev_nat_succ i)
    (CochainComplex.next ℕ (i + 1))).toLinearEquiv
  let e₂ := ((cx F K).sc' i (i + 1) (i + 2)).moduleCatHomologyIso.toLinearEquiv
  obtain ⟨e₃⟩ := quotEquiv_aux (F.d K i) ((cx F K).d i (i + 1)).hom (F.d K (i + 1))
    ((cx F K).d (i + 1) (i + 2)).hom (cechComplex_d_hom F K i) (cechComplex_d_hom F K (i + 1))
    ((cx F K).sc' i (i + 1) (i + 2)).moduleCat_zero_apply
  exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ e₃⟩

theorem nonempty_equiv_H0 : Nonempty (((cx F K).homology 0) ≃ₗ[k] F.H0 K) := by
  let e₁ := ((cx F K).homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero
    (CochainComplex.next ℕ 0)).toLinearEquiv
  let e₂ := ((cx F K).sc' 0 0 1).moduleCatHomologyIso.toLinearEquiv
  obtain ⟨e₃⟩ := quotEquiv_aux₀ ((cx F K).d 0 0).hom (F.d K 0)
    ((cx F K).d 0 1).hom (cechComplex_d_zero_zero_hom F K) (cechComplex_d_hom F K 0)
    ((cx F K).sc' 0 0 1).moduleCat_zero_apply
  exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ e₃⟩

theorem finrank_homology_eq (i : ℕ) : Module.finrank k ((cx F K).homology i) = F.cechFinrank K i := by
  cases i with
  | zero => obtain ⟨e⟩ := nonempty_equiv_H0 K F; exact e.finrank_eq
  | succ i => obtain ⟨e⟩ := nonempty_homology_equiv_HSucc K F i; exact e.finrank_eq

theorem finite_homology (h : F.CechFinite K) (i : ℕ) : Module.Finite k ((cx F K).homology i) := by
  cases i with
  | zero => obtain ⟨e⟩ := nonempty_equiv_H0 K F; haveI := h.1; exact Module.Finite.equiv e.symm
  | succ i => obtain ⟨e⟩ := nonempty_homology_equiv_HSucc K F i; haveI := h.2 i; exact Module.Finite.equiv e.symm

theorem subsingleton_homology_card_succ :
    Subsingleton ((cx F K).homology (Fintype.card K.ι + 1)) := by
  obtain ⟨e⟩ := nonempty_homology_equiv_HSucc K F (Fintype.card K.ι)
  haveI := (F.subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le K).2.2.1 (Fintype.card K.ι)
    (Nat.le_succ _)
  exact e.toEquiv.subsingleton

end Ident

theorem injective_homologyMap_zero : Function.Injective (HomologicalComplex.homologyMap (T S K).f 0) := by
  haveI : Mono ((T S K).f.f 0) := (ModuleCat.mono_iff_injective _).mpr (cochainMap_injective S K 0)
  haveI := HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (T S K).f 0
    (fun i (h : i + 1 = 0) => by omega)
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

include S in
theorem main (h₁ : F₁.CechFinite K) (h₂ : F₂.CechFinite K) (h₃ : F₃.CechFinite K) :
    F₂.eulerChar K = F₁.eulerChar K + F₃.eulerChar K := by
  have hT := T_shortExact S K
  set N := Fintype.card K.ι + 1 with hN

  let A : ℕ → Type u := fun i => (cx F₁ K).homology i
  let B : ℕ → Type u := fun i => (cx F₂ K).homology i
  let C : ℕ → Type u := fun i => (cx F₃ K).homology i
  haveI hA : ∀ i, Module.Finite k (A i) := finite_homology K F₁ h₁
  haveI hB : ∀ i, Module.Finite k (B i) := finite_homology K F₂ h₂
  haveI hC : ∀ i, Module.Finite k (C i) := finite_homology K F₃ h₃
  let f : ∀ i, A i →ₗ[k] B i := fun i => (HomologicalComplex.homologyMap (T S K).f i).hom
  let g : ∀ i, B i →ₗ[k] C i := fun i => (HomologicalComplex.homologyMap (T S K).g i).hom
  let δ : ∀ i, C i →ₗ[k] A (i + 1) := fun i => (hT.δ i (i + 1) rfl).hom
  have hfg : ∀ i, Function.Exact (f i) (g i) := fun i =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hT.homology_exact₂ i)
  have hgδ : ∀ i, Function.Exact (g i) (δ i) := fun i =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hT.homology_exact₃ i (i + 1) rfl)
  have hδf : ∀ i, Function.Exact (δ i) (f (i + 1)) := fun i =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hT.homology_exact₁ i (i + 1) rfl)
  have hf0 : Function.Injective (f 0) := injective_homologyMap_zero S K
  haveI hAN : Subsingleton (A N) := subsingleton_homology_card_succ K F₁
  have key := LinearMap.sum_neg_one_pow_mul_finrank_eq_zero_of_exact A B C f g δ hf0 hfg hgδ hδf N hAN

  have key' : ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i *
      ((F₁.cechFinrank K i : ℤ) - F₂.cechFinrank K i + F₃.cechFinrank K i) = 0 := by
    rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← finrank_homology_eq K F₁ i, ← finrank_homology_eq K F₂ i, ← finrank_homology_eq K F₃ i]
  have hle : Fintype.card K.ι ≤ N := Nat.le_succ _
  rw [((F₁.subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le K).2.2.2 inferInstance).2 N hle,
    ((F₂.subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le K).2.2.2 inferInstance).2 N hle,
    ((F₃.subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le K).2.2.2 inferInstance).2 N hle]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key'
  linarith

end EulerCharAdditivity

theorem solution
    {k : Type u} [Field k] {V : Scheme.{u}} {π : V ⟶ Spec (.of k)} [IsSeparated π]
    {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover)
    (h₁ : F₁.CechFinite K) (h₂ : F₂.CechFinite K) (h₃ : F₃.CechFinite K) :
    F₂.eulerChar K = F₁.eulerChar K + F₃.eulerChar K :=
  EulerCharAdditivity.main S K h₁ h₂ h₃
end S_AlgebraicGeometry_OModulePresheaf_eulerChar_eq_add_of_affSES
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.eulerChar_eq_add_of_affSES
    {k : Type u} [Field k] {V : Scheme.{u}} {π : V ⟶ Spec (.of k)} [IsSeparated π]
    {F₁ F₂ F₃ : OModulePresheaf π} (S : OModulePresheaf.AffSES F₁ F₂ F₃) (K : V.OrderedAffineCover)
    (h₁ : F₁.CechFinite K) (h₂ : F₂.CechFinite K) (h₃ : F₃.CechFinite K) :
    F₂.eulerChar K = F₁.eulerChar K + F₃.eulerChar K := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_eq_add_of_affSES.solution
end
