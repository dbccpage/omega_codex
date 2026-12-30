import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.KoszulSigns

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.TensorInducedFreeResolution

open Finsupp

theorem finsupp_linearMap_ext_single_one {α : Type} {M : Type} [AddCommGroup M] [Module ℤ M] {f g : (α →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ a, f (single a 1) = g (single a 1)) : f = g :=
  Finsupp.lhom_ext' fun a => LinearMap.ext_ring (h a)

theorem linearMap_apply_eq_of_single_one {α : Type} {M : Type} [AddCommGroup M] [Module ℤ M]
    {f g : (α →₀ ℤ) →ₗ[ℤ] M} (h : ∀ a, f (single a 1) = g (single a 1)) (c : α →₀ ℤ) :
    f c = g c := by
  rw [finsupp_linearMap_ext_single_one h]

noncomputable def onB {α : Type} {M : Type} [AddCommGroup M] [Module ℤ M] (v : α → M) :
    (α →₀ ℤ) →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ v

theorem extendOnBasis_single {α : Type} {M : Type} [AddCommGroup M] [inst : Module ℤ M] (v : α → M) (a : α) :
    onB v (single a 1) = v a := by
  rw [onB, linearCombination_single]
  exact @one_smul ℤ M _ inst.toMulAction (v a)

noncomputable def degreeSign {Y : Type} (deg : Y → ℕ) : (Y →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ) :=
  onB fun y => ((-1 : ℤ) ^ deg y) • single y 1

structure Cx (Y : Type) where
  deg : Y → ℕ
  d : (Y →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)
  h : (Y →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)
  e : (Y →₀ ℤ) →ₗ[ℤ] ℤ
  u : Y →₀ ℤ
  dd : ∀ c, d (d c) = 0
  ed : ∀ c, e (d c) = 0
  eu : e u = 1
  du : d u = 0
  homotopy : ∀ c, d (h c) + h (d c) + e c • u = c
  jd : ∀ c, d (degreeSign deg c) = -degreeSign deg (d c)
  jh : ∀ c, h (degreeSign deg c) = -degreeSign deg (h c)
  ju : degreeSign deg u = u
  ej : ∀ c, e (degreeSign deg c) = e c
  d_deg : ∀ y z, z ∈ (d (single y 1)).support → deg z + 1 = deg y
  e_deg : ∀ y, deg y ≠ 0 → e (single y 1) = 0

variable {Y : Type} (C : Cx Y)

abbrev TM (Y : Type) (k : ℕ) : Type := (Fin k → Y) →₀ ℤ

theorem jj (c : Y →₀ ℤ) : degreeSign C.deg (degreeSign C.deg c) = c := by
  have h : (degreeSign C.deg) ∘ₗ (degreeSign C.deg) = LinearMap.id := finsupp_linearMap_ext_single_one fun y => by
    simp only [LinearMap.comp_apply, degreeSign, extendOnBasis_single, map_smul, LinearMap.id_apply, smul_smul,
      neg_one_pow_mul_self₂, one_smul]
  exact LinearMap.congr_fun h c

noncomputable def tens {k : ℕ} : (Y →₀ ℤ) →ₗ[ℤ] TM Y k →ₗ[ℤ] TM Y (k + 1) :=
  onB fun y => Finsupp.lmapDomain ℤ ℤ (Fin.cons (α := fun _ => Y) y)

theorem tens_single {k : ℕ} (y : Y) (m : TM Y k) :
    tens (single y 1) m = mapDomain (Fin.cons (α := fun _ => Y) y) m := by
  simp [tens, extendOnBasis_single]

theorem tens_single_right {k : ℕ} (c : Y →₀ ℤ) (f : Fin k → Y) :
    tens c (single f 1) = mapDomain (fun y => Fin.cons (α := fun _ => Y) y f) c := by
  have h : (tens (Y := Y)).flip (single f 1) =
      Finsupp.lmapDomain ℤ ℤ (fun y => Fin.cons (α := fun _ => Y) y f) := finsupp_linearMap_ext_single_one fun y => by
    simp [tens_single]
  exact LinearMap.congr_fun h c

noncomputable def dk (k : ℕ) : TM Y k →ₗ[ℤ] TM Y k :=
  onB fun f => ∑ q, positionSign (C.deg ∘ f) q • mapDomain (Function.update f q) (C.d (single (f q) 1))

theorem tensorPowD_tens {k : ℕ} (c : Y →₀ ℤ) (m : TM Y k) :
    dk C (k + 1) (tens c m) = tens (C.d c) m + tens (degreeSign C.deg c) (dk C k m) := by
  have h : (tens (Y := Y) (k := k)).compr₂ (dk C (k + 1)) =
      tens.comp C.d + (tens.comp (degreeSign C.deg)).compl₂ (dk C k) := by
    refine finsupp_linearMap_ext_single_one fun y => finsupp_linearMap_ext_single_one fun f => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.compl₂_apply]
    rw [tens_single, mapDomain_single, tens_single_right]
    simp only [dk, extendOnBasis_single, Fin.sum_univ_succ, degreeSign, map_smul, LinearMap.smul_apply]
    congr 1
    · have e0 : positionSign (C.deg ∘ Fin.cons (α := fun _ => Y) y f) 0 = 1 := by simp [positionSign]
      have e1 : Function.update (Fin.cons (α := fun _ => Y) y f) 0 =
          fun z => Fin.cons (α := fun _ => Y) z f := funext fun z => Fin.update_cons_zero _ _ _
      rw [e0, one_smul, e1, Fin.cons_zero]
    · rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have e0 : positionSign (C.deg ∘ Fin.cons (α := fun _ => Y) y f) q.succ =
          (-1) ^ C.deg y * positionSign (C.deg ∘ f) q := by
        simp [positionSign, Fin.prod_univ_succ]
      have e1 : Function.update (Fin.cons (α := fun _ => Y) y f) q.succ =
          Fin.cons (α := fun _ => Y) y ∘ Function.update f q :=
        funext fun z => (Fin.cons_update _ _ _ _).symm
      rw [e0, e1, Fin.cons_succ, mapDomain_comp, map_smul, tens_single, smul_smul]
  exact LinearMap.congr_fun (LinearMap.congr_fun h c) m

noncomputable def ek (k : ℕ) : TM Y k →ₗ[ℤ] ℤ :=
  onB fun f => ∏ q, C.e (single (f q) 1)

theorem tensorPowAug_tens {k : ℕ} (c : Y →₀ ℤ) (m : TM Y k) :
    ek C (k + 1) (tens c m) = C.e c * ek C k m := by
  have h : (tens (Y := Y) (k := k)).compr₂ (ek C (k + 1)) =
      ((LinearMap.mul ℤ ℤ).comp C.e).compl₂ (ek C k) := by
    refine finsupp_linearMap_ext_single_one fun y => finsupp_linearMap_ext_single_one fun f => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
      LinearMap.mul_apply']
    rw [tens_single, mapDomain_single]
    simp [ek, extendOnBasis_single, Fin.prod_univ_succ]
  exact LinearMap.congr_fun (LinearMap.congr_fun h c) m

noncomputable def uk : ∀ k, TM Y k
  | 0 => single (fun i => i.elim0) 1
  | k + 1 => tens C.u (uk k)

theorem tensorPowAug_unit : ∀ k, ek C k (uk C k) = 1
  | 0 => by simp [uk, ek, extendOnBasis_single]
  | k + 1 => by rw [uk, tensorPowAug_tens, C.eu, tensorPowAug_unit k, one_mul]

noncomputable def hk : ∀ k, TM Y k →ₗ[ℤ] TM Y k
  | 0 => 0
  | k + 1 => onB fun f => tens (C.h (single (f 0) 1)) (single (Fin.tail f) 1) +
      C.e (single (f 0) 1) • tens C.u (hk k (single (Fin.tail f) 1))

theorem tensorPowHomotopy_tens {k : ℕ} (c : Y →₀ ℤ) (m : TM Y k) :
    hk C (k + 1) (tens c m) = tens (C.h c) m + C.e c • tens C.u (hk C k m) := by
  have h : (tens (Y := Y) (k := k)).compr₂ (hk C (k + 1)) =
      tens.comp C.h + C.e.smulRight ((tens C.u).comp (hk C k)) := by
    refine finsupp_linearMap_ext_single_one fun y => finsupp_linearMap_ext_single_one fun f => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, LinearMap.smul_apply]
    rw [tens_single, mapDomain_single]
    simp [hk, extendOnBasis_single]
  exact LinearMap.congr_fun (LinearMap.congr_fun h c) m

theorem tens_ext {k : ℕ} {M : Type} [AddCommGroup M] [Module ℤ M]
    {f g : TM Y (k + 1) →ₗ[ℤ] M}
    (h : ∀ y (m : TM Y k), f (tens (single y 1) m) = g (tens (single y 1) m)) : f = g :=
  finsupp_linearMap_ext_single_one fun p => by
    have e : tens (single (p 0) 1) (single (Fin.tail p) 1) = single p (1 : ℤ) := by
      rw [tens_single, mapDomain_single, Fin.cons_self_tail]
    simpa [e] using h (p 0) (single (Fin.tail p) 1)

theorem tensorPowD_tensorPowD : ∀ (k : ℕ) (m : TM Y k), dk C k (dk C k m) = 0
  | 0, m => by
    have : dk C 0 = 0 := finsupp_linearMap_ext_single_one fun f => by simp [dk, extendOnBasis_single]
    simp [this]
  | k + 1, m => by
    have h : dk C (k + 1) ∘ₗ dk C (k + 1) = 0 := tens_ext fun y m => by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, tensorPowD_tens, map_add, tensorPowD_tensorPowD k, map_zero,
        C.dd, C.jd, map_neg, LinearMap.neg_apply, jj]
      abel
    exact LinearMap.congr_fun h m

theorem tensorPowAug_tensorPowD : ∀ (k : ℕ) (m : TM Y k), ek C k (dk C k m) = 0
  | 0, m => by
    have : dk C 0 = 0 := finsupp_linearMap_ext_single_one fun f => by simp [dk, extendOnBasis_single]
    simp [this]
  | k + 1, m => by
    have h : ek C (k + 1) ∘ₗ dk C (k + 1) = 0 := tens_ext fun y m => by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, tensorPowD_tens, map_add, tensorPowAug_tens, tensorPowAug_tensorPowD k,
        C.ed]
      simp
    exact LinearMap.congr_fun h m

theorem tensorPowD_unit : ∀ k, dk C k (uk C k) = 0
  | 0 => by simp [dk, uk, extendOnBasis_single]
  | k + 1 => by rw [uk, tensorPowD_tens, C.du, C.ju, tensorPowD_unit k]; simp

theorem tensorPowHomotopy_contraction : ∀ (k : ℕ) (m : TM Y k),
    dk C k (hk C k m) + hk C k (dk C k m) + ek C k m • uk C k = m
  | 0, m => by
    have h : (ek C 0).smulRight (uk C 0) = LinearMap.id := finsupp_linearMap_ext_single_one fun f => by
      simp [ek, uk, extendOnBasis_single, Subsingleton.elim f (fun i => i.elim0)]
    have h1 : dk C 0 = 0 := finsupp_linearMap_ext_single_one fun f => by simp [dk, extendOnBasis_single]
    have h2 := LinearMap.congr_fun h m
    simpa [h1, hk] using h2
  | k + 1, m => by
    have h : dk C (k + 1) ∘ₗ hk C (k + 1) + hk C (k + 1) ∘ₗ dk C (k + 1) +
        (ek C (k + 1)).smulRight (uk C (k + 1)) = LinearMap.id := tens_ext fun y m => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
        LinearMap.id_apply, tensorPowHomotopy_tens, tensorPowD_tens, map_add, map_smul, C.du, C.ju, tensorPowAug_tens, uk,
        C.jh, C.ej, C.ed, map_zero, LinearMap.zero_apply, LinearMap.neg_apply, map_neg]
      conv_rhs => rw [← C.homotopy (single y 1)]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      conv_rhs => arg 2; rw [← tensorPowHomotopy_contraction k m]
      simp only [map_add, map_smul, smul_add, mul_smul, zero_smul, zero_add]
      try abel
    exact LinearMap.congr_fun h m

end ArtinAllFieldsLemmas.TensorInducedFreeResolution
