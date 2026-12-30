import Gln.GaussianModel.ArthurParameters.Ramified.Soergel.Main
import Gln.GaussianModel.ArthurParameters.Satake.Stalk

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Soergel LaurentPolynomial
variable {ι R A M M' : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] (s t : C.Node) (y w : C.AffWeyl) (u : List C.Node) {c : List C.Node →₀ ℤ}

theorem right_cases : (y • s.aff).Pos ∧ rise s y⁻¹ = 1 ∧ (y * s.refl).length = y.length + 1 ∨
    ¬(y • s.aff).Pos ∧ rise s y⁻¹ = -1 ∧ (y * s.refl).length + 1 = y.length :=
  (em _).imp (fun p => ⟨p, by simp [rise, p], AffWeyl.length_up p⟩) fun p => ⟨p, by simp [rise, p], AffWeyl.length_down p⟩

theorem left_cases : (y⁻¹ • s.aff).Pos ∧ rise s y = 1 ∧ (s.refl * y).length = y.length + 1 ∨
    ¬(y⁻¹ • s.aff).Pos ∧ rise s y = -1 ∧ (s.refl * y).length + 1 = y.length := by
  rw [← (s.refl * y).length_inv, mul_inv_rev]; simpa using right_cases s y⁻¹

def comb {J : Type} (B : J → A) : (List J →₀ ℤ) →ₗ[ℤ] A := Finsupp.linearCombination ℤ fun u => (u.map B).prod

def rev {J : Type} : (List J →₀ ℤ) →ₗ[ℤ] List J →₀ ℤ := Finsupp.lmapDomain ℤ ℤ List.reverse

@[simp] theorem comb_single {J : Type} (B : J → A) (u n) : comb B (.single u n) = n • (u.map B).prod := Finsupp.linearCombination_single ..

@[simp] theorem rev_single {J : Type} (u : List J) (n) : rev (.single u n) = .single u.reverse n := Finsupp.mapDomain_single

@[simp] theorem rev_rev {J : Type} (c : List J →₀ ℤ) : rev (rev c) = c := by induction c using Finsupp.induction_linear <;> simp_all

theorem map_word {J : Type} {B : J → Module.End R M} {B' : J → Module.End R M'} (F : M →ₗ[R] M') (h : ∀ s x, F (B s x) = B' s (F x)) (u : List J) (x) :
    F ((u.map B).prod x) = (u.map B').prod (F x) := by induction u <;> simp [*]

theorem map_comb {J : Type} {B : J → Module.End R M} {B' : J → Module.End R M'} (F : M →ₗ[R] M') (h : ∀ s x, F (B s x) = B' s (F x)) (c x) :
    F (comb B c x) = comb B' c (F x) := by induction c using Finsupp.induction_linear <;> simp_all [map_word F h]

structure IsHecke (f : ℤ[T;T⁻¹] →+* R) (B : C.Node → A) (Φ : C.AffWeyl → A) : Prop where
  sq (s : _) : B s * B s = f (T 1 + T (-1)) • B s
  one : Φ 1 = 1
  up {w : C.AffWeyl} {s : C.Node} : (w • s.aff).Pos → Φ (w * s.refl) = Φ w * (B s - f (T 1) • 1)

def expand (f : ℤ[T;T⁻¹] →+* R) (Φ : C.AffWeyl → A) : Hecke C →ₛₗ[f] A where
  toFun h := h.sum fun y p => f p • Φ y
  map_add' _ _ := Finsupp.sum_add_index' (by simp) (by simp [add_smul])
  map_smul' _ _ := by rw [Finsupp.sum_smul_index (by simp)]; simp [Finsupp.smul_sum, mul_smul]

@[simp] theorem expand_single (f : ℤ[T;T⁻¹] →+* R) (Φ : C.AffWeyl → A) (p) : expand f Φ (.single y p) = f p • Φ y := by simp [expand]

namespace IsHecke
variable {f : ℤ[T;T⁻¹] →+* R} {B : C.Node → A} {Φ : C.AffWeyl → A} (h : IsHecke f B Φ)
include h

theorem inverse : (B s - f (T 1) • 1) * (B s - f (T (-1)) • 1) = 1 ∧ (B s - f (T (-1)) • 1) * (B s - f (T 1) • 1) = 1 := by
  have : f (T 1) * f (T (-1)) = 1 := by rw [← map_mul, ← T_add]; exact map_one f
  simp [mul_sub, sub_mul, h.sq, add_smul, smul_sub, smul_smul, this, mul_comm (f (T (-1)))]

variable {s y} in
theorem left (p : y.length < (s.refl * y).length) : Φ (s.refl * y) = (B s - f (T 1) • 1) * Φ y := by
  induction y using AffWeyl.induction with
  | one => simpa [h.one] using h.up (w := 1) (s := s) (by simp)
  | step y t k ih =>
    have := AffWeyl.length_up k
    have := left_cases s y
    rw [← mul_assoc] at p ⊢
    obtain ⟨l, e⟩ := (right_cases t (s.refl * y)).resolve_right (by omega)
    rw [h.up l, h.up k, ih (by omega), mul_assoc]

theorem expand_mulC (x) : expand f Φ (mulC s x) = B s * expand f Φ x := by
  refine x.induction_linear (by simp) (by simp +contextual [mul_add]) fun y p => ?_
  simp only [mulC, Finsupp.linearCombination_single, map_smulₛₗ, map_add, expand_single, mul_smul_comm]
  congr 1
  obtain ⟨-, e, l⟩ | ⟨-, e, l⟩ := left_cases s y
  · simp [e, h.left (s := s) (y := y) (by omega), sub_mul]
  have := congr((B s - f (T (-1)) • 1) * $(h.left (s := s) (y := s.refl * y) (by simp; omega)))
  rw [← mul_assoc (B s - _), (h.inverse s).2, one_mul] at this
  simp [e, ← this, sub_mul]

theorem comb_eq (c) : comb B c = expand f Φ (classOf c) := by
  have (u : List C.Node) : expand f Φ (kazhdanLusztigWordProduct u) = (u.map B).prod := by induction u <;> simp [kazhdanLusztigWordProduct, h.one, h.expand_mulC, *]
  induction c using Finsupp.induction_linear <;> simp_all [classOf]

theorem bar : ∃ Φ', IsHecke (f.comp (invert (R := ℤ)).toRingHom) B Φ' := by
  let U (s) : Aˣ := ⟨_, _, (h.inverse s).1, (h.inverse s).2⟩
  have unit (w) : IsUnit (Φ w) := AffWeyl.induction (by simp [h.one]) (fun _ s p k => h.up p ▸ k.mul (U s).isUnit) w
  choose V e using unit
  refine ⟨fun w => ↑(V w⁻¹)⁻¹, fun s => by simp [h.sq, add_comm], by simp [show V 1 = 1 from Units.ext ((e _).trans h.one)], fun {w s} p => ?_⟩
  rw [show V (w * s.refl)⁻¹ = U s * V w⁻¹ from Units.ext (by
    simpa [e, U] using h.left (s := s) (y := w⁻¹) (by have := left_cases s w⁻¹; simp_all))]
  simp [U]

theorem sign : ∃ Φ', IsHecke f (fun s => f (T 1 + T (-1)) • 1 - B s) Φ' := by
  obtain ⟨Φ', k⟩ := h.bar
  refine ⟨fun w => (-1 : R) ^ w.length • Φ' w, fun s => by simp [-map_add, mul_sub, sub_mul, h.sq], by simp [k.one], fun p => ?_⟩
  simp [k.up p, AffWeyl.length_up p, pow_succ, mul_sub]; module

end IsHecke

def onLeft : Module.End ℤ[T;T⁻¹] (C.AffWeyl → ℤ[T;T⁻¹]) := .pi fun y => .proj (s.refl * y) + (T (rise s y) : ℤ[T;T⁻¹]) • .proj y

def onRight : Module.End ℤ[T;T⁻¹] (C.AffWeyl → ℤ[T;T⁻¹]) := .pi fun y => .proj (y * s.refl) + (T (rise s y⁻¹) : ℤ[T;T⁻¹]) • .proj y

theorem onLeft_apply (f) : onLeft s f y = f (s.refl * y) + T (rise s y) * f y := rfl

theorem onRight_apply (f) : onRight s f y = f (y * s.refl) + T (rise s y⁻¹) * f y := rfl

theorem onLeft_onRight (f) : onLeft s (onRight t f) = onRight t (onLeft s f) := funext fun y => by
  have l (y) : rise s y = (s.refl * y).length - y.length := by have := left_cases s y; omega
  have r (y) : rise t y⁻¹ = (y * t.refl).length - y.length := by have := right_cases t y; omega
  simp only [onLeft_apply, onRight_apply]
  by_cases e : y * t.refl = s.refl * y
  · simp only [r, l, mul_assoc, e]
  have : rise t (s.refl * y)⁻¹ = rise t y⁻¹ := by
    have a := @Satake.Half.arrow _ _ _ _ y s t.aff
    have b := @Satake.Half.arrow _ _ _ _ y s (-t.aff)
    simp only [rise, inv_inv]
    by_cases p : (y • t.aff).Pos <;> simp [e, p] at a b <;> simp [*]
  rw [this, show rise s (y * t.refl) = rise s y by rw [r, r, mul_assoc] at this; rw [l, l]; omega, mul_assoc]; ring

theorem exists_regular : ∃ Φ, IsHecke (C := C) (.id _) onRight Φ := by
  have (w : C.AffWeyl) : ∃ X : Module.End ℤ[T;T⁻¹] _, (∀ s f, onLeft s (X f) = X (onLeft s f)) ∧ ∀ f, X f (1 : C.AffWeyl) = f w :=
    AffWeyl.induction ⟨1, by simp⟩ (fun w s p ⟨X, a, b⟩ => ⟨X * (onRight s - (T 1 : ℤ[T;T⁻¹]) • 1), by simp [a, onLeft_onRight],
      by simp [b, onRight_apply, rise, p]⟩) w
  choose X a b using this
  have unique {X Y : Module.End ℤ[T;T⁻¹] _} (a : ∀ s f, onLeft s (X f) = X (onLeft s f)) (b : ∀ s f, onLeft s (Y f) = Y (onLeft s f))
      (e : ∀ f, X f (1 : C.AffWeyl) = Y f 1) : X = Y := LinearMap.ext fun f => funext fun y => by
    obtain ⟨u, rfl⟩ := y.exists_word
    induction u generalizing f with
    | nil => exact e f
    | cons s u ih => have := ih (onLeft s f); rwa [← a, ← b, onLeft_apply, onLeft_apply, ih, add_left_inj] at this
  refine ⟨X, fun s => LinearMap.ext fun f => funext fun y => ?_, unique (a _) (by simp) (b _),
    fun p => unique (a _) (by simp [a, onLeft_onRight]) (by simp [b, onRight_apply, rise, p])⟩
  have : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; rfl
  by_cases p : (y • s.aff).Pos <;> simp [onRight_apply, rise, p, mul_smul, mul_assoc, -T_mul, -mul_T_assoc] <;> linear_combination -f y * this

theorem coe_mulC (h) : ⇑(mulC s h) = onLeft s h := by
  classical
  refine h.induction_linear (by simp) (by simp +contextual) fun y p => funext fun z => ?_
  have : s.refl * y = z ↔ y = s.refl * z := by constructor <;> rintro rfl <;> simp
  simp only [mulC, onLeft_apply, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, this, smul_add]
  congr 1 <;> split_ifs with e <;> simp [*, -T_mul, mul_comm]

theorem kazhdanLusztigWordProduct_snoc : ⇑(kazhdanLusztigWordProduct (u ++ [t])) = onRight t (kazhdanLusztigWordProduct u) := by
  classical
  induction u with
  | nil =>
    ext1 y
    simp only [List.nil_append, kazhdanLusztigWordProduct, coe_mulC, onLeft_apply, onRight_apply, Finsupp.single_apply, eq_comm (a := (1 : C.AffWeyl)), mul_eq_one_comm (a := y)]
    by_cases e : y = 1 <;> simp [e]
  | cons s u ih => simp only [List.cons_append, kazhdanLusztigWordProduct, coe_mulC, ih, onLeft_onRight]

theorem kazhdanLusztigWordProduct_reverse : kazhdanLusztigWordProduct u.reverse y = kazhdanLusztigWordProduct u y⁻¹ := by
  classical
  induction u generalizing y with
  | nil => simp [kazhdanLusztigWordProduct, Finsupp.single_apply, eq_comm]
  | cons s u ih => simp [kazhdanLusztigWordProduct_snoc, onRight_apply, ih, kazhdanLusztigWordProduct, coe_mulC, onLeft_apply]

theorem classOf_rev (c) : classOf (rev c) y = classOf c y⁻¹ := by induction c using Finsupp.induction_linear <;> simp_all [classOf, kazhdanLusztigWordProduct_reverse]

variable {w} in
theorem isKazhdanLusztigElement_rev (h : IsKazhdanLusztigElement c w) : IsKazhdanLusztigElement (rev c) w⁻¹ := by
  classical
  refine ⟨fun u m => ?_, fun y n ne => by simpa using h.lower y⁻¹ n (by simpa [classOf_rev, Finsupp.single_apply, inv_eq_iff_eq_inv] using ne)⟩
  obtain ⟨u, k, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
  simpa using h.parity u k

end ArthurParameters.Ramified
