import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalTangentVectors
open scoped QuadraticAlgebra
open ArtinSoluble ArtinSoluble.CA IsLocalRing

abbrev Q {B : Type} [CommRing B] (T : B) : Type := QuadraticAlgebra B 0 T

variable {B : Type} [CommRing B] {T : B}

def reH (T : B) : Q T →+* B where
  toFun x := x.re
  map_one' := rfl
  map_mul' x y := by simp
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem reHom_apply (x : Q T) : reH T x = x.re := rfl

def mapQ {B' : Type} [CommRing B'] (φ : B' →+* B) (T' : B') : Q T' →+* Q (φ T') where
  toFun x := ⟨φ x.re, φ x.im⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem isUnit_iff [IsLocalRing B] (hT : T ∈ maximalIdeal B) (x : Q T) : IsUnit x ↔ IsUnit x.re := by
  refine ⟨fun h => h.map (reH T), fun h => ?_⟩
  have h' : IsUnit (x.re + T * x.im) := by
    by_contra n
    have := sub_mem (H := maximalIdeal B) ((mem_maximalIdeal _).2 n) (Ideal.mul_mem_right x.im _ hT)
    rw [add_sub_cancel_right] at this
    exact this h
  obtain ⟨a, ha⟩ := h.exists_right_inv
  obtain ⟨c, hc⟩ := h'.exists_right_inv
  refine .of_mul_eq_one (a := x) ⟨a, -(x.im * a * c)⟩ ?_
  ext
  · simpa using ha
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
    linear_combination (-(x.im * a)) * hc

theorem isLocalHom_reHom [IsLocalRing B] (hT : T ∈ maximalIdeal B) : IsLocalHom (reH T) :=
  ⟨fun x h => (isUnit_iff hT x).2 h⟩

def box (T : B) (I : Ideal B) : Ideal (Q T) where
  carrier := {x | x.re ∈ I ∧ x.im ∈ I}
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2 b.2⟩
  smul_mem' c x h := by
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · simpa using I.mul_mem_left c.re h1
    · simpa using add_mem (add_mem (I.mul_mem_left c.re h2) (I.mul_mem_left c.im h1)) (I.mul_mem_left (T * c.im) h2)

theorem box_eq (I : Ideal B) : box T I = I.map (algebraMap B (Q T)) := by
  refine le_antisymm (fun x h => ?_) (Ideal.map_le_iff_le_comap.2 fun a h => ⟨?_, ?_⟩)
  · rw [show x = algebraMap B (Q T) x.re + algebraMap B (Q T) x.im * ⟨0, 1⟩ by ext <;> simp [QuadraticAlgebra.algebraMap_eq]]
    exact add_mem (Ideal.mem_map_of_mem _ h.1) (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h.2))
  · simpa [QuadraticAlgebra.algebraMap_eq] using h
  · simp [QuadraticAlgebra.algebraMap_eq]

variable [IsCNL B]

theorem isLocalRing (hT : T ∈ maximalIdeal B) : IsLocalRing (Q T) :=
  have := isLocalHom_reHom hT
  (reH T).domain_isLocalRing

theorem sq_le [IsLocalRing (Q T)] (hT : T ∈ maximalIdeal B) : maximalIdeal (Q T) ^ 2 ≤ box T (maximalIdeal B) := by
  rw [pow_two, Ideal.mul_le]
  intro x hx y hy
  replace hx : x.re ∈ maximalIdeal B := fun u => hx ((isUnit_iff hT x).2 u)
  replace hy : y.re ∈ maximalIdeal B := fun u => hy ((isUnit_iff hT y).2 u)
  refine ⟨?_, ?_⟩
  · simpa using Ideal.mul_mem_right y.re _ hx
  · simpa using add_mem (add_mem (Ideal.mul_mem_right y.im _ hx) (Ideal.mul_mem_left _ x.im hy))
      (Ideal.mul_mem_right y.im _ (Ideal.mul_mem_right x.im _ hT))

theorem quadraticRing_isCompleteNoetherianLocal (hT : T ∈ maximalIdeal B) : IsCNL (Q T) := by
  have := isLocalRing hT
  have := IsNoetherianRing.of_finite B (Q T)
  have : IsAdicComplete ((maximalIdeal B).map (algebraMap B (Q T))) (Q T) :=
    (IsAdicComplete.map_algebraMap_iff _ _).2 (isAdicComplete_of_finite _)
  have le : (maximalIdeal B).map (algebraMap B (Q T)) ≤ maximalIdeal _ := by
    rw [← box_eq]; exact fun x h u => h.1 ((isUnit_iff hT x).1 u)
  have : IsAdicComplete (maximalIdeal (Q T)) (Q T) :=
    isAdicComplete_of_pow_le (a := 1) (b := 2) (by rwa [pow_one]) (box_eq (T := T) _ ▸ sq_le hT)
  exact {}

theorem isCont_im [IsLocalRing (Q T)] (hT : T ∈ maximalIdeal B) {X : Type} [TopologicalSpace X] {h : X → Q T}
    (a : IsCont (Q T) h) : IsCont B fun x => (h x).im := by
  refine isCont_self_iff.2 fun n t => ?_
  filter_upwards [isCont_self_iff.1 a (2 * n) t] with s hs
  have : h s - h t ∈ box T (maximalIdeal B ^ n) := by
    rw [box_eq, Ideal.map_pow, ← box_eq]
    exact Ideal.pow_right_mono (sq_le hT) n (pow_mul (maximalIdeal (Q T)) 2 n ▸ hs)
  simpa using this.2

theorem isCont_mk [IsLocalRing (Q T)] (hT : T ∈ maximalIdeal B) {X : Type} [TopologicalSpace X] {a b : X → B}
    (ha : IsCont B a) (hb : IsCont B b) : IsCont (Q T) fun x => (⟨a x, b x⟩ : Q T) := by
  have : IsLocalHom (algebraMap B (Q T)) :=
    ⟨fun r u => by simpa [QuadraticAlgebra.algebraMap_eq] using (isUnit_iff hT _).1 u⟩
  exact ((ha.localHom (algebraMap B (Q T))).add ((hb.localHom (algebraMap B (Q T))).mul (.const (⟨0, 1⟩ : Q T)))).congr
    fun x => by ext <;> simp [QuadraticAlgebra.algebraMap_eq]

end ArtinAllFieldsProofs.DiagonalTangentVectors
