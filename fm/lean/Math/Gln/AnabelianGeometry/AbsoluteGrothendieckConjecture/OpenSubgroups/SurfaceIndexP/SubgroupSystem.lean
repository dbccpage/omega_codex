import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceIndexP.NormalisedSystem

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology

variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable {U U' : Subgroup F}

def ssA (p : ℕ) [Fact p.Prime] {h : ℕ} (a : Fin (h + 1) → U) : Fin (p * h + 1) → U :=
  Fin.cons (α := fun _ => U) (a 0 ^ p) (fun k => conjByPow (a 0) (blockOfIndex k) (a (placeInBlock k).succ))

def indexPSecondFamily (p : ℕ) [Fact p.Prime] {h : ℕ} (a b : Fin (h + 1) → U) : Fin (p * h + 1) → U :=
  Fin.cons (α := fun _ => U) (b 0) (fun k => conjByPow (a 0) (blockOfIndex k) (b (placeInBlock k).succ))

theorem indexPFirstFamily_zero {h : ℕ} (a : Fin (h + 1) → U) : ssA p a 0 = a 0 ^ p := rfl
theorem indexPSecondFamily_zero {h : ℕ} (a b : Fin (h + 1) → U) : indexPSecondFamily p a b 0 = b 0 := rfl
theorem indexPFirstFamily_succ {h : ℕ} (a : Fin (h + 1) → U) (k : Fin (p * h)) :
    ssA p a k.succ = conjByPow (a 0) (blockOfIndex k) (a (placeInBlock k).succ) := by
  unfold ssA; exact Fin.cons_succ _ _ _
theorem indexPSecondFamily_succ {h : ℕ} (a b : Fin (h + 1) → U) (k : Fin (p * h)) :
    indexPSecondFamily p a b k.succ = conjByPow (a 0) (blockOfIndex k) (b (placeInBlock k).succ) := by
  unfold indexPSecondFamily; exact Fin.cons_succ _ _ _

theorem prod_commutator_conjByPow {h : ℕ} (a b : Fin (h + 1) → U) (n : ℕ) :
    (List.ofFn fun i : Fin h => conjByPow (a 0) n (a i.succ) * conjByPow (a 0) n (b i.succ) *
      (conjByPow (a 0) n (a i.succ))⁻¹ * (conjByPow (a 0) n (b i.succ))⁻¹).prod =
    a 0 ^ n * (List.ofFn fun i : Fin h => a i.succ * b i.succ * (a i.succ)⁻¹ * (b i.succ)⁻¹).prod *
      (a 0 ^ n)⁻¹ := by
  have := map_list_prod (MulAut.conj (a 0 ^ n))
    (List.ofFn fun i : Fin h => a i.succ * b i.succ * (a i.succ)⁻¹ * (b i.succ)⁻¹)
  rw [MulAut.conj_apply] at this
  rw [this, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp only [Function.comp_apply, MulAut.conj_apply, conjByPow]
  group

theorem prod_commutator_indexPFamilies_eq_one {h : ℕ} (a b : Fin (h + 1) → U)
    (h0 : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) :
    (List.ofFn fun k => ssA p a k * indexPSecondFamily p a b k * (ssA p a k)⁻¹ * (indexPSecondFamily p a b k)⁻¹).prod = 1 := by
  set w := (List.ofFn fun i : Fin h => a i.succ * b i.succ * (a i.succ)⁻¹ * (b i.succ)⁻¹).prod
  have h1 : a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * w = 1 := by
    rw [List.ofFn_succ, List.prod_cons] at h0; exact h0
  rw [List.ofFn_succ, List.prod_cons, indexPFirstFamily_zero, indexPSecondFamily_zero]
  have hin : (List.ofFn fun k : Fin (p * h) => ssA p a k.succ * indexPSecondFamily p a b k.succ *
      (ssA p a k.succ)⁻¹ * (indexPSecondFamily p a b k.succ)⁻¹).prod =
      ((List.range p).map fun n => a 0 ^ n * w * (a 0 ^ n)⁻¹).prod := by
    rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn, ← ofFn_range]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    simp only [Function.comp_apply]
    rw [← prod_commutator_conjByPow]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    rw [indexPFirstFamily_succ, indexPSecondFamily_succ, (blockOfIndex_placeInBlock_mk j j.2 i).1, (blockOfIndex_placeInBlock_mk j j.2 i).2]
  rw [hin]
  exact pow_commutator_mul_prod_conj_eq_one (a 0) (b 0) w h1 p

def restrictFirstCoord {P : Type} [Group P] (ch : U →* Multiplicative (ZMod p)) (hle : U' ≤ U)
    (hU' : ∀ x : U, (x : F) ∈ U' ↔ ch x = 1) (T : U →* zmodWreathProduct₂ p P) (hTr : ∀ y, (T y).right = ch y) :
    U' →* P where
  toFun x := (T (Subgroup.inclusion hle x)).left 0
  map_one' := by simp
  map_mul' x y := by
    have hx : ch (Subgroup.inclusion hle x) = 1 := (hU' _).1 (by simp)
    rw [map_mul, map_mul, SemidirectProduct.mul_left, Pi.mul_apply, zmodShiftAut_apply, hTr, hx]
    simp

theorem restrictFirstCoord_apply {P : Type} [Group P] (ch : U →* Multiplicative (ZMod p)) (hle : U' ≤ U)
    (hU' : ∀ x : U, (x : F) ∈ U' ↔ ch x = 1) (T : U →* zmodWreathProduct₂ p P) (hTr : ∀ y, (T y).right = ch y)
    (x : U') : restrictFirstCoord ch hle hU' T hTr x = (T (Subgroup.inclusion hle x)).left 0 := rfl

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
