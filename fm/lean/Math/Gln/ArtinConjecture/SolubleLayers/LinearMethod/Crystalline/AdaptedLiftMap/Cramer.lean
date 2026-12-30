import Gln.ArtinConjecture.SolubleLayers.Algebra.LinearAlgebra.KernelFrame
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Matrix
variable {A C J Y Y₀ κ : Type} [CommRing A] [Field C] [Fintype J] [DecidableEq J] {E : Matrix J Y A} {g : J → Y} {y : Y} {w w' : Y → A}

def cramerResidual (E : Matrix J Y A) (g : J → Y) (w : Y → A) : Y → A :=
  (E.submatrix id g).det • ((E.submatrix id g).det • w - (w ∘ g) ᵥ* ((E.submatrix id g).adjugate * E))

theorem cramerEquation_apply : cramerResidual E g w y = (E.submatrix id g).det ^ 2 * w y +
    ∑ x, -((E.submatrix id g).det * ∑ z, (E.submatrix id g).adjugate x z * E z y) * w (g x) := by
  simp only [cramerResidual, Pi.smul_apply, Pi.sub_apply, vecMul, dotProduct, smul_eq_mul, mul_sub, neg_mul, Finset.sum_neg_distrib, ← mul_apply]
  rw [Finset.mul_sum, sq, mul_assoc, sub_eq_add_neg]
  congr 3; ext; simp only [Function.comp_apply]; ring

theorem cramerEquation_mul (P : Matrix J J A) : cramerResidual (P * E) g w = P.det ^ 2 • cramerResidual E g w := by
  rw [cramerResidual, show (P * E).submatrix id g = P * E.submatrix id g from rfl, adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc _ P,
    adjugate_mul, det_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, vecMul_smul, cramerResidual]
  module

theorem cramerEquation_vecMul (c : J → A) : cramerResidual E g (c ᵥ* E) = 0 := by
  rw [cramerResidual, show (c ᵥ* E) ∘ g = c ᵥ* E.submatrix id g from rfl, vecMul_vecMul, ← Matrix.mul_assoc, mul_adjugate]
  simp [vecMul_smul]

theorem map_cramerEquation (r : A →+* C) : r (cramerResidual E g w y) = cramerResidual (E.map r) g (r ∘ w) y := by
  have a (x z) : r ((E.submatrix id g).adjugate x z) = ((E.map r).submatrix id g).adjugate x z := congrFun₂ (r.map_adjugate _) x z
  have d : r (E.submatrix id g).det = ((E.map r).submatrix id g).det := r.map_det _
  simp only [cramerEquation_apply, map_add, map_mul, map_pow, map_sum, map_neg, a, d]; rfl

theorem cramerEquation_indicator {Q : Set Y} {q : Set J} (h : ∀ x y, E x y ≠ 0 → (x ∈ q ↔ y ∈ Q)) (hy : y ∈ Q) :
    cramerResidual E g (Q.indicator w) y = cramerResidual E g w y := by
  have k (c : J → A) : q.indicator c ᵥ* E = Q.indicator (c ᵥ* E) := by
    ext y
    by_cases m : y ∈ Q
    · rw [Set.indicator_of_mem m]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases e : E x y = 0
      exacts [by simp [e], by rw [Set.indicator_of_mem ((h x y e).2 m)]]
    · rw [Set.indicator_of_notMem m]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases e : E x y = 0
      exacts [by simp [e], by rw [Set.indicator_of_notMem (mt (h x y e).1 m), zero_mul]]
  have a : q.indicator ((w ∘ g) ᵥ* (E.submatrix id g).adjugate) ᵥ* E.submatrix id g = (E.submatrix id g).det • (Q.indicator w ∘ g) := by
    ext x
    refine (congrFun (k _) (g x)).trans ?_
    by_cases m : g x ∈ Q
    · rw [Set.indicator_of_mem m]
      show (_ ᵥ* E.submatrix id g) x = _
      rw [vecMul_vecMul, adjugate_mul]; simp [m, vecMul_smul]
    · simp [m]
  have b := congr((($a ᵥ* (E.submatrix id g).adjugate) ᵥ* E) y)
  rw [vecMul_vecMul _ (E.submatrix id g), mul_adjugate, vecMul_smul, vecMul_one, smul_vecMul, k, smul_vecMul, smul_vecMul] at b
  simp only [Pi.smul_apply, Set.indicator_of_mem hy, vecMul_vecMul] at b
  simp only [cramerResidual, smul_sub, Pi.sub_apply, Pi.smul_apply, Set.indicator_of_mem hy, b]

theorem exists_rows [Fintype κ] (r : A →+* C) (ind : ∀ c, c ᵥ* E.map r = 0 → c = 0) (P : Matrix κ J A) (Q : Matrix J κ A)
    (e : Q * (P * E) = E) : ∃ k : J → κ, r (P.submatrix k id).det ≠ 0 := by
  classical
  have : Q.map r * P.map r = 1 := sub_eq_zero.1 <| funext fun x => ind _ <| show ((Q.map r * P.map r - 1 : Matrix J J C) * E.map r : Matrix J Y C) x = 0 by
    rw [Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, e, Matrix.one_mul, sub_self]; rfl
  refine (KernelFrame.exists_minor (P.map r) fun v h => ?_).imp fun k h => by rwa [r.map_det]
  rw [← one_mulVec v, ← this, ← mulVec_mulVec, h, mulVec_zero]

theorem cramerEquation_spec [Fintype κ] [Fintype Y₀] (r : A →+* C) (h : Matrix κ Y A) (p : Y₀ → Y)
    (span : Submodule.span A (.range h) = .span A (.range E)) (ind : ∀ c, c ᵥ* E.map r = 0 → c = 0)
    {Z : Submodule C (Y → C)} (mem : ∀ x, E.map r x ∈ Z) (sep : ∀ z ∈ Z, z ∘ p = 0 → z = 0)
    {Q : Set Y} {q : Set J} (loc : ∀ x y, r (E x y) ≠ 0 → (x ∈ q ↔ y ∈ Q)) :
    (∀ (k : J → κ) g, ∀ w ∈ Submodule.span A (.range E), cramerResidual (h.submatrix k id) g w = 0) ∧
    (∀ (k : J → κ) g w, ∀ y ∈ Q, r (cramerResidual (h.submatrix k id) g w y) = cramerResidual ((h.submatrix k id).map r) g (Q.indicator (r ∘ w)) y) ∧
    ∀ z ∈ Z, (∀ y ∉ Q, z y = 0) → (∀ (k : J → κ) (g : J → Y₀) y, p y ∈ Q → cramerResidual ((h.submatrix k id).map r) (p ∘ g) z (p y) = 0) →
      ∃ c, z = c ᵥ* E.map r := by
  classical
  have row {ι : Type} [Fintype ι] {M : Matrix ι Y A} {w} (m : w ∈ Submodule.span A (.range M)) : ∃ c, c ᵥ* M = w :=
    (range_vecMulLinear M).ge m
  obtain ⟨P, rfl⟩ : ∃ P : Matrix κ J A, P * E = h := by
    choose P e using fun k => row (span.le (Submodule.subset_span ⟨k, rfl⟩)); exact ⟨P, funext e⟩
  choose P' e using fun k => row (span.ge (Submodule.subset_span ⟨k, rfl⟩))
  have sub (k : J → κ) : (P * E).submatrix k id = P.submatrix k id * E := rfl
  simp only [sub, map_cramerEquation, Matrix.map_mul]
  simp only [cramerEquation_mul, Pi.smul_apply]
  refine ⟨fun k g w m => ?_, fun k g w y m => by rw [cramerEquation_indicator (E := E.map r) loc m], fun z hz off zero => ?_⟩
  · obtain ⟨c, rfl⟩ := row m; rw [cramerEquation_vecMul, smul_zero]
  have mem (c) : c ᵥ* E.map r ∈ Z := by rw [vecMul_eq_sum]; exact sum_mem fun x _ => Z.smul_mem _ (mem x)
  obtain ⟨k, hk⟩ := exists_rows r ind P P' (funext e)
  obtain ⟨g, hg⟩ := KernelFrame.exists_minor ((E.map r).submatrix id p)ᵀ fun v h => ind v (sep _ (mem v) (by rwa [mulVec_transpose] at h))
  rw [← det_transpose] at hg
  change ((E.map r).submatrix id (p ∘ g)).det ≠ 0 at hg
  have : cramerResidual (E.map r) (p ∘ g) z = 0 := sep _ (Z.smul_mem _ (sub_mem (Z.smul_mem _ hz) (by rw [← vecMul_vecMul]; exact mem _))) <| funext fun y => by
    by_cases m : p y ∈ Q
    · exact (mul_eq_zero.1 (zero k g y m)).resolve_left (pow_ne_zero _ (by rwa [r.map_det] at hk))
    refine (cramerEquation_indicator (E := E.map r) (Q := Qᶜ) (q := qᶜ) (fun x y h => (loc x y h).not) m).symm.trans ?_
    rw [show Qᶜ.indicator z = 0 ᵥ* E.map r from funext fun y => by simpa using off y, cramerEquation_vecMul]; rfl
  rw [cramerResidual, smul_eq_zero_iff_right hg, sub_eq_zero, ← vecMul_vecMul, ← eq_inv_smul_iff₀ hg, ← smul_vecMul] at this
  exact ⟨_, this⟩

end ArtinSoluble.L.Crys.CrystallineNaturality
