import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Members
open Matrix Polynomial

variable {k K : Type} [Field k] [Field K] {d r : ℕ} {φ : Matrix (Fin d) (Fin d) ℤ} {θ : k}

theorem exists_splitting {e : Matrix (Fin d) (Fin d) k} (he : e * e = e) :
    ∃ (r : ℕ) (I : Matrix (Fin d) (Fin r) k) (J : Matrix (Fin r) (Fin d) k), J * I = 1 ∧ I * J = e := by
  let b := Module.finBasis k (LinearMap.range e.toLin')
  refine ⟨_, LinearMap.toMatrix b (Pi.basisFun k _) (Submodule.subtype _),
    LinearMap.toMatrix (Pi.basisFun k _) b e.toLin'.rangeRestrict, ?_, ?_⟩ <;>
    rw [← LinearMap.toMatrix_comp]
  · convert LinearMap.toMatrix_id b
    refine LinearMap.ext ?_
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (show e *ᵥ (e *ᵥ x) = e *ᵥ x by rw [mulVec_mulVec, he])
  · exact LinearMap.toMatrix'_toLin' e

theorem map_map_intCast (f : k →+* K) : (φ.map (Int.cast : ℤ → k)).map f = φ.map Int.cast := by
  ext
  simp

theorem map_aeval_intCast (f : k →+* K) (Q : k[X]) :
    (aeval (φ.map (Int.cast : ℤ → k)) Q).map f = aeval (φ.map (Int.cast : ℤ → K)) (Q.map f) := by
  let _ := f.toAlgebra
  rw [← map_map_intCast f]
  exact ((aeval_map_algebraMap K _ Q).trans (aeval_algHom_apply (Algebra.ofId k K).mapMatrix _ Q)).symm

structure Eigenbasis (φ : Matrix (Fin d) (Fin d) ℤ) (θ : k) (r : ℕ) where
  incl : Matrix (Fin d) (Fin r) k
  proj : Matrix (Fin r) (Fin d) k
  proj_mul_incl : proj * incl = 1
  mul_incl : φ.map (Int.cast : ℤ → k) * incl = θ • incl
  proj_mul : proj * φ.map (Int.cast : ℤ → k) = θ • proj
  exists_polynomial : ∃ Q : k[X], Q.eval θ = 1 ∧ incl * proj = aeval (φ.map (Int.cast : ℤ → k)) Q

theorem aeval_mulVec {M : Matrix (Fin d) (Fin d) k} {x : Fin d → k} (h : M *ᵥ x = θ • x) (Q : k[X]) :
    aeval M Q *ᵥ x = Q.eval θ • x := by
  obtain ⟨T, hT⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := θ)
  rw [mul_comm] at hT
  simpa [← mulVec_mulVec, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, h, sub_eq_zero]
    using congrArg (fun Q : k[X] => aeval M Q *ᵥ x) hT

namespace Eigenbasis
variable (E : Eigenbasis φ θ r)

def map (f : k →+* K) : Eigenbasis φ (f θ) r where
  incl := E.incl.map f
  proj := E.proj.map f
  proj_mul_incl := by simp [← Matrix.map_mul, E.proj_mul_incl]
  mul_incl := by
    rw [← map_map_intCast f, ← Matrix.map_mul, E.mul_incl]
    ext
    simp
  proj_mul := by
    rw [← map_map_intCast f, ← Matrix.map_mul, E.proj_mul]
    ext
    simp
  exists_polynomial := by
    obtain ⟨Q, one, eq⟩ := E.exists_polynomial
    exact ⟨Q.map f, by simp [one], by rw [← Matrix.map_mul, eq, map_aeval_intCast]⟩

theorem mulVec_eq_smul_iff (x : Fin d → k) :
    φ.map (Int.cast : ℤ → k) *ᵥ x = θ • x ↔ ∃ v, E.incl *ᵥ v = x := by
  obtain ⟨Q, one, eq⟩ := E.exists_polynomial
  refine ⟨fun h => ⟨E.proj *ᵥ x, by rw [mulVec_mulVec, eq, aeval_mulVec h, one, one_smul]⟩, ?_⟩
  rintro ⟨v, rfl⟩
  rw [mulVec_mulVec, E.mul_incl, smul_mulVec]

end Eigenbasis

theorem aeval_minpoly_map (f : ℚ →+* k) :
    aeval (φ.map (Int.cast : ℤ → k)) ((minpoly ℚ (φ.map (Int.cast : ℤ → ℚ))).map f) = 0 := by
  simp [← map_aeval_intCast]

theorem aeval_minpoly_eq_zero [Algebra ℚ k] {x : Fin d → k} (ne : x ≠ 0)
    (h : φ.map (Int.cast : ℤ → k) *ᵥ x = θ • x) : aeval θ (minpoly ℚ (φ.map (Int.cast : ℤ → ℚ))) = 0 := by
  rw [← eval_map_algebraMap, ← smul_eq_zero_iff_left ne, ← aeval_mulVec h, aeval_minpoly_map,
    zero_mulVec]

theorem exists_eigenbasis {P : k[X]} (sep : P.Separable) (kills : aeval (φ.map (Int.cast : ℤ → k)) P = 0)
    (root : P.IsRoot θ) : ∃ r, Nonempty (Eigenbasis φ θ r) := by
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 root
  obtain ⟨u, v, one⟩ := sep.isCoprime
  set M := φ.map (Int.cast : ℤ → k)
  have eq (A B T : k[X]) (h : A = B + (X - C θ) * Q * T) : aeval M A = aeval M B := by
    rw [h, map_add, map_mul, kills, zero_mul, add_zero]
  obtain ⟨r, I, J, split, projector⟩ := exists_splitting (e := aeval M (v * Q))
    ((map_mul ..).symm.trans (eq _ _ (-u * v) (by linear_combination v * Q * one)))
  have left := eq (X * (v * Q)) (θ • (v * Q)) v (by rw [smul_eq_C_mul]; ring)
  have right := eq (v * Q * X) (θ • (v * Q)) v (by rw [smul_eq_C_mul]; ring)
  rw [map_mul, map_smul, ← projector, aeval_X] at left right
  refine ⟨r, ⟨I, J, split, ?_, ?_, v * Q, by simpa using congrArg (eval θ) one, projector⟩⟩
  · simpa [Matrix.mul_assoc, split] using congrArg (fun Y : Matrix (Fin d) (Fin d) k => Y * I) left
  · simpa [← Matrix.mul_assoc, split] using congrArg (fun Y : Matrix (Fin d) (Fin d) k => J * Y) right

variable [Algebra ℚ k] (irreducible : Irreducible (minpoly ℚ (φ.map (Int.cast : ℤ → ℚ))))
  (root : aeval θ (minpoly ℚ (φ.map (Int.cast : ℤ → ℚ))) = 0)
include irreducible root

theorem exists_eigenbasis_isAlgebraic : ∃ (r : ℕ) (E : Eigenbasis φ θ r),
    (∀ a b, IsAlgebraic ℚ (E.incl a b)) ∧ ∀ a b, IsAlgebraic ℚ (E.proj a b) := by
  let F : Subfield k := (algebraicClosure ℚ k).toSubfield
  have mem {x : k} : x ∈ F ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
  let f : ℚ →+* F := (algebraMap ℚ k).codRestrict F fun q => mem.2 (isAlgebraic_algebraMap q)
  obtain ⟨r, ⟨E⟩⟩ := exists_eigenbasis (θ := (⟨θ, mem.2 ⟨_, irreducible.ne_zero, root⟩⟩ : F))
    irreducible.separable.map (aeval_minpoly_map f)
    (F.subtype.injective (by rw [eval_map, hom_eval₂]; exact root))
  exact ⟨r, E.map F.subtype, fun a b => mem.1 (E.incl a b).2, fun a b => mem.1 (E.proj a b).2⟩

theorem aeval_eq_zero_of_root (f : ℚ →+* K) {Q : ℚ[X]} (h : aeval θ Q = 0) :
    aeval (φ.map (Int.cast : ℤ → K)) (Q.map f) = 0 := by
  obtain ⟨T, rfl⟩ := (irreducible.dvd_iff_aeval_eq_zero root).1 h
  rw [Polynomial.map_mul, map_mul, aeval_minpoly_map, zero_mul]

end MainClauses.AnabelianReciprocity.ProP.Count.Members
