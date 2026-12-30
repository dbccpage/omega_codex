import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.SubspaceExtension
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BoundaryPreservingTrace

def SpansEndomorphismsModulo {K J : Type} [Field K] {r : ℕ} (h : J → Matrix (Fin r) (Fin r) K) (G B : Submodule K (Fin r → K)) : Prop :=
  ∀ f : Module.End K (Fin r → K), (∀ x ∈ G, f x ∈ G) → (∀ x ∈ B, f x ∈ B) →
    ∃ m ∈ Submodule.span K (Set.range h), ∀ x ∈ G, m *ᵥ x - f x ∈ B

def HasInjectiveVanishingPolynomial {K J : Type} [Field K] {r r' : ℕ} (h : J → Matrix (Fin r) (Fin r) K) (h' : J → Matrix (Fin r') (Fin r') K)
    (G B : Submodule K (Fin r → K)) (G' B' : Submodule K (Fin r' → K)) : Prop :=
  ∃ P : FreeAlgebra K J, (∀ x ∈ G, x ∉ B → FreeAlgebra.lift K h P *ᵥ x ∉ B) ∧
    ∀ x ∈ G', FreeAlgebra.lift K h' P *ᵥ x ∈ B'

variable {k L : Type} [Field k] [Field L] [Algebra k L] {J : Type}

theorem decompM {r s : ℕ} (M : Matrix (Fin r) (Fin s) L) : ∃ (S : Type) (_ : Fintype S) (a : S → L)
    (π : S → L →ₗ[k] k), M = ∑ j, a j • (M.map (π j)).map (algebraMap k L) := by
  obtain ⟨S, hS, a, π, e⟩ := decomp (k := k) (fun p : Fin r × Fin s => M p.1 p.2)
  refine ⟨S, hS, a, π, ?_⟩
  ext i j
  have := congrFun e (i, j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up, Function.comp_apply] at this
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact this

theorem span_proj {r : ℕ} (h : J → Matrix (Fin r) (Fin r) k) {M : Matrix (Fin r) (Fin r) L}
    (hM : M ∈ Submodule.span L (Set.range fun j => (h j).map (algebraMap k L))) (π : L →ₗ[k] k) :
    M.map π ∈ Submodule.span k (Set.range h) := by
  induction hM using Submodule.span_induction generalizing π with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    rw [show ((h j).map (algebraMap k L)).map π = π 1 • h j from ?_]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_one (algebraMap k L _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | zero =>
    rw [Matrix.map_zero _ (map_zero π)]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    rw [Matrix.map_add _ (map_add π)]
    exact Submodule.add_mem _ (hu π) (hv π)
  | smul a v _ hv => exact hv (π ∘ₗ LinearMap.mulLeft k a)

theorem span_up {r : ℕ} (h : J → Matrix (Fin r) (Fin r) k) {m : Matrix (Fin r) (Fin r) k}
    (hm : m ∈ Submodule.span k (Set.range h)) :
    m.map (algebraMap k L) ∈ Submodule.span L (Set.range fun j => (h j).map (algebraMap k L)) := by
  induction hm using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    rw [Matrix.map_add _ (map_add _)]
    exact Submodule.add_mem _ hu hv
  | smul a v _ hv =>
    rw [Matrix.map_smul' (algebraMap k L) a v (map_mul _)]
    exact Submodule.smul_mem _ _ hv

theorem spansEndomorphismsModulo_map {r : ℕ} (h : J → Matrix (Fin r) (Fin r) k) (G B : Submodule k (Fin r → k)) :
    SpansEndomorphismsModulo (fun j => (h j).map (algebraMap k L)) (ext G) (ext B) ↔ SpansEndomorphismsModulo h G B := by
  constructor
  · intro H f hG hB
    have hf : ∀ x, LinearMap.toMatrix' f *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec f x
    obtain ⟨m, hm, hmx⟩ := H ((LinearMap.toMatrix' f).map (algebraMap k L)).mulVecLin
      (fun x hx => (stable_map G (LinearMap.toMatrix' f)).2 (fun y hy => (hf y).symm ▸ hG y hy) x hx)
      (fun x hx => (stable_map B (LinearMap.toMatrix' f)).2 (fun y hy => (hf y).symm ▸ hB y hy) x hx)
    obtain ⟨π, hπ⟩ := exists_proj_one (k := k) (L := L)
    refine ⟨m.map π, span_proj h hm π, fun x hx => ?_⟩
    have := mem_ext_iff.1 (hmx _ (up_mem hx)) π
    rwa [Matrix.mulVecLin_apply, proj_sub, proj_mul_up, map_up, proj_up_one hπ, hf] at this
  · intro H f hG hB
    obtain ⟨S, _, a, π, e⟩ := decompM (k := k) (LinearMap.toMatrix' f)
    have key : ∀ W : Submodule k (Fin r → k),
        (∀ x ∈ (ext W : Submodule L (Fin r → L)), f x ∈ (ext W : Submodule L (Fin r → L))) →
        ∀ j, ∀ x ∈ W, ((LinearMap.toMatrix' f).map (π j)).mulVecLin x ∈ W := by
      intro W hW j x hx
      rw [Matrix.mulVecLin_apply, ← proj_mul_up, LinearMap.toMatrix'_mulVec]
      exact mem_ext_iff.1 (hW _ (up_mem hx)) _
    choose m hm hmx using fun j => H _ (key G hG j) (key B hB j)
    refine ⟨∑ j, a j • (m j).map (algebraMap k L),
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (span_up h (hm j)), fun x hx => ?_⟩
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, hw, rfl⟩ := hv
      rw [← LinearMap.toMatrix'_mulVec f (up w), e, Matrix.sum_mulVec, Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ← smul_sub, map_up, map_up]
      refine Submodule.smul_mem _ _ ?_
      rw [show ∀ u v : Fin r → k, (up u : Fin r → L) - up v = up (u - v) from
        fun u v => funext fun i => (map_sub _ _ _).symm]
      exact up_mem (hmx j w hw)
    | zero => simp
    | add u v _ _ hu hv =>
      rw [mulVec_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hu hv
    | smul c v _ hv =>
      rw [mulVec_smul, map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ hv

variable {r r' : ℕ} (h : J → Matrix (Fin r) (Fin r) k) (h' : J → Matrix (Fin r') (Fin r') k)

theorem alg_up (P : FreeAlgebra k J) : ∃ P' : FreeAlgebra L J,
    FreeAlgebra.lift L (fun j => (h j).map (algebraMap k L)) P' = (FreeAlgebra.lift k h P).map (algebraMap k L) ∧
    FreeAlgebra.lift L (fun j => (h' j).map (algebraMap k L)) P' = (FreeAlgebra.lift k h' P).map (algebraMap k L) := by
  induction P using FreeAlgebra.induction with
  | grade0 c =>
    refine ⟨algebraMap L _ (algebraMap k L c), ?_, ?_⟩ <;>
      simp only [AlgHom.commutes, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map (map_zero (algebraMap k L))] <;> rfl
  | grade1 j => exact ⟨FreeAlgebra.ι L j, by simp, by simp⟩
  | mul a b ha hb =>
    obtain ⟨A, A1, A2⟩ := ha
    obtain ⟨C, C1, C2⟩ := hb
    exact ⟨A * C, by simp only [map_mul, A1, C1, Matrix.map_mul], by simp only [map_mul, A2, C2, Matrix.map_mul]⟩
  | add a b ha hb =>
    obtain ⟨A, A1, A2⟩ := ha
    obtain ⟨C, C1, C2⟩ := hb
    exact ⟨A + C, by simp only [map_add, A1, C1, Matrix.map_add _ (map_add (algebraMap k L))],
      by simp only [map_add, A2, C2, Matrix.map_add _ (map_add (algebraMap k L))]⟩

def Rep (X : Matrix (Fin r) (Fin r) L) (Y : Matrix (Fin r') (Fin r') L) : Prop :=
  ∀ π : L →ₗ[k] k, ∃ Q : FreeAlgebra k J, FreeAlgebra.lift k h Q = X.map π ∧ FreeAlgebra.lift k h' Q = Y.map π

theorem rep_mul (P : FreeAlgebra L J) : ∀ X Y, Rep h h' X Y →
    Rep h h' (X * FreeAlgebra.lift L (fun j => (h j).map (algebraMap k L)) P)
      (Y * FreeAlgebra.lift L (fun j => (h' j).map (algebraMap k L)) P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c =>
    intro X Y hXY π
    obtain ⟨Q, Q1, Q2⟩ := hXY (π ∘ₗ LinearMap.mulRight k c)
    refine ⟨Q, ?_, ?_⟩
    · rw [Q1, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one]
      ext a b
      simp [mul_comm]
    · rw [Q2, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one]
      ext a b
      simp [mul_comm]
  | grade1 j =>
    intro X Y hXY π
    obtain ⟨Q, Q1, Q2⟩ := hXY π
    refine ⟨Q * FreeAlgebra.ι k j, ?_, ?_⟩
    · rw [map_mul, Q1, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      ext a b
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (X a i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    · rw [map_mul, Q2, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      ext a b
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (Y a i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | mul a b ha hb =>
    intro X Y hXY
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc]
    exact hb _ _ (ha X Y hXY)
  | add a b ha hb =>
    intro X Y hXY π
    obtain ⟨A, A1, A2⟩ := ha X Y hXY π
    obtain ⟨C, C1, C2⟩ := hb X Y hXY π
    exact ⟨A + C, by simp only [map_add, A1, C1, mul_add, Matrix.map_add _ (map_add π)],
      by simp only [map_add, A2, C2, mul_add, Matrix.map_add _ (map_add π)]⟩

theorem alg_down (P : FreeAlgebra L J) (π : L →ₗ[k] k) : ∃ Q : FreeAlgebra k J,
    FreeAlgebra.lift k h Q = (FreeAlgebra.lift L (fun j => (h j).map (algebraMap k L)) P).map π ∧
    FreeAlgebra.lift k h' Q = (FreeAlgebra.lift L (fun j => (h' j).map (algebraMap k L)) P).map π := by
  have hone : ∀ (n : ℕ) (π : L →ₗ[k] k), (1 : Matrix (Fin n) (Fin n) L).map π = π 1 • (1 : Matrix (Fin n) (Fin n) k) := by
    intro n π
    ext a b
    by_cases hab : a = b <;> simp [hab]
  have h1 : Rep h h' (1 : Matrix (Fin r) (Fin r) L) 1 := fun π => ⟨algebraMap k _ (π 1),
    by rw [hone, AlgHom.commutes, Algebra.algebraMap_eq_smul_one],
    by rw [hone, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩
  simpa using rep_mul h h' P 1 1 h1 π

omit [Algebra k L] in
theorem lift_stable {K : Type} [Field K] (h : J → Matrix (Fin r) (Fin r) K) (W : Submodule K (Fin r → K))
    (hW : ∀ j, ∀ x ∈ W, h j *ᵥ x ∈ W) (P : FreeAlgebra K J) : ∀ x ∈ W, FreeAlgebra.lift K h P *ᵥ x ∈ W := by
  induction P using FreeAlgebra.induction with
  | grade0 c =>
    intro x hx
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec]
    exact W.smul_mem _ hx
  | grade1 j => simpa using hW j
  | mul a b ha hb =>
    intro x hx
    rw [map_mul, ← mulVec_mulVec]
    exact ha _ (hb _ hx)
  | add a b ha hb =>
    intro x hx
    rw [map_add, add_mulVec]
    exact W.add_mem (ha _ hx) (hb _ hx)

end ArtinGaloisProofs.BoundaryPreservingTrace
