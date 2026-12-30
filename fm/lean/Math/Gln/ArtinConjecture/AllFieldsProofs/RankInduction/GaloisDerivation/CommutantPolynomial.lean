import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.CyclicVector
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart
open Polynomial ArtinAllFields.EF.RankInduction₂

theorem eq_one_add_sum {K : Type} [CommRing K] [IsDomain K] [CharZero K] {n : ℕ}
    (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K)) (a η : Fin (n + 1) → DualNumber K)
    (hQ : ∀ i : Fin (n + 1), (M - 1).charpoly.coeff i = a i)
    (hN : ∀ k : ℕ, k ≤ n → (M ^ (k + 1) * N).trace =
      ∑ i : Fin (n + 1), ((X ^ i.1 * (1 + X) ^ (k + 1) * (1 + poly η)) %ₘ (X ^ (n + 1) + poly a)).coeff i)
    (hc : Commute M N) {L : Type} [Field L] (f : K →+* L)
    (htri : ∀ i k : Fin (n + 1), k < i → f (M i k).fst = 0)
    (hunit : ∀ i : Fin (n + 1), f (M i i).fst ≠ 0)
    (hsep : Pairwise fun i k : Fin (n + 1) => f (M i i).fst ≠ f (M k k).fst) :
    N = 1 + ∑ i : Fin (n + 1), η i • (M - 1) ^ i.1 := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K) := M - 1 with hAdef
  set φ0 : DualNumber K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom with hφ0def
  have hφ0 : ∀ x : DualNumber K, φ0 x = x.fst := fun _ => rfl
  set ψ : DualNumber K →+* L := f.comp φ0 with hψdef
  have hψ : ∀ x : DualNumber K, ψ x = f x.fst := fun _ => rfl
  have nzd : ∀ x : DualNumber K, x.fst ≠ 0 → ∀ y, x * y = 0 → y = 0 := by
    intro x hx y h
    have h1 : x.fst * y.fst = 0 := by
      have := congrArg TrivSqZeroExt.fst h
      simpa using this
    have hy1 : y.fst = 0 := (mul_eq_zero.mp h1).resolve_left hx
    have h2 := congrArg TrivSqZeroExt.snd h
    rw [TrivSqZeroExt.snd_mul, hy1] at h2
    simp only [MulOpposite.op_zero, zero_smul, add_zero, smul_eq_mul, TrivSqZeroExt.snd_zero] at h2
    have hy2 : y.snd = 0 := (mul_eq_zero.mp h2).resolve_left hx
    exact TrivSqZeroExt.ext hy1 hy2
  have hχ : A.charpoly = X ^ (n + 1) + poly a := by
    have hm := A.charpoly_monic
    have hd : A.charpoly.natDegree = n + 1 := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    conv_lhs => rw [hm.as_sum, hd]
    congr 1
    rw [poly, ← Fin.sum_univ_eq_sum_range (fun i => C (A.charpoly.coeff i) * X ^ i)]
    exact Finset.sum_congr rfl fun i _ => by rw [hQ i]
  have hQm : (X ^ (n + 1) + poly a).Monic := hχ ▸ A.charpoly_monic
  have hQd : (X ^ (n + 1) + poly a).natDegree = n + 1 := by
    rw [← hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hQA : aeval A (X ^ (n + 1) + poly a) = 0 := hχ ▸ A.aeval_self_charpoly
  set T : Matrix (Fin (n + 1)) (Fin (n + 1)) L := M.map ψ with hTdef
  have hTtri : T.BlockTriangular id := by
    intro i k h
    simp only [hTdef, Matrix.map_apply, hψ]
    exact htri i k h
  have hTinj : Function.Injective fun i => T i i := by
    intro i k h
    by_contra hne
    exact hsep hne h
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := A.map φ0 with hBdef
  have hBf : B.map f = T - 1 := by
    ext i k
    by_cases h : i = k
    · subst h
      simp [hBdef, hAdef, hTdef, hψ, hφ0]
    · simp [hBdef, hAdef, hTdef, hψ, hφ0, h]
  have hBd : ∀ i, f (B i i) = T i i - 1 := fun i => by
    rw [show f (B i i) = (B.map f) i i from rfl, hBf, Matrix.sub_apply, Matrix.one_apply_eq]
  obtain ⟨x, hx⟩ := ArtinAllFieldsProofs.CyclicVectorKrylov.exists_krylov_det_ne_zero f B
    (by rw [hBf]; exact hTtri.sub Matrix.blockTriangular_one)
    (by
      intro i k h
      have h' : f (B i i) = f (B k k) := h
      rw [hBd, hBd] at h'
      exact hTinj (sub_left_injective h'))
  set v : Fin (n + 1) → DualNumber K := fun i => TrivSqZeroExt.inl (x i) with hvdef
  have hδfst : (ArtinAllFieldsProofs.CyclicVectorKrylov.krylovMatrix₄ A v).det.fst ≠ 0 := by
    have e1 : (⇑φ0 ∘ v) = x := by
      ext i
      simp [hvdef, hφ0]
    have e2 : φ0 (ArtinAllFieldsProofs.CyclicVectorKrylov.krylovMatrix₄ A v).det = (ArtinAllFieldsProofs.CyclicVectorKrylov.krylovMatrix₄ B x).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ArtinAllFieldsProofs.CyclicVectorKrylov.krylov_map, e1]
    rw [← hφ0, e2]
    exact hx
  have hδ : ∀ y, (ArtinAllFieldsProofs.CyclicVectorKrylov.krylovMatrix₄ A v).det * y = 0 → y = 0 := nzd _ hδfst
  have hN' : (1 + ∑ i : Fin (n + 1), η i • (M - 1) ^ i.1) = aeval A (1 + poly η) := by
    rw [map_add, map_one, ArtinAllFieldsProofs.CyclicVectorKrylov.aeval_poly]
  have hM : aeval A (1 + X : (DualNumber K)[X]) = M := by
    rw [map_add, map_one, aeval_X, hAdef]
    abel
  have htrN' : ∀ k : ℕ, (M ^ (k + 1) * aeval A (1 + poly η)).trace =
      ∑ i : Fin (n + 1), ((X ^ i.1 * (1 + X) ^ (k + 1) * (1 + poly η)) %ₘ (X ^ (n + 1) + poly a)).coeff i := by
    intro k
    conv_lhs => rw [← hM, ← map_pow, ← map_mul]
    rw [ArtinAllFieldsProofs.CyclicVectorKrylov.trace_aeval_eq A v hQm hQd hQA hδ]
    simp only [mul_assoc]
  have hcA : Commute A N := hc.sub_left (Commute.one_left N)
  set D := N - aeval A (1 + poly η) with hDdef
  have hAD : Commute A D := hcA.sub_right (ArtinAllFieldsProofs.CyclicVectorKrylov.aeval_commute A _).symm
  obtain ⟨c, hcD⟩ := ArtinAllFieldsProofs.CyclicVectorKrylov.smul_eq_aeval_of_commute A D v hAD hδ
  have htrD : ∀ k : ℕ, k ≤ n → (M ^ (k + 1) * D).trace = 0 := by
    intro k hk
    rw [hDdef, Matrix.mul_sub, Matrix.trace_sub, hN k hk, htrN' k, sub_self]
  set H : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K) :=
    Matrix.of fun k l : Fin (n + 1) => (M ^ ((k : ℕ) + 1) * A ^ (l : ℕ)).trace with hHdef
  have hHc : Matrix.mulVec H c = 0 := by
    funext k
    have h1 := htrD k (Nat.lt_succ_iff.mp k.2)
    have h2 : (M ^ ((k : ℕ) + 1) * ((ArtinAllFieldsProofs.CyclicVectorKrylov.krylovMatrix₄ A v).det • D)).trace = 0 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, h1, smul_zero]
    rw [hcD, ArtinAllFieldsProofs.CyclicVectorKrylov.aeval_poly, Matrix.mul_sum, Matrix.trace_sum] at h2
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h2
    simp only [Matrix.mulVec, dotProduct, hHdef, Matrix.of_apply, Pi.zero_apply]
    rw [← h2]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  have hHdet : (H.det).fst ≠ 0 := by
    intro h0
    have e : ψ H.det =
        (Matrix.of fun k l : Fin (n + 1) => (T ^ ((k : ℕ) + 1) * (T - 1) ^ (l : ℕ)).trace).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      congr 1
      ext k l
      rw [Matrix.map_apply, hHdef, Matrix.of_apply, Matrix.of_apply, AddMonoidHom.map_trace ψ,
        ← RingHom.mapMatrix_apply, map_mul, map_pow, map_pow, hAdef, map_sub, map_one, RingHom.mapMatrix_apply]
    have e0 : ψ H.det = 0 := by rw [hψ, h0, map_zero]
    exact ArtinAllFieldsProofs.CyclicVectorKrylov.det_hankelDet_ne_zero T hTtri (fun i => hunit i) hTinj (e ▸ e0)
  have hc0 : c = 0 := ArtinAllFieldsProofs.CyclicVectorKrylov.eq_zero_of_mulVec_eq_zero' H c (nzd _ hHdet) hHc
  have hD0 : D = 0 := by
    have hp0 : poly c = 0 := by simp [hc0, poly]
    rw [hp0, map_zero] at hcD
    refine Matrix.ext fun i j => ?_
    apply hδ
    have := congr_fun (congr_fun hcD i) j
    simpa using this
  rw [hN']
  exact sub_eq_zero.mp hD0

end ArtinAllFieldsProofs.GaloisDeformationChart
