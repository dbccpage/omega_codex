import Mathlib
section

open Polynomial Matrix Finset Module

namespace TameTaylorWilesSystems.Tc
variable {K : Type} [Field K] {a : ℕ}

theorem finrank_ker_comp_le (f g : (Fin a → K) →ₗ[K] (Fin a → K)) :
    finrank K (LinearMap.ker (f ∘ₗ g)) ≤ finrank K (LinearMap.ker f) + finrank K (LinearMap.ker g) := by
  let g' : LinearMap.ker (f ∘ₗ g) →ₗ[K] LinearMap.ker f :=
    g.restrict (p := LinearMap.ker (f ∘ₗ g)) (q := LinearMap.ker f) (fun x hx => by simpa using hx)
  have hk : finrank K (LinearMap.ker g') ≤ finrank K (LinearMap.ker g) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict (LinearMap.ker g)
        ((LinearMap.ker (f ∘ₗ g)).subtype ∘ₗ (LinearMap.ker g').subtype) fun x => ?_) ?_
    · have h := LinearMap.mem_ker.mp x.2
      rw [Subtype.ext_iff] at h
      exact h
    · intro x y h
      have h' := congrArg (fun z : LinearMap.ker g => (z : Fin a → K)) h
      exact Subtype.ext (Subtype.ext h')
  have hr : finrank K (LinearMap.range g') ≤ finrank K (LinearMap.ker f) := Submodule.finrank_le _
  have := g'.finrank_range_add_finrank_ker
  omega

theorem rank_mul_ge (A B : Matrix (Fin a) (Fin a) K) : A.rank + B.rank ≤ (A * B).rank + a := by
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  have h2 := B.mulVecLin.finrank_range_add_finrank_ker
  have h3 := (A * B).mulVecLin.finrank_range_add_finrank_ker
  have h4 := finrank_ker_comp_le A.mulVecLin B.mulVecLin
  rw [Matrix.mulVecLin_mul] at h3
  simp only [Matrix.rank, finrank_fin_fun] at *
  rw [Matrix.mulVecLin_mul]
  omega

theorem ker_le_rootMult (σ : Matrix (Fin a) (Fin a) K) (c : K) :
    a ≤ (σ - algebraMap K _ c).rank + σ.charpoly.rootMultiplicity c := by
  have h1 := (σ - algebraMap K _ c).mulVecLin.finrank_range_add_finrank_ker
  have he : LinearMap.ker (σ - algebraMap K _ c).mulVecLin = Module.End.eigenspace (Matrix.toLin' σ) c := by
    ext x
    simp [Module.End.mem_eigenspace_iff, Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, sub_eq_zero]
  have h2 := LinearMap.finrank_eigenspace_le (Matrix.toLin' σ) c
  rw [Matrix.charpoly_toLin', ← he] at h2
  simp only [Matrix.rank, finrank_fin_fun] at *
  omega

theorem le_rank_prod (σ : Matrix (Fin a) (Fin a) K) {s : ℕ} (c : Fin s → K) (J : Finset (Fin s)) :
    a ≤ (aeval σ (∏ j ∈ J, (X - C (c j)))).rank + ∑ j ∈ J, σ.charpoly.rootMultiplicity (c j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [prod_insert hj, sum_insert hj, map_mul]
    have h1 := rank_mul_ge (aeval σ (X - C (c j))) (aeval σ (∏ j ∈ J, (X - C (c j))))
    have h2 := ker_le_rootMult σ (c j)
    simp only [map_sub, aeval_X, aeval_C] at h1 h2 ⊢
    omega

theorem rootMult_prod {s : ℕ} (n : Fin s → ℕ) (c : Fin s → K) (hc : Function.Injective c) (j) :
    (∏ k, (X - C (c k)) ^ n k).rootMultiplicity (c j) = n j := by
  classical
  rw [← count_roots, roots_prod _ _ (prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [roots_pow, roots_X_sub_C, Multiset.count_bind]
  rw [Finset.sum_map_val, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Multiset.count_nsmul, Multiset.count_singleton]; exact fun h => absurd (hc h).symm hk
  · simp

theorem chiRk (K : Type) [Field K] (a s : ℕ) (n : Fin s → ℕ) (c : Fin s → K)
    (σ : Matrix (Fin a) (Fin a) K) (hc : Function.Injective c)
    (hχ : σ.charpoly = ∏ j, (X - C (c j)) ^ n j) (hσ : aeval σ (∏ j, (X - C (c j))) = 0)
    (I : Finset (Fin s)) : (aeval σ (∏ j ∈ I, (X - C (c j)))).rank ≤ a - ∑ j ∈ I, n j := by
  have h0 : aeval σ (∏ j ∈ I, (X - C (c j))) * aeval σ (∏ j ∈ Iᶜ, (X - C (c j))) = 0 := by
    rw [← map_mul, prod_mul_prod_compl, hσ]
  have h1 := Matrix.rank_add_rank_le_card_of_mul_eq_zero h0
  have h2 := le_rank_prod σ c Iᶜ
  simp only [hχ, rootMult_prod n c hc, Fintype.card_fin] at h1 h2
  have h3 : ∑ j, n j = a := by
    have := σ.charpoly_natDegree_eq_dim
    rw [hχ, natDegree_prod _ _ (fun k _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at this
    simpa [natDegree_pow] using this
  have h4 := Finset.sum_add_sum_compl I n
  omega
end TameTaylorWilesSystems.Tc
end
section

open Polynomial Matrix Finset Module

namespace TameTaylorWilesSystems.Tc
variable {K : Type} [Field K] {a : ℕ}

theorem proj {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix (Fin a) (Fin a) K)
    (g : ι → K[X]) (hg : Pairwise fun i j => IsCoprime (g i) (g j)) (h0 : aeval A (∏ i, g i) = 0) :
    ∃ e : ι → K[X], ∑ i, aeval A (e i) = 1 ∧ (∀ i j, i ≠ j → aeval A (e i) * aeval A (e j) = 0) ∧
      ∀ i, aeval A (g i) * aeval A (e i) = 0 := by
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime (t := (univ : Finset ι)) (s := g)
    univ_nonempty).mpr (fun i j hij => hg (fun e => hij (Subtype.ext e)))
  have hz : ∀ p : K[X], (∏ i, g i) ∣ p → aeval A p = 0 := by
    rintro p ⟨r, rfl⟩; rw [map_mul, h0, zero_mul]
  have hsplit : ∀ i, ∏ j, g j = g i * ∏ j ∈ univ \ {i}, g j := fun i => by
    rw [← prod_sdiff (s₁ := {i}) (subset_univ _), prod_singleton, mul_comm]
  refine ⟨fun i => μ i * ∏ j ∈ univ \ {i}, g j, ?_, fun i j hij => ?_, fun i => ?_⟩
  · rw [← map_sum, hμ, map_one]
  · rw [← map_mul]; apply hz
    have : g i ∣ ∏ k ∈ univ \ {j}, g k := dvd_prod_of_mem _ (by simp [hij])
    obtain ⟨r, hr⟩ := this
    show ∏ k, g k ∣ (μ i * ∏ k ∈ univ \ {i}, g k) * (μ j * ∏ k ∈ univ \ {j}, g k)
    rw [hsplit i, hr]
    exact ⟨μ i * μ j * r, by ring⟩
  · rw [← map_mul]; apply hz
    exact ⟨μ i, by rw [hsplit i]; ring⟩

theorem sylvester_aeval_mul_of_smul_comm (A Y : Matrix (Fin a) (Fin a) K) (c : K) (h : A * Y = c • (Y * A)) (p : K[X]) :
    aeval A p * Y = Y * aeval (c • A) p := by
  induction p using Polynomial.induction_on with
  | C b => simp [Algebra.algebraMap_eq_smul_one]
  | add p r hp hr => simp [add_mul, mul_add, hp, hr]
  | monomial n b ih =>
    have e1 : aeval A (C b * X ^ (n + 1)) = aeval A (C b * X ^ n) * A := by
      simp [pow_succ, mul_assoc]
    have e2 : aeval (c • A) (C b * X ^ (n + 1)) = aeval (c • A) (C b * X ^ n) * (c • A) := by
      simp [pow_succ, mul_assoc]
    rw [e1, e2, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, mul_assoc]
    simp only [mul_smul_comm]

theorem rank_add_le' (A B : Matrix (Fin a) (Fin a) K) : (A + B).rank ≤ A.rank + B.rank := by
  have e : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by ext; simp [Matrix.add_mulVec]
  unfold Matrix.rank; rw [e]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_sum_le {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin a) (Fin a) K) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (rank_add_le' _ _).trans (by omega)

theorem ker_pow_le (A : Matrix (Fin a) (Fin a) K) (z : K) (m : ℕ) :
    a ≤ ((A - algebraMap K _ z) ^ m).rank + A.charpoly.rootMultiplicity z := by
  have h1 := ((A - algebraMap K _ z) ^ m).mulVecLin.finrank_range_add_finrank_ker
  have hv : ∀ m (v : Fin a → K), ((Matrix.toLin' A - z • 1) ^ m) v = (A - algebraMap K _ z) ^ m *ᵥ v := by
    intro m; induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, ← Matrix.mulVec_mulVec]
      congr 1
      simp [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  have he : LinearMap.ker ((A - algebraMap K _ z) ^ m).mulVecLin =
      Module.End.genEigenspace (Matrix.toLin' A) z m := by
    ext v
    rw [Module.End.genEigenspace_nat, LinearMap.mem_ker, LinearMap.mem_ker, hv, Matrix.mulVecLin_apply]
  have h2 := LinearMap.finrank_genEigenspace_le (Matrix.toLin' A) z m
  rw [Matrix.charpoly_toLin', ← he] at h2
  simp only [Matrix.rank, finrank_fin_fun] at *
  omega

theorem le_rank_prod_pow (A : Matrix (Fin a) (Fin a) K) (D : Finset K) (m : K → ℕ) :
    a ≤ (aeval A (∏ z ∈ D, (X - C z) ^ m z)).rank + ∑ z ∈ D, A.charpoly.rootMultiplicity z := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert z D hz ih =>
    rw [prod_insert hz, sum_insert hz, map_mul]
    have h1 := rank_mul_ge (aeval A ((X - C z) ^ m z)) (aeval A (∏ z ∈ D, (X - C z) ^ m z))
    have h2 := ker_pow_le A z (m z)
    simp only [map_pow, map_sub, aeval_X, aeval_C] at h1 h2 ⊢
    omega
end TameTaylorWilesSystems.Tc
end
section

open Polynomial Matrix Finset Module

namespace TameTaylorWilesSystems.Tc
variable {K : Type} [Field K] {a : ℕ}

theorem nil_rank (N P : Matrix (Fin a) (Fin a) K) (hP : P * P = P) (hNP : N * P = P * N) {e : ℕ}
    (hN : N ^ e = 0) (j : ℕ) : (N ^ j * P).rank ≤ P.rank - j := by
  let R : ℕ → Submodule K (Fin a → K) := fun m => LinearMap.range (N ^ m * P).mulVecLin
  have hle : ∀ m, R (m + 1) ≤ R m := by
    intro m
    have : N ^ (m + 1) * P = N ^ m * P * N := by rw [pow_succ, mul_assoc, hNP, ← mul_assoc]
    show LinearMap.range _ ≤ LinearMap.range _
    rw [this, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hmap : ∀ m, R (m + 1) = (R m).map N.mulVecLin := by
    intro m
    show LinearMap.range _ = (LinearMap.range _).map _
    rw [pow_succ', mul_assoc, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hst : ∀ m, R (m + 1) = R m → ∀ n, R (m + n) = R m := by
    intro m h n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← add_assoc, hmap, ih, ← hmap, h]
  have hbot : ∀ m, R (m + e) = ⊥ := by
    intro m
    show LinearMap.range _ = ⊥
    rw [pow_add, hN, mul_zero, zero_mul]
    ext v; simp
  have key : ∀ m, finrank K (R m) + m ≤ finrank K (R 0) ∨ finrank K (R m) = 0 := by
    intro m
    induction m with
    | zero => left; simp
    | succ m ih =>
      have h1 := Submodule.finrank_mono (hle m)
      rcases ih with ih | ih
      · rcases lt_or_eq_of_le h1 with h2 | h2
        · left; omega
        · have h3 := Submodule.eq_of_le_of_finrank_eq (hle m) h2
          have h4 := hst m h3 e
          rw [hbot] at h4
          right; rw [h3, ← h4]; simp
      · right; omega
  have h0 : R 0 = LinearMap.range P.mulVecLin := by simp [R]
  have := key j
  simp only [Matrix.rank]
  rw [← h0]
  change finrank K (R j) ≤ _
  omega

theorem pw (A N : Matrix (Fin a) (Fin a) K) (c : K) (s : K[X])
    (hAN : A * N = aeval N (C c * X + X ^ 2 * s) * A) (k : ℕ) :
    ∃ p : K[X], A * N ^ k = aeval N (C c ^ k * X ^ k + X ^ (k + 1) * p) * A := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨C c ^ k * s + p * C c + X * p * s, ?_⟩
    rw [pow_succ, ← mul_assoc, hp, mul_assoc, hAN, ← mul_assoc, ← map_mul]
    congr 2; ring
end TameTaylorWilesSystems.Tc
end
section

open Polynomial Matrix Finset Module

namespace TameTaylorWilesSystems.Tc
variable {K : Type} [Field K] {a : ℕ}

theorem aeval_comm (A : Matrix (Fin a) (Fin a) K) (p r : K[X]) :
    aeval A p * aeval A r = aeval A r * aeval A p := by
  rw [← map_mul, mul_comm, map_mul]

theorem aeval_mul_self_comm (A : Matrix (Fin a) (Fin a) K) (p : K[X]) : aeval A p * A = A * aeval A p := by
  simpa using aeval_comm A p X

theorem offdiag (A N : Matrix (Fin a) (Fin a) K) (c : K) (s : K[X]) {ι : Type}
    (hN : N ^ a = 0) (hAN : A * N = aeval N (C c * X + X ^ 2 * s) * A) (g e : ι → K[X])
    (hcop : ∀ k, ∀ i j, i ≠ j → IsCoprime ((g i).comp (C (c ^ k) * X)) (g j))
    (hπ : ∀ i, aeval A (g i) * aeval A (e i) = 0) :
    ∀ d k, a ≤ k + d → ∀ i j, i ≠ j → aeval A (e i) * N ^ k * aeval A (e j) = 0 := by
  intro d
  induction d with
  | zero => intro k hk i j _; rw [pow_eq_zero_of_le (by omega) hN, mul_zero, zero_mul]
  | succ d ih =>
    intro k hk i j hij
    obtain ⟨p, hp⟩ := pw A N c s hAN k
    have hhi : aeval A (e i) * aeval N (X ^ (k + 1) * p) * aeval A (e j) = 0 := by
      rw [aeval_eq_sum_range (p := X ^ (k + 1) * p), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [coeff_X_pow_mul']
      split_ifs with hm
      · rw [mul_smul_comm, smul_mul_assoc, ih m (by omega) i j hij, smul_zero]
      · simp
    have hAP : ∀ i, A * aeval A (e i) = aeval A (e i) * A := fun i => (aeval_mul_self_comm A (e i)).symm
    have e3 : aeval N (C c ^ k * X ^ k + X ^ (k + 1) * p) = c ^ k • N ^ k + aeval N (X ^ (k + 1) * p) := by
      rw [map_add]; simp [Algebra.smul_def]
    have hY : A * (aeval A (e i) * N ^ k * aeval A (e j)) =
        c ^ k • (aeval A (e i) * N ^ k * aeval A (e j) * A) := by
      have e4 : A * (aeval A (e i) * N ^ k * aeval A (e j)) =
          aeval A (e i) * (c ^ k • N ^ k + aeval N (X ^ (k + 1) * p)) * aeval A (e j) * A := by
        calc A * (aeval A (e i) * N ^ k * aeval A (e j)) = aeval A (e i) * (A * N ^ k) * aeval A (e j) := by
              simp only [← mul_assoc, hAP]
          _ = aeval A (e i) * (aeval N (C c ^ k * X ^ k + X ^ (k + 1) * p) * A) * aeval A (e j) := by rw [hp]
          _ = aeval A (e i) * aeval N (C c ^ k * X ^ k + X ^ (k + 1) * p) * aeval A (e j) * A := by
              simp only [mul_assoc, hAP]
          _ = _ := by rw [e3]
      rw [e4, mul_add, add_mul, add_mul, hhi, zero_mul, add_zero, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc]
    set Y := aeval A (e i) * N ^ k * aeval A (e j)
    have h1 := sylvester_aeval_mul_of_smul_comm A Y (c ^ k) hY (g i)
    have h2 : aeval A (g i) * Y = 0 := by simp only [Y, ← mul_assoc, hπ, zero_mul]
    rw [h2] at h1
    obtain ⟨u, v, huv⟩ := hcop k i j hij
    have h3 := congrArg (aeval A) huv
    rw [map_add, map_mul, map_mul, map_one] at h3
    have hG : aeval A ((g i).comp (C (c ^ k) * X)) = aeval (c ^ k • A) (g i) := by
      rw [aeval_comp]; congr 1; simp [Algebra.smul_def]
    rw [← hG] at h1
    have h5 : Y * aeval A (g j) = 0 := by
      simp only [Y, mul_assoc, aeval_comm A (e j) (g j), hπ, mul_zero]
    calc Y = Y * (aeval A u * aeval A ((g i).comp (C (c ^ k) * X)) + aeval A v * aeval A (g j)) := by
          rw [h3, mul_one]
      _ = Y * aeval A ((g i).comp (C (c ^ k) * X)) * aeval A u + Y * aeval A (g j) * aeval A v := by
          rw [mul_add, aeval_comm A u, aeval_comm A v, ← mul_assoc, ← mul_assoc]
      _ = 0 := by rw [← h1, h5]; simp
end TameTaylorWilesSystems.Tc
end
section

open Polynomial Matrix Finset Module

namespace TameTaylorWilesSystems.Tc
variable {K : Type} [Field K] {a : ℕ}

theorem core {ι : Type} [Fintype ι] [DecidableEq ι] (A N : Matrix (Fin a) (Fin a) K) (c : K)
    (s : K[X]) (hN : N ^ a = 0) (hAN : A * N = aeval N (C c * X + X ^ 2 * s) * A) (g : ι → K[X])
    (hcop : ∀ k, ∀ i j, i ≠ j → IsCoprime ((g i).comp (C (c ^ k) * X)) (g j))
    (h0 : aeval A (∏ i, g i) = 0) (n : ι → ℕ) (hn : ∀ i, a ≤ (aeval A (g i)).rank + n i) (j : ℕ) :
    (N ^ j).rank ≤ ∑ i, (n i - j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h1 : (1 : Matrix (Fin a) (Fin a) K) = 0 := by simpa using h0
    have : N ^ j = 0 := by rw [← mul_one (N ^ j), h1, mul_zero]
    rw [this, Matrix.rank_zero]; exact Nat.zero_le _
  · have hpw : Pairwise fun i j => IsCoprime (g i) (g j) := fun i j hij => by
      simpa using hcop 0 i j hij
    obtain ⟨e, he1, he2, he3⟩ := proj A g hpw h0
    have hoff := fun k i j (hij : i ≠ j) => offdiag A N c s hN hAN g e hcop he3 a k (by omega) i j hij
    have hidem : ∀ i, aeval A (e i) * aeval A (e i) = aeval A (e i) := by
      intro i
      have : aeval A (e i) * ∑ j, aeval A (e j) = aeval A (e i) := by rw [he1, mul_one]
      rwa [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => he2 i j (Ne.symm hji)) (by simp)] at this
    have hcomm : ∀ k i, N ^ k * aeval A (e i) = aeval A (e i) * N ^ k := by
      intro k i
      have h1 : N ^ k * aeval A (e i) = aeval A (e i) * N ^ k * aeval A (e i) := by
        conv_lhs => rw [← one_mul (N ^ k), ← he1, Finset.sum_mul, Finset.sum_mul]
        rw [Finset.sum_eq_single i (fun j _ hji => hoff k j i hji) (by simp)]
      have h2 : aeval A (e i) * N ^ k = aeval A (e i) * N ^ k * aeval A (e i) := by
        conv_lhs => rw [← mul_one (aeval A (e i) * N ^ k), ← he1, Finset.mul_sum]
        rw [Finset.sum_eq_single i (fun j _ hji => hoff k i j (Ne.symm hji)) (by simp)]
      rw [h1, ← h2]
    have hsum : N ^ j = ∑ i, N ^ j * aeval A (e i) := by rw [← Finset.mul_sum, he1, mul_one]
    rw [hsum]
    refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := nil_rank N (aeval A (e i)) (hidem i) (by simpa using hcomm 1 i) hN j
    have h2 := Matrix.rank_add_rank_le_card_of_mul_eq_zero (he3 i)
    have h3 := hn i
    simp only [Fintype.card_fin] at h2
    omega
end TameTaylorWilesSystems.Tc
end
section

open Polynomial Matrix Finset IsLocalRing

namespace TameTaylorWilesSystems.Tc
variable {F : Type} [Field F] (V : ValuationSubring F)

noncomputable def lift (z : F) : V := by
  classical exact if h : ∃ α : V, (α : F) = z then h.choose else 0

theorem lift_spec {z : F} (h : ∃ α : V, (α : F) = z) : (lift V z : F) = z := by
  classical
  unfold lift; simp only [dif_pos h]; exact h.choose_spec

theorem lift_coe (α : V) : lift V α = α := Subtype.ext (lift_spec V ⟨α, rfl⟩)

theorem root_mem {a : ℕ} (Φ : Matrix (Fin a) (Fin a) V) {z : F}
    (hz : z ∈ (Φ.map (algebraMap V F)).charpoly.roots) : ∃ α : V, (α : F) = z := by
  have hz' : aeval z Φ.charpoly = 0 := by
    have := (mem_roots (Matrix.charpoly_monic _).ne_zero).1 hz
    rw [Matrix.charpoly_map, IsRoot, eval_map] at this
    rwa [aeval_def]
  have hi : IsIntegral V z := ⟨Φ.charpoly, Matrix.charpoly_monic _, by rwa [← aeval_def]⟩
  obtain ⟨α, hα⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨α, hα⟩

theorem charpoly_lift [IsAlgClosed F] {a : ℕ} (Φ : Matrix (Fin a) (Fin a) V) :
    Φ.charpoly = (((Φ.map (algebraMap V F)).charpoly.roots.map (lift V)).map fun α => X - C α).prod := by
  apply map_injective (algebraMap V F) (IsFractionRing.injective V F)
  rw [← Matrix.charpoly_map, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
    (IsAlgClosed.card_roots_eq_natDegree)]
  congr 1
  refine Multiset.map_congr rfl fun z hz => ?_
  simp only [Function.comp, Polynomial.map_sub, map_X, map_C]
  congr 2
  exact (lift_spec V (root_mem V Φ hz)).symm

theorem res_roots [IsAlgClosed F] {a : ℕ} {κ : Type} [Fintype κ] (Φ : Matrix (Fin a) (Fin a) V)
    (w : κ → V) (blk : Fin a → κ)
    (hχ : (Φ.map (residue V)).charpoly = ∏ x, (X - C (residue V (w (blk x))))) :
    (Φ.map (algebraMap V F)).charpoly.roots.map (fun z => residue V (lift V z)) =
      univ.val.map fun x => residue V (w (blk x)) := by
  have hR : ((univ.val.map fun x => residue V (w (blk x))).map (fun y => X - C y)).prod =
      ∏ x, (X - C (residue V (w (blk x)))) := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  have hL : (((Φ.map (algebraMap V F)).charpoly.roots.map (fun z => residue V (lift V z))).map
      (fun y => X - C y)).prod = (Φ.map (residue V)).charpoly := by
    rw [Matrix.charpoly_map Φ (residue V), charpoly_lift V Φ, Polynomial.map_multiset_prod,
      Multiset.map_map, Multiset.map_map, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro z _; simp
  have := congrArg roots (hL.trans (hχ.trans hR.symm))
  rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
end TameTaylorWilesSystems.Tc
end
section

open Polynomial Matrix Finset IsLocalRing
open scoped Classical

namespace TameTaylorWilesSystems.Tc
variable {F : Type} [Field F] (V : ValuationSubring F) {a : ℕ} {κ : Type}

noncomputable def cls (Φ : Matrix (Fin a) (Fin a) V) (w : κ → V) (i : κ) : Multiset F :=
  (Φ.map (algebraMap V F)).charpoly.roots.filter fun z => residue V (lift V z) = residue V (w i)

theorem res_inj {w : κ → V} (hw : ∀ i j, i ≠ j → IsUnit (w i - w j)) {i j : κ}
    (h : residue V (w i) = residue V (w j)) : i = j := by
  by_contra hij
  have hm : w i - w j ∈ maximalIdeal V := by
    rw [← residue_eq_zero_iff, map_sub, h, sub_self]
  exact (mem_maximalIdeal _).mp hm (hw i j hij)

theorem card_cls [Fintype κ] [DecidableEq κ] [IsAlgClosed F] (Φ : Matrix (Fin a) (Fin a) V) (w : κ → V) (blk : Fin a → κ)
    (hw : ∀ i j, i ≠ j → IsUnit (w i - w j))
    (hχ : (Φ.map (residue V)).charpoly = ∏ x, (X - C (residue V (w (blk x))))) (i : κ) :
    Multiset.card (cls V Φ w i) = #{x | blk x = i} := by
  have e1 : Multiset.card (cls V Φ w i) = Multiset.card
      (((Φ.map (algebraMap V F)).charpoly.roots.map fun z => residue V (lift V z)).filter
        (· = residue V (w i))) := by
    rw [Multiset.filter_map, Multiset.card_map]; rfl
  rw [e1, res_roots V Φ w blk hχ, Multiset.filter_map, Multiset.card_map, Finset.card_def,
    Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro x _
  exact ⟨fun h => res_inj V hw h, fun h => by simp [h]⟩

theorem sum_cls [Fintype κ] [IsAlgClosed F] (Φ : Matrix (Fin a) (Fin a) V) (w : κ → V) (blk : Fin a → κ)
    (hw : ∀ i j, i ≠ j → IsUnit (w i - w j))
    (hχ : (Φ.map (residue V)).charpoly = ∏ x, (X - C (residue V (w (blk x))))) :
    ∑ i, cls V Φ w i = (Φ.map (algebraMap V F)).charpoly.roots := by
  refine Multiset.ext' fun z => ?_
  rw [Multiset.count_sum']
  simp only [cls, Multiset.count_filter]
  by_cases hz : z ∈ (Φ.map (algebraMap V F)).charpoly.roots
  · have h1 : residue V (lift V z) ∈ univ.val.map fun x => residue V (w (blk x)) := by
      rw [← res_roots V Φ w blk hχ]; exact Multiset.mem_map_of_mem _ hz
    obtain ⟨x, _, hx⟩ := Multiset.mem_map.1 h1
    rw [Finset.sum_eq_single (blk x)]
    · simp [hx]
    · intro i _ hi
      rw [if_neg]
      intro h; exact hi (res_inj V hw (h.symm.trans hx.symm))
    · simp
  · rw [Multiset.count_eq_zero.mpr hz]; simp

theorem prod_cls [Fintype κ] [IsAlgClosed F] (Φ : Matrix (Fin a) (Fin a) V) (w : κ → V) (blk : Fin a → κ)
    (hw : ∀ i j, i ≠ j → IsUnit (w i - w j))
    (hχ : (Φ.map (residue V)).charpoly = ∏ x, (X - C (residue V (w (blk x))))) :
    ∏ i, ((cls V Φ w i).map fun z => X - C z).prod = (Φ.map (algebraMap V F)).charpoly := by
  have h : ∀ s : Finset κ, ∏ i ∈ s, ((cls V Φ w i).map fun z => X - C z).prod =
      ((∑ i ∈ s, cls V Φ w i).map fun z => X - C z).prod := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, Multiset.map_add, Multiset.prod_add]
  rw [h, sum_cls V Φ w blk hw hχ]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
    IsAlgClosed.card_roots_eq_natDegree
end TameTaylorWilesSystems.Tc
end
section

open Polynomial Matrix Finset IsLocalRing
open scoped Classical

namespace TameTaylorWilesSystems.Tc
variable {F : Type} [Field F] (V : ValuationSubring F) {a : ℕ} {κ : Type}

theorem mem_cls_of_eval {Φ : Matrix (Fin a) (Fin a) V} {w : κ → V} {l : κ} {y : F}
    (h : aeval y (((cls V Φ w l).map fun z => X - C z).prod) = 0) : y ∈ cls V Φ w l := by
  rw [coe_aeval_eq_eval, eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at h
  obtain ⟨y', hy', e⟩ := Multiset.mem_map.1 h
  have : y = y' := by simpa [sub_eq_zero] using e
  rwa [this]

theorem cop [IsAlgClosed F] (Φ : Matrix (Fin a) (Fin a) V) (w : κ → V)
    (hw : ∀ i j, i ≠ j → IsUnit (w i - w j)) (q' : V) (hq : q' - 1 ∈ maximalIdeal V) (k : ℕ)
    (i j : κ) (hij : i ≠ j) :
    IsCoprime ((((cls V Φ w i).map fun z => X - C z).prod).comp (C ((q' : F) ^ k) * X))
      (((cls V Φ w j).map fun z => X - C z).prod) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := F) (K := F)]
  intro z
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [aeval_comp] at h1
  have e : aeval z (C ((q' : F) ^ k) * X) = (q' : F) ^ k * z := by simp
  rw [e] at h1
  have hi := Multiset.mem_filter.1 (mem_cls_of_eval V h1)
  have hj := Multiset.mem_filter.1 (mem_cls_of_eval V h2)
  have hl : lift V ((q' : F) ^ k * z) = q' ^ k * lift V z := by
    apply Subtype.ext
    rw [lift_spec V (root_mem V Φ hi.1)]
    push_cast
    rw [lift_spec V (root_mem V Φ hj.1)]
  have hres : residue V q' = 1 := by
    have := (residue_eq_zero_iff _).mpr hq
    rwa [map_sub, map_one, sub_eq_zero] at this
  have := hi.2
  rw [hl, map_mul, map_pow, hres, one_pow, one_mul, hj.2] at this
  exact hij (res_inj V hw this.symm)

theorem rank_cls [IsAlgClosed F] [Fintype κ] [DecidableEq κ] (Φ : Matrix (Fin a) (Fin a) V)
    (w : κ → V) (blk : Fin a → κ) (hw : ∀ i j, i ≠ j → IsUnit (w i - w j))
    (hχ : (Φ.map (residue V)).charpoly = ∏ x, (X - C (residue V (w (blk x))))) (i : κ) :
    a ≤ (aeval (Φ.map (algebraMap V F)) (((cls V Φ w i).map fun z => X - C z).prod)).rank +
      #{x | blk x = i} := by
  have h := le_rank_prod_pow (Φ.map (algebraMap V F)) (cls V Φ w i).toFinset
    (fun z => (cls V Φ w i).count z)
  rw [← Finset.prod_multiset_map_count] at h
  have hs : ∑ z ∈ (cls V Φ w i).toFinset, (Φ.map (algebraMap V F)).charpoly.rootMultiplicity z =
      Multiset.card (cls V Φ w i) := by
    rw [← Multiset.toFinset_sum_count_eq]
    refine sum_congr rfl fun z hz => ?_
    rw [← count_roots, cls, Multiset.count_filter_of_pos]
    exact (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hz)).2
  rw [hs, card_cls V Φ w blk hw hχ] at h
  exact h
end TameTaylorWilesSystems.Tc
end
