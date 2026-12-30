import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix

noncomputable section

section Deg

variable {g : ℕ}

theorem multiIndexTotalDegree_add_eq (a b : Fin g →₀ ℕ) : multiIndexTotalDegree (a + b) = multiIndexTotalDegree a + multiIndexTotalDegree b := by
  unfold multiIndexTotalDegree
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem multiIndexTotalDegree_eq_zero_imp_eq_zero {a : Fin g →₀ ℕ} (h : multiIndexTotalDegree a = 0) : a = 0 := by
  ext i
  rw [Finsupp.coe_zero, Pi.zero_apply]
  unfold multiIndexTotalDegree at h
  rw [Finsupp.sum] at h
  by_cases hi : i ∈ a.support
  · exact Nat.eq_zero_of_le_zero
      (h ▸ Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi)
  · exact Finsupp.notMem_support_iff.1 hi

end Deg

section Lift

variable {K : Type*} [Field K] [CharZero K] {g R : ℕ}

def eulerPlusMatrixEnd (i0 : Fin g) (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) K)) :
    Module.End K (Fin R → MvPowerSeries (Fin g) K) where
  toFun v r := X i0 * pderiv (R := K) i0 (v r) + (A *ᵥ v) r
  map_add' v w := by
    funext r
    simp only [Pi.add_apply, map_add, Matrix.mulVec_add, mul_add]
    ring
  map_smul' c v := by
    funext r
    simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mulVec_smul, smul_add]
    rw [(pderiv (R := K) i0).map_smul, mul_smul_comm]

theorem eulerPlusMatrixEnd_apply (i0 : Fin g) (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) K))
    (v : Fin R → MvPowerSeries (Fin g) K) (r : Fin R) :
    eulerPlusMatrixEnd i0 A v r = X i0 * pderiv (R := K) i0 (v r) + (A *ᵥ v) r := rfl

def vanishingToDegree (K : Type*) [Field K] (g R k : ℕ) : Submodule K (Fin R → MvPowerSeries (Fin g) K) where
  carrier := {v | ∀ r (I : Fin g →₀ ℕ), multiIndexTotalDegree I ≤ k → coeff I (v r) = 0}
  add_mem' {a b} ha hb r I hI := by
    rw [Pi.add_apply, map_add, ha r I hI, hb r I hI, add_zero]
  zero_mem' r I _ := by simp
  smul_mem' c v hv r I hI := by
    rw [Pi.smul_apply, map_smul, hv r I hI, smul_zero]

theorem vanishingToDegree_anti {k j : ℕ} (h : k ≤ j) : vanishingToDegree K g R j ≤ vanishingToDegree K g R k :=
  fun _ hv r I hI => hv r I (hI.trans h)

theorem coeff_X_mul_pderiv₃ (i : Fin g) (f : MvPowerSeries (Fin g) K) (I : Fin g →₀ ℕ) :
    coeff I (X i * pderiv (R := K) i f) = (I i : K) * coeff I f := by
  rw [X, coeff_monomial_mul]
  split_ifs with h
  · rw [one_mul, coeff_pderiv, tsub_add_cancel_of_le h]
    have h1 : 1 ≤ I i := by
      have := h i
      rwa [Finsupp.single_eq_same] at this
    have e : (((I - Finsupp.single i 1 : Fin g →₀ ℕ) i : ℕ) : K) + 1 = (I i : K) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
    rw [e, mul_comm]
  · have h0 : I i = 0 := by
      by_contra hne
      apply h
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 hne
    rw [h0, Nat.cast_zero, zero_mul]

theorem eulerPlusMatrixEnd_Mk (i0 : Fin g) (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) K)) (k : ℕ) :
    ∀ v ∈ vanishingToDegree K g R k, eulerPlusMatrixEnd i0 A v ∈ vanishingToDegree K g R k := by
  intro v hv r I hI
  rw [eulerPlusMatrixEnd_apply, map_add, coeff_X_mul_pderiv₃, hv r I hI, mul_zero, zero_add]
  show coeff I (∑ j, A r j * v j) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  have hd : multiIndexTotalDegree q.2 ≤ k := by
    have := multiIndexTotalDegree_add_eq q.1 q.2
    rw [hq'] at this
    omega
  rw [hv j q.2 hd, mul_zero]

theorem aeval_apply_mem_of_invariant_submodule {M : Type*} [AddCommGroup M] [Module K M] (Θ : Module.End K M)
    (N : Submodule K M) (hΘ : ∀ v ∈ N, Θ v ∈ N) (P : Polynomial K) :
    ∀ v ∈ N, Polynomial.aeval Θ P v ∈ N := by
  induction P using Polynomial.induction_on with
  | C a =>
    intro v hv
    rw [Polynomial.aeval_C, Module.algebraMap_end_apply]
    exact N.smul_mem a hv
  | add p q hp hq =>
    intro v hv
    rw [map_add, LinearMap.add_apply]
    exact N.add_mem (hp v hv) (hq v hv)
  | monomial n a h =>
    intro v hv
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, Polynomial.aeval_X]
    exact h _ (hΘ v hv)

theorem exists_eigenvector_lift_eulerPlusMatrixEnd (i0 : Fin g) (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) K))
    (V : Submodule K (Fin R → MvPowerSeries (Fin g) K)) (hV : ∀ v ∈ V, eulerPlusMatrixEnd i0 A v ∈ V)
    (hN : ∀ k, ∃ N : ℕ, ∀ v ∈ V, Polynomial.aeval (eulerPlusMatrixEnd i0 A)
      (∏ w ∈ Finset.range (N + 1), (Polynomial.X - Polynomial.C (w : K))) v ∈ vanishingToDegree K g R k)
    (a : ℕ) (v0 : Fin R → MvPowerSeries (Fin g) K) (hv0 : v0 ∈ V)
    (h0 : eulerPlusMatrixEnd i0 A v0 - (a : K) • v0 ∈ vanishingToDegree K g R 0) :
    ∃ v, v - v0 ∈ vanishingToDegree K g R 0 ∧ eulerPlusMatrixEnd i0 A v = (a : K) • v := by
  classical
  set Θ := eulerPlusMatrixEnd i0 A with hΘdef
  choose N hN using hN
  have hMk : ∀ k, ∀ v ∈ vanishingToDegree K g R k, Θ v ∈ vanishingToDegree K g R k := eulerPlusMatrixEnd_Mk i0 A
  set P : ℕ → Polynomial K := fun k =>
    ∏ w ∈ Finset.range (N k + a + 1), (Polynomial.X - Polynomial.C (w : K)) with hPdef
  set Q : ℕ → Polynomial K := fun k =>
    ∏ w ∈ (Finset.range (N k + a + 1)).erase a, (Polynomial.X - Polynomial.C (w : K)) with hQdef
  have haP : ∀ k, a ∈ Finset.range (N k + a + 1) := fun k => Finset.mem_range.2 (by omega)
  have hPQ : ∀ k, P k = (Polynomial.X - Polynomial.C (a : K)) * Q k := fun k =>
    (Finset.mul_prod_erase _ (fun w : ℕ => Polynomial.X - Polynomial.C (w : K)) (haP k)).symm
  have hQa : ∀ k, (Q k).eval (a : K) ≠ 0 := by
    intro k
    rw [hQdef, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro h
    exact (Finset.mem_erase.1 hw).1 (Nat.cast_injective h).symm
  have hP : ∀ k, ∀ v ∈ V, Polynomial.aeval Θ (P k) v ∈ vanishingToDegree K g R k := by
    intro k v hv
    have e : P k = (∏ w ∈ Finset.Ico (N k + 1) (N k + a + 1),
        (Polynomial.X - Polynomial.C (w : K))) *
        ∏ w ∈ Finset.range (N k + 1), (Polynomial.X - Polynomial.C (w : K)) := by
      rw [hPdef, mul_comm]
      exact (Finset.prod_range_mul_prod_Ico _ (by omega)).symm
    rw [e, map_mul, Module.End.mul_apply]
    exact aeval_apply_mem_of_invariant_submodule Θ _ (hMk k) _ _ (hN k v hv)
  let step : ℕ → (Fin R → MvPowerSeries (Fin g) K) → (Fin R → MvPowerSeries (Fin g) K) :=
    fun k s => ((Q k).eval (a : K))⁻¹ • Polynomial.aeval Θ (Q k) s
  let seq : ℕ → (Fin R → MvPowerSeries (Fin g) K) := fun k => Nat.rec v0 (fun k s => step (k + 1) s) k
  have hseq0 : seq 0 = v0 := rfl
  have hseqS : ∀ k, seq (k + 1) = step (k + 1) (seq k) := fun k => rfl
  have hstep : ∀ k s, s ∈ V → Θ s - (a : K) • s ∈ vanishingToDegree K g R k →
      step (k + 1) s ∈ V ∧ Θ (step (k + 1) s) - (a : K) • step (k + 1) s ∈ vanishingToDegree K g R (k + 1) ∧
      step (k + 1) s - s ∈ vanishingToDegree K g R k := by
    intro k s hs hks
    set c := ((Q (k + 1)).eval (a : K))⁻¹ with hc
    set y := Polynomial.aeval Θ (Q (k + 1)) s with hy
    have hstep_eq : step (k + 1) s = c • y := rfl
    have hPy : Polynomial.aeval Θ (P (k + 1)) s = Θ y - (a : K) • y := by
      rw [hPQ, map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply, Polynomial.aeval_X,
        Polynomial.aeval_C, Module.algebraMap_end_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep_eq]
      exact V.smul_mem c (aeval_apply_mem_of_invariant_submodule Θ V hV _ s hs)
    · rw [hstep_eq, map_smul, smul_comm (a : K) c y, ← smul_sub, ← hPy]
      exact (vanishingToDegree K g R (k + 1)).smul_mem c (hP (k + 1) s hs)
    · obtain ⟨S, hS⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (a : K)) (p := Q (k + 1))
      have hce : c * (Q (k + 1)).eval (a : K) = 1 := inv_mul_cancel₀ (hQa (k + 1))
      have e1 : step (k + 1) s - s = c • (y - ((Q (k + 1)).eval (a : K)) • s) := by
        rw [hstep_eq, smul_sub, smul_smul, hce, one_smul]
      have e2 : y - ((Q (k + 1)).eval (a : K)) • s =
          Polynomial.aeval Θ (Q (k + 1) - Polynomial.C ((Q (k + 1)).eval (a : K))) s := by
        rw [map_sub, LinearMap.sub_apply, Polynomial.aeval_C, Module.algebraMap_end_apply]
      have e3 : Polynomial.aeval Θ (Q (k + 1) - Polynomial.C ((Q (k + 1)).eval (a : K))) s =
          Polynomial.aeval Θ S (Θ s - (a : K) • s) := by
        rw [hS, mul_comm, map_mul, Module.End.mul_apply, map_sub, LinearMap.sub_apply,
          Polynomial.aeval_X, Polynomial.aeval_C, Module.algebraMap_end_apply]
      rw [e1, e2, e3]
      exact (vanishingToDegree K g R k).smul_mem c (aeval_apply_mem_of_invariant_submodule Θ _ (hMk k) S _ hks)
  have hA : ∀ k, seq k ∈ V ∧ Θ (seq k) - (a : K) • seq k ∈ vanishingToDegree K g R k := by
    intro k
    induction k with
    | zero => exact ⟨hv0, h0⟩
    | succ k ih =>
      rw [hseqS]
      exact ⟨(hstep k _ ih.1 ih.2).1, (hstep k _ ih.1 ih.2).2.1⟩
  have hB : ∀ k, seq (k + 1) - seq k ∈ vanishingToDegree K g R k := by
    intro k
    rw [hseqS]
    exact (hstep k _ (hA k).1 (hA k).2).2.2
  have hcauchy : ∀ k j, k ≤ j → seq j - seq k ∈ vanishingToDegree K g R k := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ j hkj ih =>
      have e : seq (j + 1) - seq k = (seq (j + 1) - seq j) + (seq j - seq k) := by abel
      rw [e]
      exact add_mem (vanishingToDegree_anti hkj (hB j)) ih
  let vinf : Fin R → MvPowerSeries (Fin g) K :=
    fun r => (fun I => coeff I (seq (multiIndexTotalDegree I) r) : MvPowerSeries (Fin g) K)
  have hvc : ∀ r I, coeff I (vinf r) = coeff I (seq (multiIndexTotalDegree I) r) := fun r I => rfl
  have hlim : ∀ k, vinf - seq k ∈ vanishingToDegree K g R k := by
    intro k r I hI
    rw [Pi.sub_apply, map_sub, hvc]
    have h := hcauchy (multiIndexTotalDegree I) k hI r I le_rfl
    rw [Pi.sub_apply, map_sub, sub_eq_zero] at h
    rw [h, sub_self]
  refine ⟨vinf, by simpa [hseq0] using hlim 0, ?_⟩
  funext r
  ext I
  set k := multiIndexTotalDegree I
  have h1 : Θ vinf - (a : K) • vinf - (Θ (seq k) - (a : K) • seq k) ∈ vanishingToDegree K g R k := by
    have e : Θ vinf - (a : K) • vinf - (Θ (seq k) - (a : K) • seq k) =
        Θ (vinf - seq k) - (a : K) • (vinf - seq k) := by
      rw [map_sub, smul_sub]; abel
    rw [e]
    exact sub_mem (hMk k _ (hlim k)) ((vanishingToDegree K g R k).smul_mem _ (hlim k))
  have h2 := add_mem h1 (hA k).2
  rw [sub_add_cancel] at h2
  have h3 := h2 r I le_rfl
  rw [Pi.sub_apply, map_sub, sub_eq_zero] at h3
  exact h3

theorem exists_isUnit_matrix_lift_eigenbasis (i0 : Fin g) (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) K))
    (V : Submodule K (Fin R → MvPowerSeries (Fin g) K)) (hV : ∀ v ∈ V, eulerPlusMatrixEnd i0 A v ∈ V)
    (hN : ∀ k, ∃ N : ℕ, ∀ v ∈ V, Polynomial.aeval (eulerPlusMatrixEnd i0 A)
      (∏ w ∈ Finset.range (N + 1), (Polynomial.X - Polynomial.C (w : K))) v ∈ vanishingToDegree K g R k)
    (g0 : Matrix (Fin R) (Fin R) K) (ks : Fin R → ℕ) (hg0 : IsUnit g0)
    (hA0 : A.map constantCoeff * g0 = g0 * Matrix.diagonal (fun i => (ks i : K)))
    (hcol : ∀ j, (fun r => C (g0 r j)) ∈ V) :
    ∃ G : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) K), IsUnit G ∧
      G.map (fun f => X i0 * pderiv (R := K) i0 f) + A * G =
        G * Matrix.diagonal (fun i => ((ks i : ℕ) : MvPowerSeries (Fin g) K)) := by
  classical
  let v0 : Fin R → Fin R → MvPowerSeries (Fin g) K := fun j r => C (g0 r j)
  have h0 : ∀ j, eulerPlusMatrixEnd i0 A (v0 j) - (ks j : K) • v0 j ∈ vanishingToDegree K g R 0 := by
    intro j r I hI
    have hI0 : I = 0 := multiIndexTotalDegree_eq_zero_imp_eq_zero (Nat.le_zero.1 hI)
    subst hI0
    rw [Pi.sub_apply, map_sub, eulerPlusMatrixEnd_apply, map_add, coeff_X_mul_pderiv₃, Pi.smul_apply,
      map_smul]
    simp only [v0, coeff_zero_C, smul_eq_mul]
    show (((0 : Fin g →₀ ℕ) i0 : ℕ) : K) * _ + coeff 0 (∑ l, A r l * C (g0 l j)) - _ = 0
    rw [map_sum]
    have e : ∑ l, coeff (0 : Fin g →₀ ℕ) (A r l * C (g0 l j)) = (A.map constantCoeff * g0) r j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.map_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        constantCoeff_C]
    rw [e, hA0, Matrix.mul_diagonal, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul,
      zero_add, mul_comm, sub_self]
  choose v hv using fun j => exists_eigenvector_lift_eulerPlusMatrixEnd i0 A V hV hN (ks j) _ (hcol j) (h0 j)
  set G : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin g) K) := Matrix.of fun r j => v j r with hG
  have hconst : G.map constantCoeff = g0 := by
    ext r j
    have h := (hv j).1 r 0 (by simp [multiIndexTotalDegree])
    rw [Pi.sub_apply, map_sub, sub_eq_zero, coeff_zero_C] at h
    rw [Matrix.map_apply, hG, Matrix.of_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h]
  refine ⟨G, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
      RingHom.mapMatrix_apply, hconst]
    exact (Matrix.isUnit_iff_isUnit_det g0).1 hg0
  · ext r j
    have h := congrFun (hv j).2 r
    rw [eulerPlusMatrixEnd_apply, Pi.smul_apply] at h
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hG, Matrix.of_apply]
    have e : (∑ l, A r l * v j l) = (A *ᵥ v j) r := rfl
    rw [e, h, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]

end Lift

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
