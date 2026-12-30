import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.ChangeOfVariablesUnitScaling
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
variable {D : Type} [Fintype D] [DecidableEq D] {𝕜 : Type} [Field 𝕜]

theorem sum_update_mul {j : ℕ} (hj0 : 0 < j) (k : D) (n N : ℕ) [NeZero n] (hn : n = j * N) (F : (D → Fin n) → 𝕜)
    (hF : ∀ c, ¬ j ∣ (c k : ℕ) → F c = 0) :
    ∑ c, F (Function.update c k (c k * Fin.ofNat n j)) = j * ∑ c, F c := by
  let e := Equiv.piSplitAt k (fun _ : D => Fin n)
  have hsymm : ∀ (a : Fin n) (r : {d // d ≠ k} → Fin n), e.symm (a, r) k = a := fun a r => by
    simp [e, Equiv.piSplitAt_symm_apply]
  have key : ∀ p : Fin n × ({d // d ≠ k} → Fin n),
      Function.update (e.symm p) k (e.symm p k * Fin.ofNat n j) = e.symm (p.1 * Fin.ofNat n j, p.2) := fun p => by
    funext d
    rcases eq_or_ne d k with rfl | hd
    · simp [hsymm]
    · simp [Function.update_of_ne hd, e, Equiv.piSplitAt_symm_apply, hd]
  have one : ∀ r : {d // d ≠ k} → Fin n, ∑ a : Fin n, F (e.symm (a * Fin.ofNat n j, r)) = j * ∑ a : Fin n, F (e.symm (a, r)) := by
    intro r
    let g : ℕ → 𝕜 := fun x => if h : x < n then F (e.symm (⟨x, h⟩, r)) else 0
    have h1 : ∀ a : Fin n, F (e.symm (a * Fin.ofNat n j, r)) = g ((j * a) % n) := fun a => by
      have : a * Fin.ofNat n j = ⟨(j * a) % n, Nat.mod_lt _ (NeZero.pos n)⟩ :=
        Fin.ext (by rw [Fin.val_mul, Fin.val_ofNat, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm])
      simp only [g, dif_pos (Nat.mod_lt _ (NeZero.pos n)), this]
    have h2 : ∀ a : Fin n, F (e.symm (a, r)) = g a := fun a => by simp only [g, dif_pos a.isLt]
    have hg : ∀ x, ¬ j ∣ x → g x = 0 := fun x hx => by
      simp only [g]
      split_ifs with h
      · exact hF _ (by rw [hsymm]; exact hx)
      · rfl
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_congr rfl fun a _ => h2 a,
      Fin.sum_univ_eq_sum_range (fun x => g ((j * x) % n)) n, Fin.sum_univ_eq_sum_range g n]
    rw [hn]
    exact sum_range_mul_mod g j hj0 hg N
  calc ∑ c, F (Function.update c k (c k * Fin.ofNat n j))
      = ∑ p, F (Function.update (e.symm p) k (e.symm p k * Fin.ofNat n j)) := (e.symm.sum_comp _).symm
    _ = ∑ p : Fin n × ({d // d ≠ k} → Fin n), F (e.symm (p.1 * Fin.ofNat n j, p.2)) := Finset.sum_congr rfl fun p _ => by rw [key]
    _ = ∑ r, ∑ a, F (e.symm (a * Fin.ofNat n j, r)) := by rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ r, (j : 𝕜) * ∑ a, F (e.symm (a, r)) := Finset.sum_congr rfl fun r _ => one r
    _ = j * ∑ p : Fin n × ({d // d ≠ k} → Fin n), F (e.symm p) := by rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
    _ = j * ∑ c, F c := by rw [e.symm.sum_comp]

theorem scale_j {j : ℕ} (hj : j.Prime) (k : D) : ChV D j 𝕜 (diagonal (Function.update (1 : D → ℚ) k (j : ℚ))) := fun f m₀ hf => by
  have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj.ne_zero
  have hinv : diagonal (Function.update (1 : D → ℚ) k (j : ℚ)⁻¹) * diagonal (Function.update (1 : D → ℚ) k (j : ℚ)) = 1 := by
    rw [scale_mul_scale, inv_mul_cancel₀ hjQ]
    have : Function.update (1 : D → ℚ) k 1 = 1 := by simp
    rw [this]; exact diagonal_one
  have b1 : HasIntegralScaledEntries j (diagonal (Function.update (1 : D → ℚ) k (j : ℚ))) 1 :=
    hasIntegralScaledEntries_scale hj k (by rw [pow_one]; exact_mod_cast jInt_int hj ((j : ℤ) * j))
  have b2 : HasIntegralScaledEntries j (diagonal (Function.update (1 : D → ℚ) k (j : ℚ)⁻¹)) 1 :=
    hasIntegralScaledEntries_scale hj k (by rw [pow_one, mul_inv_cancel₀ hjQ]; simpa using jInt_int hj 1)
  have hg := good_comp hj hf _ _ hinv b1 b2
  refine ⟨m₀ + 1, hg, fun m hm => ?_⟩
  rw [det_scale, padicValRat.self hj.one_lt, zpow_one]
  have hm1 : 1 ≤ m := by omega
  haveI : NeZero (j ^ (2 * m)) := ⟨pow_ne_zero _ hj.ne_zero⟩
  have hμ : ∀ c : D → Fin (j ^ (2 * m)), f (diagonal (Function.update (1 : D → ℚ) k (j : ℚ)) *ᵥ gridPt j m fun d => (c d : ℕ)) =
      f (gridPt j m fun d => ((Function.update c k (c k * Fin.ofNat (j ^ (2 * m)) j) d : Fin _) : ℕ)) := fun c => by
    apply hf.2 m (by omega)
    intro a
    rw [mulVec_diagonal]
    rcases eq_or_ne a k with rfl | ha
    · simp only [Function.update_self, gridPt]
      have hv : ((c a * Fin.ofNat (j ^ (2 * m)) j : Fin _) : ℕ) = ((c a : ℕ) * j) % j ^ (2 * m) := by
        rw [Fin.val_mul, Fin.val_ofNat, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hv]
      have e : (j : ℚ) * (((c a : ℕ) : ℚ) / (j : ℚ) ^ m) = (((c a : ℕ) * j : ℕ) : ℚ) / (j : ℚ) ^ m := by push_cast; ring
      rw [e]; exact jInt_mod hj m _
    · simp only [Function.update_of_ne ha, gridPt, Pi.one_apply, one_mul, sub_self]
      exact jInt_zero j m hj
  have hsupp : ∀ c : D → Fin (j ^ (2 * m)), ¬ j ∣ (c k : ℕ) →
      (j : 𝕜) ^ (-((m : ℤ) * Fintype.card D)) * f (gridPt j m fun d => (c d : ℕ)) = 0 := fun c hc => by
    rw [mul_eq_zero]; right
    by_contra hne
    have := hf.1 _ hne k
    simp only [gridPt] at this
    refine not_jInt_div hj hc (k := m - m₀) (by omega) ?_
    convert this using 1
    have hp : (j : ℚ) ^ m = (j : ℚ) ^ m₀ * (j : ℚ) ^ (m - m₀) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hp]; field_simp
  have hsum : gridSum j (fun q => f (diagonal (Function.update (1 : D → ℚ) k (j : ℚ)) *ᵥ q)) m =
      ∑ c : D → Fin (j ^ (2 * m)), (fun c : D → Fin (j ^ (2 * m)) => (j : 𝕜) ^ (-((m : ℤ) * Fintype.card D)) * f (gridPt j m fun d => (c d : ℕ)))
        (Function.update c k (c k * Fin.ofNat (j ^ (2 * m)) j)) :=
    Finset.sum_congr rfl fun c _ => by simp only []; rw [hμ c]
  rw [hsum, sum_update_mul hj.pos k (j ^ (2 * m)) (j ^ (2 * m - 1)) (by rw [← pow_succ']; congr 1; omega) _ hsupp]
  rfl

end ArtinAllFieldsProofs.AdelicMatrixGridSums
