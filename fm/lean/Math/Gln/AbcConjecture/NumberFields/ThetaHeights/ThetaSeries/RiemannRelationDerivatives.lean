module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.RiemannRelation
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Derivatives

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private theorem thetaProduct_add_single (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (k : Fin 4) (l : Fin g) :
    thetaProduct (S + Pi.single k {l}) τ a z =
      thetaMoment (l ::ₘ S k) τ (a k) (z k) * ∏ i ∈ Finset.univ.erase k, thetaMoment (S i) τ (a i) (z i) := by
  rw [thetaProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, add_comm, Multiset.singleton_add]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]

theorem hasDerivAt_thetaProduct_line (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (a : Fin 4 → Fin g → ℝ) (z V : Fin 4 → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => thetaProduct S τ a (z + t • V))
      (2 * Real.pi * I * ∑ k, ∑ l, V k l * thetaProduct (S + Pi.single k {l}) τ a z) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => thetaMoment (S i) τ (a i) (z i + t • V i)) (x := 0)
    fun i _ => hasDerivAt_thetaMoment_line (S i) hτ (a i) (z i) (V i) 0
  simp only [zero_smul, add_zero] at h
  refine HasDerivAt.congr_deriv (f := fun t : ℂ => thetaProduct S τ a (z + t • V)) h ?_
  simp only [thetaProduct_add_single, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem hasDerivAt_thetaProduct_dir (S : Fin 4 → Multiset (Fin g)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (c : Fin 4 → ℂ) (j : Fin g) :
    HasDerivAt (fun t : ℂ => thetaProduct S τ a (z + t • fun k => c k • Pi.single j 1))
      (2 * Real.pi * I * ∑ k, c k * thetaProduct (S + Pi.single k {j}) τ a z) 0 := by
  refine (hasDerivAt_thetaProduct_line S hτ a z _).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_eq_single j fun l hl => by simp [Pi.single_eq_of_ne hl]]
  simp

private theorem riemannArgument_add_smul (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) (c : Fin 4 → ℂ) (j : Fin g)
    (t : ℂ) :
    riemannArgument (z + t • fun k => c k • Pi.single j 1) β =
      riemannArgument z β + t • fun k => (∑ m, (riemannMatrix k m : ℂ) * c m) • Pi.single j 1 := by
  funext k l
  show ∑ m, (riemannMatrix k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) +
      ((β l : ℕ) : ℂ) / 2 = (∑ m, (riemannMatrix k m : ℂ) * z m l + ((β l : ℕ) : ℂ) / 2) +
      t * ((∑ m, (riemannMatrix k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)
  have hs : ∑ m, (riemannMatrix k m : ℂ) * (z m l + t * (c m * (Pi.single j (1 : ℂ) : Fin g → ℂ) l)) =
      ∑ m, (riemannMatrix k m : ℂ) * z m l +
        t * ((∑ m, (riemannMatrix k m : ℂ) * c m) * (Pi.single j (1 : ℂ) : Fin g → ℂ) l) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hs]
  ring

private theorem riemannMatrix_symm (i k : Fin 4) : riemannMatrix k i = riemannMatrix i k := by
  fin_cases i <;> fin_cases k <;> simp [riemannMatrix]

private theorem sum_single_mul (i : Fin 4) (f : Fin 4 → ℂ) :
    ∑ k, (Pi.single i 1 : Fin 4 → ℂ) k * f k = f i := by
  rw [Fintype.sum_eq_single i fun k hk => by simp [Pi.single_eq_of_ne hk]]
  simp

private theorem sum_riemannMatrix_mul_single (i k : Fin 4) :
    ∑ m, (riemannMatrix k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m = riemannMatrix i k := by
  simp_rw [mul_comm (riemannMatrix k _ : ℂ)]
  rw [sum_single_mul, riemannMatrix_symm]

theorem thetaProduct_single_eq_sum {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) (i : Fin 4) (j : Fin g) :
    thetaProduct (Pi.single i {j}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      riemannCoefficient a β * ∑ k, (riemannMatrix i k : ℂ) *
        thetaProduct (Pi.single k {j}) τ (riemannShift a α) (riemannArgument z β) := by
  have hL := hasDerivAt_thetaProduct_dir 0 hτ a z (Pi.single i 1) j
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannCoefficient a β *
      thetaProduct 0 τ (riemannShift a α) (riemannArgument (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
        Pi.single j 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannCoefficient a β * (2 * Real.pi * I *
        ∑ k, (∑ m, (riemannMatrix k m : ℂ) * (Pi.single i 1 : Fin 4 → ℂ) m) *
          thetaProduct (0 + Pi.single k {j}) τ (riemannShift a α) (riemannArgument z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    simp only [riemannArgument_add_smul]
    exact hasDerivAt_thetaProduct_dir 0 hτ _ _ _ j
  have e : (fun t : ℂ => thetaProduct 0 τ a (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k • Pi.single j 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannCoefficient a β *
        thetaProduct 0 τ (riemannShift a α) (riemannArgument (z + t • fun k => (Pi.single i 1 : Fin 4 → ℂ) k •
          Pi.single j 1) β) :=
    funext fun t => thetaProduct_eq_sum hτ a _
  rw [e] at hL
  have h := hL.unique hR
  simp only [sum_single_mul, sum_riemannMatrix_mul_single, zero_add] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem thetaProduct_single_add_single_eq_sum {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (a : Fin 4 → Fin g → ℝ) (z : Fin 4 → Fin g → ℂ) (i i' : Fin 4) (j j' : Fin g) :
    thetaProduct (Pi.single i {j} + Pi.single i' {j'}) τ a z = ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2,
      riemannCoefficient a β * ∑ k, ∑ k', (riemannMatrix i k : ℂ) * (riemannMatrix i' k' : ℂ) *
        thetaProduct (Pi.single k {j} + Pi.single k' {j'}) τ (riemannShift a α) (riemannArgument z β) := by
  have hL := hasDerivAt_thetaProduct_dir (Pi.single i {j}) hτ a z (Pi.single i' 1) j'
  have hR : HasDerivAt (fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannCoefficient a β *
      ∑ k, (riemannMatrix i k : ℂ) * thetaProduct (Pi.single k {j}) τ (riemannShift a α)
        (riemannArgument (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β))
      (∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannCoefficient a β * ∑ k, (riemannMatrix i k : ℂ) *
        (2 * Real.pi * I * ∑ k', (∑ m, (riemannMatrix k' m : ℂ) * (Pi.single i' 1 : Fin 4 → ℂ) m) *
          thetaProduct (Pi.single k {j} + Pi.single k' {j'}) τ (riemannShift a α) (riemannArgument z β))) 0 := by
    refine HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    simp only [riemannArgument_add_smul]
    exact hasDerivAt_thetaProduct_dir _ hτ _ _ _ j'
  have e : (fun t : ℂ => thetaProduct (Pi.single i {j}) τ a
      (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1)) =
      fun t : ℂ => ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, riemannCoefficient a β *
        ∑ k, (riemannMatrix i k : ℂ) * thetaProduct (Pi.single k {j}) τ (riemannShift a α)
          (riemannArgument (z + t • fun k => (Pi.single i' 1 : Fin 4 → ℂ) k • Pi.single j' 1) β) :=
    funext fun t => thetaProduct_single_eq_sum hτ a _ i j
  rw [e] at hL
  have h := hL.unique hR
  simp only [sum_single_mul, sum_riemannMatrix_mul_single] at h
  refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end AbcNumberFields.ThetaHeights
