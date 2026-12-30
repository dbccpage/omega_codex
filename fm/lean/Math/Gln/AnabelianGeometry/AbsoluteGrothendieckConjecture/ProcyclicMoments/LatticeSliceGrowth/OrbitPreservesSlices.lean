import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.OrbitEstimates

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] {μ : Dist p (Lat p ι)} {Ψ : Module.End ℤ_[p] (Lat p ι)}
  {s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]} {k C₀ : ℕ}

theorem norm_sub_le_iff_of_norm_sub_le {a b c : ℤ_[p]} {r : ℝ} (h : ‖a - b‖ ≤ r) : ‖a - c‖ ≤ r ↔ ‖b - c‖ ≤ r := by
  constructor
  · intro h'
    have e : b - c = -(a - b) + (a - c) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h')
    rw [norm_neg]; exact h
  · intro h'
    have e : a - c = (a - b) + (b - c) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')

theorem pow_apply_mem_formCongruentOneSet (hD : LatticePassData p μ Ψ s s'' k C₀) {y : Lat p ι} (hy : y ∈ FormCongruentOneSet p s k) (j : ℕ) :
    (Ψ ^ j) y ∈ FormCongruentOneSet p s k := by
  obtain ⟨-, -, -, -, -, -, hgr⟩ := hD
  have h1 := (hgr y hy j).1
  show ‖s ((Ψ ^ j) y) - 1‖ ≤ _
  have h2 : ‖s ((Ψ ^ j) y) - s y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    refine h1.trans ?_
    calc ‖(j : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 1)) ≤ 1 * (p : ℝ) ^ (-(k : ℤ)) :=
          mul_le_mul (PadicInt.norm_le_one _) (zpow_le (by omega)) (prime_zpow_pos _).le zero_le_one
      _ = _ := one_mul _
  exact (norm_sub_le_iff_of_norm_sub_le h2).2 hy

theorem pc1_sig (hD : LatticePassData p μ Ψ s s'' k C₀) {y : Lat p ι} (hy : y ∈ FormCongruentOneSet p s k) (τ τ' : ℕ) :
    ‖s ((Ψ ^ τ) y) - s ((Ψ ^ τ') y)‖ ≤ ‖(τ : ℤ_[p]) - τ'‖ * (p : ℝ) ^ (-((k : ℤ) + 1)) ∧
    ‖s'' ((Ψ ^ τ) y) - s'' ((Ψ ^ τ') y)‖ = ‖(τ : ℤ_[p]) - τ'‖ * (p : ℝ) ^ (-(C₀ : ℤ)) := by
  wlog h : τ' ≤ τ generalizing τ τ'
  · obtain ⟨h1, h2⟩ := this τ' τ (by omega)
    rw [norm_sub_rev, norm_sub_rev (τ' : ℤ_[p])] at h1
    rw [norm_sub_rev, norm_sub_rev (τ' : ℤ_[p])] at h2
    exact ⟨h1, h2⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hz := pow_apply_mem_formCongruentOneSet hD hy τ'
  obtain ⟨-, -, -, -, -, -, hgr⟩ := hD
  have e : (Ψ ^ (τ' + d)) y = (Ψ ^ d) ((Ψ ^ τ') y) := by rw [add_comm, pow_add]; rfl
  have ed : (((τ' + d : ℕ)) : ℤ_[p]) - τ' = (d : ℤ_[p]) := by push_cast; ring
  rw [e, ed]
  exact hgr _ hz d

theorem norm_form_pow_apply_sub_le (hD : LatticePassData p μ Ψ s s'' k C₀) (e₁ : Lat p ι) (he : s e₁ = 1) (τ : ℕ) (y : Lat p ι) :
    ‖s ((Ψ ^ τ) y) - s y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧ ‖s'' ((Ψ ^ τ) y) - s'' y‖ ≤ (p : ℝ) ^ (-(C₀ : ℤ)) := by
  constructor
  · have := pc1_lin_ext (s.comp (Ψ ^ τ) - s) s e₁ he k ((p : ℝ) ^ (-(k : ℤ))) (prime_zpow_pos _).le (fun z hz => by
      have h0 := (pc1_sig hD hz τ 0).1
      simp only [pow_zero, Nat.cast_zero, sub_zero] at h0
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      refine h0.trans ?_
      calc ‖(τ : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 1)) ≤ 1 * (p : ℝ) ^ (-(k : ℤ)) :=
            mul_le_mul (PadicInt.norm_le_one _) (zpow_le (by omega)) (prime_zpow_pos _).le zero_le_one
        _ = _ := one_mul _) y
    simpa using this
  · have := pc1_lin_ext (s''.comp (Ψ ^ τ) - s'') s e₁ he k ((p : ℝ) ^ (-(C₀ : ℤ))) (prime_zpow_pos _).le (fun z hz => by
      have h0 := (pc1_sig hD hz τ 0).2
      simp only [pow_zero, Nat.cast_zero, sub_zero] at h0
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      rw [show (1 : Module.End ℤ_[p] (Lat p ι)) z = z from rfl] at h0
      rw [h0]
      calc ‖(τ : ℤ_[p])‖ * (p : ℝ) ^ (-(C₀ : ℤ)) ≤ 1 * (p : ℝ) ^ (-(C₀ : ℤ)) :=
            mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (prime_zpow_pos _).le
        _ = _ := one_mul _) y
    simpa using this

theorem pc1_coord (hPsi : ∀ (x : Lat p ι) i, ‖Ψ x i - x i‖ < 1) (τ : ℕ) (y : Lat p ι) (i : ι) :
    ‖(Ψ ^ τ) y i - y i‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
  induction τ with
  | zero => simp only [pow_zero]; rw [show (1 : Module.End ℤ_[p] (Lat p ι)) y = y from rfl, sub_self,
      norm_zero]; exact (prime_zpow_pos _).le
  | succ n ih =>
    have e : (Ψ ^ (n + 1)) y i - y i = (Ψ ((Ψ ^ n) y) i - (Ψ ^ n) y i) + ((Ψ ^ n) y i - y i) := by
      rw [pow_succ']; simp only [Module.End.mul_apply]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (pc1_lt_one (hPsi _ i)) ih)

theorem norm_one_add_pow_pow_sub_one_le (hP : NormOneAddPowPowSubOne p) (hk : 2 ≤ k) (β : ℕ) :
    ‖(1 + (p : ℤ_[p]) ^ k) ^ β - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [hP k β hk]
  calc ‖(β : ℤ_[p])‖ * (p : ℝ) ^ (-(k : ℤ)) ≤ 1 * (p : ℝ) ^ (-(k : ℤ)) :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (prime_zpow_pos _).le
    _ = _ := one_mul _

theorem pc1_SL0 (y₀ : ℤ_[p]) : SL p s s'' k C₀ 0 y₀ =
    {y | ‖s y - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ∧ ‖s'' y - y₀‖ ≤ (p : ℝ) ^ (-(C₀ : ℤ))} := by
  ext y; simp [SL]

theorem pc1_Z_iff (hP : NormOneAddPowPowSubOne p) (hD : LatticePassData p μ Ψ s s'' k C₀) (y₀ : ℤ_[p]) (x₀ y : Lat p ι)
    (β τ : ℕ) :
    (1 + (p : ℤ_[p]) ^ k) ^ β • (Ψ ^ τ) y ∈ SL p s s'' k C₀ 0 y₀ ∩ cell p 1 x₀ ↔
      y ∈ SL p s s'' k C₀ 0 y₀ ∩ cell p 1 x₀ := by
  obtain ⟨e₁, e₂, he₁, -, -, -⟩ := hD.2.2.2.2.2.1
  have hPsi := hD.2.1
  have hC2 := hD.2.2.2.1
  have hCk := hD.2.2.2.2.1
  have hk : 2 ≤ k := by omega
  set b : ℤ_[p] := 1 + (p : ℤ_[p]) ^ k
  set v := (Ψ ^ τ) y
  have hbb := norm_one_add_pow_pow_sub_one_le (p := p) hP hk β
  obtain ⟨c1, c2⟩ := norm_form_pow_apply_sub_le hD e₁ he₁ τ y
  have hks : (p : ℝ) ^ (-(k : ℤ)) ≤ (p : ℝ) ^ (-(1 : ℤ)) := zpow_le (by omega)
  have hkc : (p : ℝ) ^ (-(k : ℤ)) ≤ (p : ℝ) ^ (-(C₀ : ℤ)) := zpow_le (by omega)
  have d1 : ‖s (b ^ β • v) - s y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    have e : s (b ^ β • v) - s y = (b ^ β - 1) * s v + (s v - s y) := by
      rw [map_smul, smul_eq_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ c1)
    rw [norm_mul]
    calc ‖b ^ β - 1‖ * ‖s v‖ ≤ (p : ℝ) ^ (-(k : ℤ)) * 1 :=
          mul_le_mul hbb (PadicInt.norm_le_one _) (norm_nonneg _) (prime_zpow_pos _).le
      _ = _ := mul_one _
  have d2 : ‖s'' (b ^ β • v) - s'' y‖ ≤ (p : ℝ) ^ (-(C₀ : ℤ)) := by
    have e : s'' (b ^ β • v) - s'' y = (b ^ β - 1) * s'' v + (s'' v - s'' y) := by
      rw [map_smul, smul_eq_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ c2)
    rw [norm_mul]
    calc ‖b ^ β - 1‖ * ‖s'' v‖ ≤ (p : ℝ) ^ (-(k : ℤ)) * 1 :=
          mul_le_mul hbb (PadicInt.norm_le_one _) (norm_nonneg _) (prime_zpow_pos _).le
      _ ≤ _ := by rw [mul_one]; exact hkc
  have d3 : ∀ i, ‖(b ^ β • v) i - y i‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    intro i
    have e : (b ^ β • v) i - y i = (b ^ β - 1) * v i + (v i - y i) := by
      rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (pc1_coord hPsi τ y i))
    rw [norm_mul]
    calc ‖b ^ β - 1‖ * ‖v i‖ ≤ (p : ℝ) ^ (-(k : ℤ)) * 1 :=
          mul_le_mul hbb (PadicInt.norm_le_one _) (norm_nonneg _) (prime_zpow_pos _).le
      _ ≤ _ := by rw [mul_one]; exact hks
  rw [pc1_SL0]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [norm_sub_le_iff_of_norm_sub_le d1, norm_sub_le_iff_of_norm_sub_le d2]
  refine and_congr Iff.rfl ⟨fun h i => ?_, fun h i => ?_⟩
  · exact (norm_sub_le_iff_of_norm_sub_le (d3 i)).1 (h i)
  · exact (norm_sub_le_iff_of_norm_sub_le (d3 i)).2 (h i)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
