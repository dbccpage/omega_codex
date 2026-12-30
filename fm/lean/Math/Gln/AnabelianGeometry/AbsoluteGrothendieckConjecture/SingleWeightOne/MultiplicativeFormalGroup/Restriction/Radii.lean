import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.BinomialUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  MvPowerSeries Finsupp Filter Topology

noncomputable section

variable {p : ℕ} [hpF : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem inv_k_le (hpK : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (m k : ℕ) (hk : 1 ≤ k) :
    ‖((k : Cp))⁻¹‖ * levelRadius p m ^ k ≤ (p : ℝ) ^ m := by
  have hp : p.Prime := hpF.out
  obtain ⟨v, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k) (by omega) p hp.one_lt.ne'
  have hlt : ‖(p : Cp)‖ < 1 := by
    rw [hpK]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hP1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hnorm : ‖(((p ^ v * c : ℕ) : Cp))⁻¹‖ = (p : ℝ) ^ v := by
    have : (((p ^ v * c : ℕ)) : Cp) = (p : Cp) ^ v * (c : Cp) := by push_cast; ring
    rw [this, norm_inv, norm_mul, norm_pow, norm_natCast_eq_one_of_not_prime_dvd hp hlt hc, hpK, mul_one, inv_pow,
      inv_inv]
  set q : ℕ := p ^ (m + 1) with hq
  have hq0 : (0 : ℝ) < q := by rw [hq]; exact_mod_cast pow_pos hp.pos _
  have hr : levelRadius p m ^ (p ^ v * c) = (p : ℝ) ^ ((-(1 : ℝ) / q) * ((p ^ v * c : ℕ) : ℝ)) := by
    rw [levelRadius, ← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
  rw [hnorm, hr, ← Real.rpow_natCast (p : ℝ) v, ← Real.rpow_add hP0, ← Real.rpow_natCast (p : ℝ) m]
  apply Real.rpow_le_rpow_of_exponent_le hP1.le
  have hk' : ((p ^ v : ℕ) : ℝ) ≤ ((p ^ v * c : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hc))
  have hdiv : (-(1 : ℝ) / q) * ((p ^ v * c : ℕ) : ℝ) = -(((p ^ v * c : ℕ) : ℝ) / q) := by ring
  rw [hdiv]
  rcases le_or_gt v m with hvm | hvm
  · have : 0 ≤ ((p ^ v * c : ℕ) : ℝ) / q := by positivity
    have : (v : ℝ) ≤ m := by exact_mod_cast hvm
    linarith
  · obtain ⟨t, rfl⟩ : ∃ t, v = m + 1 + t := ⟨v - (m + 1), by omega⟩
    have ht : (t : ℝ) + 1 ≤ ((p ^ t : ℕ) : ℝ) := by
      have := Nat.lt_pow_self (n := t) hp.one_lt
      exact_mod_cast this
    have hpow : ((p ^ (m + 1 + t) : ℕ) : ℝ) = q * ((p ^ t : ℕ) : ℝ) := by
      rw [hq]; push_cast; ring
    have h1 : ((p ^ t : ℕ) : ℝ) ≤ ((p ^ (m + 1 + t) * c : ℕ) : ℝ) / q := by
      rw [le_div_iff₀ hq0, mul_comm, ← hpow]
      exact hk'
    push_cast at ht h1 ⊢
    linarith

theorem levelRadius_pos₂ (m : ℕ) : 0 < levelRadius p m :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hpF.out.pos) _)
    (levelRadius_bounds hpF.out m).1

theorem r_lt_one (m : ℕ) : levelRadius p m < 1 := (levelRadius_bounds hpF.out m).2

theorem prod_pow_fin_one_eq_pow (r : ℝ) (t : Fin 1 →₀ ℕ) :
    t.prod (fun (_ : Fin 1) (k : ℕ) => r ^ k) = r ^ (t 0) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero r), Fin.prod_univ_one]

theorem log1_gauss (hpK : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (m : ℕ) :
    polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p m) (mulFormalLog (Cp := Cp)) ≤ (p : ℝ) ^ m := by
  refine polyradiusGaussNorm_le_of_forall_le (by positivity) fun t => ?_
  rw [prod_pow_fin_one_eq_pow, mulFormalLog_coeff]
  split_ifs with h
  · simp only [norm_zero, zero_mul]; positivity
  · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, ← norm_inv]
    exact inv_k_le hpK m (t 0) (Nat.one_le_iff_ne_zero.2 h)

theorem X_restr (r : ℝ) (i : Fin S.g) :
    IsRestricted (fun _ : Fin S.g => r) (X i : S.PS) := by
  rw [X_def]
  exact isRestricted_monomial _ _ _

theorem X_gauss {r : ℝ} (hr : 0 < r) (i : Fin S.g) :
    polyradiusGaussNorm (fun _ : Fin S.g => r) (X i : S.PS) ≤ r := by
  classical
  refine polyradiusGaussNorm_le_of_forall_le hr.le fun t => ?_
  rw [coeff_X]
  split_ifs with h
  · subst h; simp
  · simp only [norm_zero, zero_mul]; exact hr.le

theorem log_restr (m : ℕ) (i : Fin S.g) :
    IsRestricted (fun _ : Fin S.g => levelRadius p m) (logOnePlusVar S i) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => levelRadius p m) (logOnePlusVar S i) ≤ (p : ℝ) ^ m := by
  have hr := levelRadius_pos₂ (p := p) m
  have hL : IsRestricted (fun _ : Fin 1 => levelRadius p m) (mulFormalLog (Cp := Cp)) :=
    mulFormalLog_mem S.norm_p _ (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.levelRadius_mem_admissibleNormRadii p S.norm_p m)
  obtain ⟨h1, h2⟩ := subst_gauss (fun _ : Fin 1 => levelRadius p m) (fun _ => hr)
    (fun _ : Fin S.g => levelRadius p m) (fun _ => hr) (a := fun _ : Fin 1 => (X i : S.PS))
    (fun _ => constantCoeff_X i) (fun _ => X_restr S _ i) (fun _ => X_gauss S hr i) hL
  exact ⟨h1, h2.trans (log1_gauss S.norm_p m)⟩

theorem polyradiusGaussNorm_C_mul₂ {g : ℕ} (rh : Fin g → ℝ) (c : Cp) {f : MvPowerSeries (Fin g) Cp}
    (hf : IsRestricted rh f) (hrh : ∀ i, 0 < rh i) :
    polyradiusGaussNorm rh (C c * f) = ‖c‖ * polyradiusGaussNorm rh f := by
  rw [polyradiusGaussNorm_mul hrh (isRestricted_C rh c) hf]
  congr 1
  refine le_antisymm (polyradiusGaussNorm_le_of_forall_le (norm_nonneg _) fun t => ?_) ?_
  · rw [coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  · have := norm_coeff_mul_le_polyradiusGaussNorm (isRestricted_C rh c) 0
    simpa using this

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
