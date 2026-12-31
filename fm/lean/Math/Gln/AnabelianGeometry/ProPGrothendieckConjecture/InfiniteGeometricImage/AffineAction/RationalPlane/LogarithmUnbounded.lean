import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.BoundedCoefficients

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem eq_zero_of_log_mul_bounded {G : ℂ_[p]⟦X⟧} (hG : G ∈ trB p) (hL : log ℂ_[p] * G ∈ trB p) : G = 0 := by
  by_contra G0
  obtain ⟨C, hC⟩ := hG
  obtain ⟨C', hC'⟩ := hL
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have p0 : (0 : ℝ) < p := one_pos.trans p1
  have bd : BddAbove (Set.range fun n => ‖coeff n G‖) := ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩
  have S0 : 0 < ⨆ n, ‖coeff n G‖ := by
    obtain ⟨n, hn⟩ : ∃ n, coeff n G ≠ 0 := by
      by_contra h
      push Not at h
      exact G0 (PowerSeries.ext (by simpa using h))
    exact (norm_pos_iff.2 hn).trans_le (le_ciSup bd n)
  obtain ⟨d, hd⟩ := exists_lt_of_lt_ciSup (div_lt_self S0 p1)
  have gd : 0 < ‖coeff d G‖ := (div_pos S0 p0).trans hd
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (d : ℝ) (C' / ‖coeff d G‖)) p1
  have hk' : (p : ℝ) ^ k < (p : ℝ) ^ (k + 1) := pow_lt_pow_right₀ p1 k.lt_succ_self
  have dq : d < p ^ (k + 1) := by exact_mod_cast ((le_max_left _ _).trans_lt hk).trans hk'
  have cq : C' < (p : ℝ) ^ (k + 1) * ‖coeff d G‖ := (div_lt_iff₀ gd).1 (((le_max_right _ _).trans_lt hk).trans hk')
  have nq : ‖coeff (p ^ (k + 1)) (log ℂ_[p])‖ = (p : ℝ) ^ (k + 1) := by
    rw [norm_coeff_log, if_neg (pow_ne_zero _ hp.out.ne_zero), ← map_natCast (zC p), SenTheoryCharts.norm_zC₂, Nat.cast_pow, PadicInt.norm_p_pow, zpow_neg, inv_inv, zpow_natCast]
  have un : ∀ q x1 x2 : ℕ, d < q → x1 + x2 = q + d → x1 ≠ 0 → q ∣ x1 → x1 = q ∧ x2 = d := by
    intro q x1 x2 a b c dv
    have e := Nat.eq_of_dvd_of_lt_two_mul c dv (by omega)
    omega
  have mem : (p ^ (k + 1), d) ∈ Finset.HasAntidiagonal.antidiagonal (p ^ (k + 1) + d) := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have sm := hC' (p ^ (k + 1) + d)
  rw [coeff_mul, ← Finset.add_sum_erase _ _ mem] at sm
  have rest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (p ^ (k + 1) + d)).erase (p ^ (k + 1), d), coeff x.1 (log ℂ_[p]) * coeff x.2 G‖ ≤ (p : ℝ) ^ k * ⨆ n, ‖coeff n G‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
    obtain ⟨ne, hx⟩ := Finset.mem_erase.1 hx
    have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [norm_mul]
    refine mul_le_mul ?_ (le_ciSup bd _) (norm_nonneg _) (by positivity)
    rw [norm_coeff_log]
    split_ifs with x0
    · positivity
    · have t := tr_nn (p := p) (i := x.1) (k := k) fun dv => ne (Prod.ext (un _ _ _ dq hx x0 dv).1 (un _ _ _ dq hx x0 dv).2)
      calc ‖(x.1 : ℂ_[p])‖⁻¹ ≤ ((p : ℝ) ^ (-(k : ℤ)))⁻¹ := inv_anti₀ (by positivity) t
        _ = (p : ℝ) ^ k := by rw [zpow_neg, inv_inv, zpow_natCast]
  have big : (p : ℝ) ^ k * (⨆ n, ‖coeff n G‖) < (p : ℝ) ^ (k + 1) * ‖coeff d G‖ := by
    rw [pow_succ, mul_assoc]
    exact mul_lt_mul_of_pos_left ((div_lt_iff₀' p0).1 hd) (by positivity)
  have t := IsUltrametricDist.norm_add_le_max (coeff (p ^ (k + 1)) (log ℂ_[p]) * coeff d G + ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (p ^ (k + 1) + d)).erase (p ^ (k + 1), d), coeff x.1 (log ℂ_[p]) * coeff x.2 G)
    (-∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (p ^ (k + 1) + d)).erase (p ^ (k + 1), d), coeff x.1 (log ℂ_[p]) * coeff x.2 G)
  rw [add_neg_cancel_right, norm_neg, norm_mul, nq] at t
  exact (max_lt (sm.trans_lt cq) (rest.trans_lt big)).not_ge t
theorem tr_im {f : ℂ_[p]⟦X⟧} (hf : f ∈ Algebra.adjoin ℂ_[p] (Set.range fun g : ℤ_[p]⟦X⟧ => (g.map (zC p)).subst (exp ℂ_[p] - 1))) : ∃ G ∈ trB p, G.subst (exp ℂ_[p] - 1) = f := by
  have le : Algebra.adjoin ℂ_[p] (Set.range fun g : ℤ_[p]⟦X⟧ => (g.map (zC p)).subst (exp ℂ_[p] - 1)) ≤ (trB p).map (substAlgHom (hasSubst_exp_sub_one_padicComplex p)) := Algebra.adjoin_le (by
    rintro _ ⟨g, rfl⟩
    exact Subalgebra.mem_map.2 ⟨g.map (zC p), ⟨1, fun n => by rw [coeff_map, SenTheoryCharts.norm_zC₂]; exact PadicInt.norm_le_one _⟩, by rw [coe_substAlgHom]⟩)
  obtain ⟨G, hG, e⟩ := Subalgebra.mem_map.1 (le hf)
  exact ⟨G, hG, by rw [← e, coe_substAlgHom]⟩
end
theorem tr_of : LogTranscendentalOverBounded := by
  intro p _
  refine tr_alg _ (fun g hg => ?_) fun g hg hx => ?_
  · induction hg using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨_, (derivative_powerSeries_aux p g).symm⟩
    | algebraMap r =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  · obtain ⟨G, hG, rfl⟩ := tr_im hg
    obtain ⟨F, hF, e⟩ := tr_im hx
    have z : substAlgHom (hasSubst_exp_sub_one_padicComplex p) (log ℂ_[p] * G - F) = 0 := by rw [map_sub, map_mul, coe_substAlgHom, log_subst_exp_sub_one, e, sub_self]
    rw [coe_substAlgHom] at z
    have G0 := eq_zero_of_log_mul_bounded hG (by rw [sub_eq_zero.1 (tr_inj z)]; exact hF)
    rw [G0, ← coe_substAlgHom (hasSubst_exp_sub_one_padicComplex p), map_zero]
end ProPGrothendieck.SO.A
