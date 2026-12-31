import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.IteratedSeries

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem ringHom_subst_comm_of_coeff_selection {σ τ τ' : Type} (ε : MvPowerSeries τ K →+* MvPowerSeries τ' K)
    (hε : ∀ e' : τ' →₀ ℕ, ∃ (e : τ →₀ ℕ) (c : K), ∀ G, MvPowerSeries.coeff e' (ε G) = c * MvPowerSeries.coeff e G)
    {a : σ → MvPowerSeries τ K} (ha : MvPowerSeries.HasSubst a) (hb : MvPowerSeries.HasSubst fun i => ε (a i))
    (F : MvPowerSeries σ K) : ε (MvPowerSeries.subst a F) = MvPowerSeries.subst (fun i => ε (a i)) F := by
  ext e'
  obtain ⟨e, c, hc⟩ := hε e'
  rw [hc, MvPowerSeries.coeff_subst ha, MvPowerSeries.coeff_subst hb, mul_finsum]
  refine finsum_congr fun d => ?_
  have hp : (d.prod fun s n => ε (a s) ^ n) = ε (d.prod fun s n => a s ^ n) := by
    simp [map_finsuppProd, map_pow]
  rw [hp, hc, smul_eq_mul, smul_eq_mul]
  ring

theorem op_lin_pow (b c : K) (n : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e ((MvPowerSeries.C b * MvPowerSeries.X 0 + MvPowerSeries.C c * MvPowerSeries.X 1 :
      MvPowerSeries (Fin 2) K) ^ n) =
      if e 0 + e 1 = n then (n.choose (e 0) : K) * b ^ (e 0) * c ^ (e 1) else 0 := by
  have hm : ∀ m k : ℕ, (MvPowerSeries.C b * MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) ^ m *
      (MvPowerSeries.C c * MvPowerSeries.X 1) ^ k =
      MvPowerSeries.monomial (Finsupp.single 0 m + Finsupp.single 1 k) (b ^ m * c ^ k) := by
    intro m k
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq]
    rw [← MvPowerSeries.monomial_zero_eq_C_apply, ← MvPowerSeries.monomial_zero_eq_C_apply]
    simp only [MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
  rw [add_pow, map_sum]
  simp_rw [hm, ← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := K)), MvPowerSeries.coeff_mul_C,
    MvPowerSeries.coeff_monomial]
  split_ifs with hn
  · rw [Finset.sum_eq_single (e 0)]
    · have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (n - e 0) := by
        ext k; fin_cases k <;> simp <;> omega
      rw [if_pos he, show n - e 0 = e 1 by omega]
      ring
    · intro m _ hm'
      rw [if_neg]
      · simp
      intro h
      apply hm'
      have := congrArg (fun f => f 0) h
      exact (by simpa using this : e 0 = m).symm
    · intro h
      simp at h
      omega
  · refine Finset.sum_eq_zero fun m hm' => ?_
    rw [if_neg]
    · simp
    intro h
    apply hn
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp at h0 h1
    simp at hm'
    omega

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
