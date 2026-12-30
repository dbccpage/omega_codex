import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.FamilyToConnection.SeriesQuotients

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {m k r : ℕ}
  (S : Con p CC μ0 m k r)

theorem isRestricted_rad_of_mem_Dg (n : ℕ) (a : Fin m → ℕ∞) {f : PS m CC} (hf : f ∈ S.Dg) :
    MvPowerSeries.IsRestricted (S.rad n a) f := S.Subring_converges f hf _ (rad_pos_and_lt_one S.toGrp n a)

omit [IsUltrametricDist CC] in
theorem kill_dead_q_ne_zero (a : Fin m → ℕ∞) : kill (dead a) S.q ≠ 0 := by
  intro h
  have h1 := kill_dead_top_kill_dead a S.q
  rw [h, map_zero, ← sp_eq_kill_dead_face] at h1
  have h2 := S.q_dom 0 ⊤ (fun _ => Or.inl rfl)
  rw [← h1] at h2
  have h3 : S.nm 0 ⊤ (0 : PS m CC) = 0 := by simp [Grp.nm, polyradiusGaussNorm]
  rw [h3] at h2
  exact absurd h2 (not_lt.2 (MvPowerSeries.gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)))

theorem s_mem_R_and_ne_zero (hIn : OneVariableSeriesInclusion CC m) (n : ℕ) (a : Fin m → ℕ∞) :
    S.s ∈ restrictedSeriesFreeOf (dead a) (S.rad n a) ∧ S.s ≠ 0 := by
  refine ⟨mem_R_iff_isRestricted_and_kill_eq.2 ⟨isRestricted_rad_of_mem_Dg S n a S.S_mem_subring, (((hIn 0 (S.l 0)).2.1 _).1 (not_dead_fin_zero a))⟩, fun h => ?_⟩
  have h1 := (hIn 0 (S.l 0)).1 (Finsupp.single 0 1)
  rw [Finsupp.single_eq_same, if_pos rfl] at h1
  apply S.l_one 0
  rw [← h1]
  change MvPowerSeries.coeff _ S.s = 0
  rw [h, map_zero]

theorem sum_mul_pderiv_mem_restrictedSeriesFreeOf (hIn : OneVariableSeriesInclusion CC m) {n : ℕ} {a : Fin m → ℕ∞} (ho : FiniteEntriesLe n a) {f : PS m CC}
    (hf : f ∈ restrictedSeriesFreeOf (dead a) (S.rad n a)) :
    ∑ i, inV i (S.hh i) * MvPowerSeries.pderiv (R := CC) i f ∈ restrictedSeriesFreeOf (dead a) (S.rad n a) := by
  have hp : ∀ j, 0 < S.rad n a j := fun j => (rad_pos_and_lt_one S.toGrp n a j).1
  obtain ⟨rf, kf⟩ := mem_R_iff_isRestricted_and_kill_eq.1 hf
  refine sum_mem fun i _ => ?_
  by_cases hi : dead a i
  · rw [pderiv_of_kill_eq_self_of_dead kf hi, mul_zero]
    exact zero_mem _
  · exact mul_mem (mem_R_iff_isRestricted_and_kill_eq.2 ⟨(((hIn i (S.hh i)).2.2 _ _ hp).1 (S.auxSeriesLe n a ho i)).1,
      ((hIn i (S.hh i)).2.1 _).1 hi⟩) (mem_R_iff_isRestricted_and_kill_eq.2 ⟨isRestricted_powerSeriesPartialDeriv hp i rf, kill_pderiv_of_kill_eq_self kf i⟩)

theorem D_mem_Q (hIn : OneVariableSeriesInclusion CC m) {n : ℕ} {a : Fin m → ℕ∞} (ho : FiniteEntriesLe n a) {x : LeafSeriesFractionField m CC}
    (hx : x ∈ restrictedQuotientsFreeOf (dead a) (S.rad n a)) : S.D x ∈ restrictedQuotientsFreeOf (dead a) (S.rad n a) := by
  obtain ⟨f, hf, g, hg, g0, h⟩ := mem_Q_iff_exists_quotient.1 hx
  obtain ⟨hs, s0⟩ := s_mem_R_and_ne_zero S hIn n a
  have h1 := S.Derivation_embedding f
  have h2 := S.Derivation_embedding g
  have hF := sum_mul_pderiv_mem_restrictedSeriesFreeOf S hIn ho hf
  have hG := sum_mul_pderiv_mem_restrictedSeriesFreeOf S hIn ho hg
  generalize (∑ i, inV i (S.hh i) * MvPowerSeries.pderiv (R := CC) i f) = F at h1 hF
  generalize (∑ i, inV i (S.hh i) * MvPowerSeries.pderiv (R := CC) i g) = G at h2 hG
  have h3 : S.D (ik f) = x * S.D (ik g) + ik g * S.D x := by
    rw [← h, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  refine mem_Q_iff_exists_quotient.2 ⟨g * F - f * G, sub_mem (mul_mem hg hF) (mul_mem hf hG), g * g * S.s,
    mul_mem (mul_mem hg hg) hs, mul_ne_zero (mul_ne_zero g0 g0) s0, ?_⟩
  rw [map_sub, map_mul, map_mul, map_mul, map_mul]
  linear_combination (ik g) * h1 - (ik f) * h2 - (ik g * ik S.s) * h3 - (ik S.s * S.D (ik g)) * h

theorem mK_mul_ik_kill_q_pow (a : Fin m → ℕ∞) (M : Matrix (Fin k) (Fin k) (PS m CC)) (i j : Fin k) :
    S.mK a M i j * ik (kill (dead a) (S.q ^ S.N)) = ik (kill (dead a) (M i j)) := by
  change ik (sp a (M i j)) / ik (sp a S.q) ^ S.N * _ = _
  rw [sp_eq_kill_dead_face, sp_eq_kill_dead_face, map_pow, map_pow]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (ik_ne_zero (kill_dead_q_ne_zero S a)))

theorem kill_dead_q_pow_ne_zero (a : Fin m → ℕ∞) : kill (dead a) (S.q ^ S.N) ≠ 0 := by
  rw [map_pow]
  exact pow_ne_zero _ (kill_dead_q_ne_zero S a)

theorem mK_mem_Q (n : ℕ) (a : Fin m → ℕ∞) {M : Matrix (Fin k) (Fin k) (PS m CC)} (hM : ∀ i j, M i j ∈ S.Dg)
    (i j : Fin k) : S.mK a M i j ∈ restrictedQuotientsFreeOf (dead a) (S.rad n a) :=
  mem_Q_iff_exists_quotient.2 ⟨_, kill_mem_R (isRestricted_rad_of_mem_Dg S n a (hM i j)), _, kill_mem_R (isRestricted_rad_of_mem_Dg S n a (pow_mem S.q_mem S.N)),
    kill_dead_q_pow_ne_zero S a, mK_mul_ik_kill_q_pow S a M i j⟩

theorem na_iterate_mem_Q (hIn : OneVariableSeriesInclusion CC m) {n : ℕ} {a : Fin m → ℕ∞} (ho : FiniteEntriesLe n a) {w : Fin k → LeafSeriesFractionField m CC}
    (hw : ∀ i, w i ∈ restrictedQuotientsFreeOf (dead a) (S.rad n a)) (t : ℕ) : ∀ i, (S.na a)^[t] w i ∈ restrictedQuotientsFreeOf (dead a) (S.rad n a) := by
  induction t with
  | zero => exact hw
  | succ t ih =>
    intro i
    rw [Function.iterate_succ_apply']
    have h : ∑ j, S.mK a S.A i j * (S.na a)^[t] w j ∈ restrictedQuotientsFreeOf (dead a) (S.rad n a) :=
      sum_mem fun j _ => mul_mem (mK_mem_Q S n a S.A_mem i j) (ih j)
    exact add_mem (D_mem_Q S hIn ho (ih i)) h

omit [IsUltrametricDist CC] in
theorem pol_eq_sum_na_iterate (a : Fin m → ℕ∞) (P : Polynomial CC) (w : Fin k → LeafSeriesFractionField m CC) (i : Fin k) :
    S.pol a P w i = ∑ j ∈ P.support, ik (MvPowerSeries.C (P.coeff j)) * (S.na a)^[j] w i := by
  simp only [Con.pol, Polynomial.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem pol_mem_Q (hIn : OneVariableSeriesInclusion CC m) {n : ℕ} {a : Fin m → ℕ∞} (ho : FiniteEntriesLe n a) {w : Fin k → LeafSeriesFractionField m CC}
    (hw : ∀ i, w i ∈ restrictedQuotientsFreeOf (dead a) (S.rad n a)) (P : Polynomial CC) (i : Fin k) :
    S.pol a P w i ∈ restrictedQuotientsFreeOf (dead a) (S.rad n a) := by
  rw [pol_eq_sum_na_iterate]
  exact sum_mem fun j _ => mul_mem (ik_C_mem_Q _) (na_iterate_mem_Q S hIn ho hw j i)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
