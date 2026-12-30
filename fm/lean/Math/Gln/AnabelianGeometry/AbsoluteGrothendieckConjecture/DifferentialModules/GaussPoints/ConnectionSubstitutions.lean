import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.VectorFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.Derivations

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {m k r : ℕ}

omit [IsUltrametricDist CC] in
theorem grp_rad_pos_and_lt_one (Q : Grp p CC m) (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) : 0 < Q.rad n a i ∧ Q.rad n a i < 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨Q.ρ_pos 0 n, Q.ρ_lt 0 n⟩
  · exact ⟨Q.ρ_pos j.succ _, Q.ρ_lt j.succ _⟩

theorem not_dead_zero (a : Fin m → ℕ∞) : ¬ dead a 0 := fun ⟨i, h, _⟩ => (Fin.succ_ne_zero i) h.symm

omit [IsUltrametricDist CC] in
theorem kill_dead_s_and_isRestricted_and_ne_zero (hIn : OneVariableSeriesInclusion CC m) (Q : Grp p CC m) (n : ℕ) (a : Fin m → ℕ∞) :
    kill (dead a) Q.s = Q.s ∧ MvPowerSeries.IsRestricted (Q.rad n a) Q.s ∧ Q.s ≠ 0 := by
  refine ⟨((hIn 0 (Q.l 0)).2.1 _).1 (not_dead_zero a), ?_, fun h => Q.l_one 0 ?_⟩
  · obtain ⟨K, hK⟩ := Q.l_conv 0 _ (grp_rad_pos_and_lt_one Q n a 0).1 (grp_rad_pos_and_lt_one Q n a 0).2
    exact (((hIn 0 (Q.l 0)).2.2 _ K fun j => (grp_rad_pos_and_lt_one Q n a j).1).1 hK).1
  · have h1 := (hIn 0 (Q.l 0)).1 (Finsupp.single 0 1)
    rw [show inV 0 (Q.l 0) = Q.s from rfl, h] at h1
    simpa using h1.symm

theorem connection_D_at_gaussPoint (hIn : OneVariableSeriesInclusion CC m) (S : Con p CC μ0 m k r) (z : Ix m) {Ψ : Type} [NormedField Ψ]
    [NormedAlgebra CC Ψ] (x : FaceGaussPointField (CC := CC) Ψ (dead z.a) (S.rad z.n z.a)) (f : PS m CC)
    (hf : Cv (dead z.a) (S.rad z.n z.a) f) :
    S.D (ik f) ∈ x.L ∧ ‖x.ev (S.D (ik f))‖ ≤ μ0 * ‖x.ev (ik f)‖ := by
  obtain ⟨s1, s2, s3⟩ := kill_dead_s_and_isRestricted_and_ne_zero hIn S.toGrp z.n z.a
  have hs : Cv (dead z.a) (S.rad z.n z.a) S.s := Cv_of_isRestricted _ s2
  have hs0 : kill (dead z.a) S.s ≠ 0 := by rwa [s1]
  have hp : 0 < polyradiusGaussNorm (S.rad z.n z.a) S.s :=
    (polyradiusGaussNorm_nonneg _ _).lt_of_ne' fun h => s3 ((polyradiusGaussNorm_eq_zero_iff x.pos s2).1 h)
  have hB : 0 ≤ μ0 * S.nm z.n z.a S.s := by
    have h := (S.auxSeriesLe z.n z.a z.ok 0).2 0
    exact nonneg_of_mul_nonneg_left (le_trans (by positivity) h) (x.pos 0)
  obtain ⟨t1, t2⟩ := Cv_sum_inV_mul_pderiv hIn (dead z.a) x.pos S.hh S.auxSeriesZero hB (S.auxSeriesLe z.n z.a z.ok) hf
  have e : S.D (ik f) * ik S.s = ik (∑ i, inV i (S.hh i) * MvPowerSeries.pderiv (R := CC) i f) := by
    rw [mul_comm]; exact S.Derivation_embedding f
  refine ⟨x.mem_L_of_mul_ik_eq t1 hs hs0 e, ?_⟩
  rw [x.gaussPoint_ev_eq_div t1 hs hs0 e, norm_div, x.ev_norm _ t1, x.ev_norm _ hs, x.ev_norm _ hf, s1, div_le_iff₀ hp]
  refine t2.trans (le_of_eq ?_)
  unfold Grp.nm
  ring

omit [IsUltrametricDist CC] in
theorem connection_D_ik_C (hIn : OneVariableSeriesInclusion CC m) (S : Con p CC μ0 m k r) (c : CC) : S.D (ik (MvPowerSeries.C c)) = 0 := by
  have h := S.Derivation_embedding (MvPowerSeries.C c)
  simp only [MvPowerSeries.pderiv_C, mul_zero, Finset.sum_const_zero, map_zero] at h
  refine (mul_eq_zero.1 h).resolve_left fun e => (kill_dead_s_and_isRestricted_and_ne_zero hIn S.toGrp 0 0).2.2 ?_
  exact IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC) (e.trans (map_zero _).symm)

omit [IsUltrametricDist CC] in
theorem Cv_tau_and_gaussNorm_kill_tau (hSb : OneVariableSubstitution CC m) (S : Con p CC μ0 m k r) (σ : S.G) (T : Fin (m + 1) → Prop)
    {ρ : Fin (m + 1) → ℝ} (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1) (f : PS m CC) (hf : Cv T ρ f) :
    Cv T ρ (S.τ σ f) ∧ polyradiusGaussNorm ρ (kill T (S.τ σ f)) = polyradiusGaussNorm ρ (kill T f) := by
  obtain ⟨-, h2, h3⟩ := hSb (S.u σ) fun i => (S.u_int σ i).1.1
  obtain ⟨g1, g2⟩ := isRestricted_map_and_gaussNorm_map ρ (S.ac σ : CC →+* CC) (S.ac_norm σ) (kill T f)
  have hu := fun i => Le1_and_norm_coeff_mul_pow_lt_of_Int1 (S.u_int σ i).1 (hρ i).1 (hρ i).2
  obtain ⟨k1, -, k3⟩ := h3 ρ ρ (fun i => (hρ i).1) (fun i => (hρ i).1) (fun i => (hu i).1) _ (g1 hf)
  unfold Cv
  rw [S.τ_eq, h2, kill_map₂]
  exact ⟨k1, (k3 fun i => ⟨by rw [(S.u_int σ i).2, one_mul], (hu i).2⟩).trans g2⟩

omit [IsUltrametricDist CC] in
theorem connection_tau_C (hSb : OneVariableSubstitution CC m) (S : Con p CC μ0 m k r) (σ : S.G) (c : CC) :
    S.τ σ (MvPowerSeries.C c) = MvPowerSeries.C (S.ac σ c) := by
  obtain ⟨⟨h, h1, h2, -⟩, -⟩ := hSb (S.u σ) fun i => (S.u_int σ i).1.1
  rw [S.τ_eq, MvPowerSeries.map_C, ← h1, h2]
  rfl

end
end AbsoluteGrothendieck.DifferentialModuleFamily
