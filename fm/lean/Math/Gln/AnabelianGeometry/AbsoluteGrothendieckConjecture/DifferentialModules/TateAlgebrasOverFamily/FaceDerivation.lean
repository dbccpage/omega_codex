import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebrasOverFamily.Generators

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ}

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem kill_pderiv_of_not₂ {T : Fin (m + 1) → Prop} {j : Fin (m + 1)} (hj : ¬ T j) (f : PS m CC) :
    kill T (MvPowerSeries.pderiv (R := CC) j f) = MvPowerSeries.pderiv (R := CC) j (kill T f) := by
  classical
  ext I
  rw [kill_coeff, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, kill_coeff]
  have h : (∀ i, T i → (I + Finsupp.single j 1 : Fin (m + 1) →₀ ℕ) i = 0) ↔ ∀ i, T i → I i = 0 := by
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero]
  by_cases h1 : ∀ i, T i → I i = 0
  · rw [if_pos h1, if_pos (h.2 h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (h.1 h2), zero_mul]

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem pderiv_kill {T : Fin (m + 1) → Prop} {j : Fin (m + 1)} (hj : T j) (f : PS m CC) :
    MvPowerSeries.pderiv (R := CC) j (kill T f) = 0 := by
  classical
  ext I
  rw [MvPowerSeries.coeff_pderiv, kill_coeff, if_neg, zero_mul, map_zero]
  intro h
  have := h j hj
  simp at this

theorem not_dead_index_zero (a : Fin m → ℕ∞) : ¬ dead a 0 := by
  rintro ⟨i, hi, -⟩
  exact Fin.succ_ne_zero i hi.symm

theorem dead_succ_iff (a : Fin m → ℕ∞) (i : Fin m) : dead a i.succ ↔ a i = ⊤ :=
  ⟨fun ⟨j, hj, h⟩ => by rwa [Fin.succ_injective _ hj], fun h => ⟨i, rfl, h⟩⟩

theorem res_inV (hIn : OneVariableSeriesInclusion CC m) (i : Fin (m + 1)) (g : PowerSeries CC) {ρ : Fin (m + 1) → ℝ}
    (hρ : ∀ j, 0 < ρ j) (h : ∃ K, BoundedOnClosedDisc (ρ i) g K) : MvPowerSeries.IsRestricted ρ (inV i g : PS m CC) := by
  obtain ⟨K, hK⟩ := h
  exact (((hIn i g).2.2 ρ K hρ).1 hK).1

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem isRestricted_mvPowerSeries_X (ρ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    MvPowerSeries.IsRestricted ρ (MvPowerSeries.X i : PS m CC) := by
  rw [MvPowerSeries.X_def]; exact MvPowerSeries.isRestricted_monomial ρ _ _

variable (S : Con p CC μ0 m k r)

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem connection_radius_zero (n : ℕ) (a : Fin m → ℕ∞) : S.rad n a 0 = S.ρ 0 n := rfl
omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem rad_succ (n : ℕ) (a : Fin m → ℕ∞) (i : Fin m) : S.rad n a i.succ = S.ρ i.succ (n - (a i).toNat) := rfl

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem connection_radius_pos_and_lt_one (n : ℕ) (a : Fin m → ℕ∞) (j : Fin (m + 1)) : 0 < S.rad n a j ∧ S.rad n a j < 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact ⟨S.ρ_pos _ _, S.ρ_lt _ _⟩
  · exact ⟨S.ρ_pos _ _, S.ρ_lt _ _⟩

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem exists_norm_eq_connection_radius (n : ℕ) (a : Fin m → ℕ∞) (j : Fin (m + 1)) : ∃ t : CC, ‖t‖ = S.rad n a j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact S.ρ_norm _ _
  · exact S.ρ_norm _ _

def faceVectorFieldApply (f : PS m CC) : PS m CC := ∑ i, inV i (S.hh i) * MvPowerSeries.pderiv (R := CC) i f

theorem kill_faceVectorFieldApply (hIn : OneVariableSeriesInclusion CC m) (T : Fin (m + 1) → Prop) (f : PS m CC) :
    kill T (faceVectorFieldApply S f) = faceVectorFieldApply S (kill T f) := by
  unfold faceVectorFieldApply
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  by_cases hj : T j
  · rw [((hIn j (S.hh j)).2.1 T).2 hj, S.auxSeriesZero, map_zero, zero_mul, pderiv_kill hj, mul_zero]
  · rw [((hIn j (S.hh j)).2.1 T).1 hj, kill_pderiv_of_not₂ hj]

theorem isRestricted_faceVectorFieldApply (hIn : OneVariableSeriesInclusion CC m) {ρ : Fin (m + 1) → ℝ} (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1) {f : PS m CC}
    (hf : MvPowerSeries.IsRestricted ρ f) : MvPowerSeries.IsRestricted ρ (faceVectorFieldApply S f) := by
  refine (MvPowerSeries.IsRestricted.subring ρ).sum_mem fun j _ =>
    (MvPowerSeries.IsRestricted.subring ρ).mul_mem ?_ ?_
  · exact res_inV hIn j _ (fun i => (hρ i).1) (S.coeff_boundedOnClosedDisc j _ (hρ j).1 (hρ j).2)
  · exact isRestricted_powerSeriesPartialDeriv (fun i => (hρ i).1) j hf

theorem Cv_F_of_Cv (hIn : OneVariableSeriesInclusion CC m) {T : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} (hρ : ∀ j, 0 < ρ j ∧ ρ j < 1)
    {f : PS m CC} (hf : Cv T ρ f) : Cv T ρ (faceVectorFieldApply S f) := by
  unfold Cv
  rw [kill_faceVectorFieldApply S hIn]
  exact isRestricted_faceVectorFieldApply S hIn hρ hf

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem faceVectorFieldApply_X (i : Fin (m + 1)) : faceVectorFieldApply S (MvPowerSeries.X i) = inV i (S.hh i) := by
  unfold faceVectorFieldApply
  rw [Finset.sum_eq_single i]
  · rw [MvPowerSeries.pderiv_X_self, mul_one]
  · intro j _ hj
    rw [MvPowerSeries.pderiv_X_of_ne hj.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem kill_s (hIn : OneVariableSeriesInclusion CC m) (a : Fin m → ℕ∞) : kill (dead a) S.s = S.s :=
  ((hIn 0 (S.l 0)).2.1 _).1 (not_dead_index_zero a)

theorem connection_s_ne_zero (hIn : OneVariableSeriesInclusion CC m) : S.s ≠ 0 := by
  intro h
  have h1 := (hIn 0 (S.l 0)).1 (Finsupp.single 0 1)
  rw [Finsupp.single_eq_same, if_pos rfl] at h1
  apply S.l_one 0
  rw [← h1]
  change MvPowerSeries.coeff _ S.s = 0
  rw [h, map_zero]

theorem Cv_rad_s (hIn : OneVariableSeriesInclusion CC m) (T : Fin (m + 1) → Prop) (n : ℕ) (a : Fin m → ℕ∞) : Cv T (S.rad n a) S.s :=
  Cv_of_isRestricted T (res_inV hIn 0 _ (fun i => (connection_radius_pos_and_lt_one S n a i).1)
    (S.l_conv 0 _ (connection_radius_pos_and_lt_one S n a 0).1 (connection_radius_pos_and_lt_one S n a 0).2))

variable {S} (W : Tw0 S)

theorem ev_s_ne (hIn : OneVariableSeriesInclusion CC m) (z : Ix m) : (W.pl z).ev (ik S.s) ≠ 0 := fun h =>
  connection_s_ne_zero S hIn (by rw [← kill_s S hIn z.a]; exact ((W.pl z).gaussPoint_ev_ik_eq_zero_iff (Cv_rad_s S hIn _ _ _)).1 h)

theorem ev_D (hIn : OneVariableSeriesInclusion CC m) (z : Ix m) {f : PS m CC} (hf : Cv (dead z.a) (S.rad z.n z.a) f) :
    (W.fd z).D ((W.pl z).ev (ik f)) = (W.pl z).ev (ik (faceVectorFieldApply S f)) / (W.pl z).ev (ik S.s) := by
  rw [(W.D_ev z _ ((W.pl z).ik_mem_L_of_Cv hf)).2]
  refine (W.pl z).gaussPoint_ev_eq_div (Cv_F_of_Cv S hIn (connection_radius_pos_and_lt_one S _ _) hf) (Cv_rad_s S hIn _ _ _) ?_ ?_
  · rw [kill_s S hIn]; exact connection_s_ne_zero S hIn
  · rw [mul_comm]; exact S.Derivation_embedding f

theorem ev_D_X0 (hIn : OneVariableSeriesInclusion CC m) (z : Ix m) :
    (W.fd z).D ((W.pl z).ev (ik (MvPowerSeries.X 0))) = (W.pl z).ev (ik (inV 0 S.h0)) := by
  have h0 : Cv (dead z.a) (S.rad z.n z.a) (inV 0 S.h0 : PS m CC) :=
    Cv_of_isRestricted _ (res_inV hIn 0 _ (fun i => (connection_radius_pos_and_lt_one S _ _ i).1)
      (S.h0_conv _ (connection_radius_pos_and_lt_one S _ _ 0).1 (connection_radius_pos_and_lt_one S _ _ 0).2))
  have h1 : (inV 0 (S.hh 0) : PS m CC) = inV 0 S.h0 * S.s := by
    rw [S.coeff_zero_eq₂, mul_comm (inV 0 S.h0 : PS m CC)]
    exact PowerSeries.subst_mul (PowerSeries.HasSubst.X 0) _ _
  rw [ev_D W hIn z (Cv_of_isRestricted _ (isRestricted_mvPowerSeries_X _ _)), faceVectorFieldApply_X, h1, map_mul,
    (W.pl z).ev_mul _ ((W.pl z).ik_mem_L_of_Cv h0) _ ((W.pl z).ik_mem_L_of_Cv (Cv_rad_s S hIn _ _ _)),
    mul_div_cancel_right₀ _ (ev_s_ne W hIn z)]

theorem map_derivation_comm_of_bounded_kill (hIn : OneVariableSeriesInclusion CC m) (z z' : Ix m) (θ : (W.fd z).Ψ →+* (W.fd z').Ψ) (hθ : ∀ a, ‖θ a‖ ≤ ‖a‖)
    (hρ : ∀ j, ¬ dead z.a j → S.rad z'.n z'.a j = S.rad z.n z.a j)
    (hev : ∀ f, Cv (dead z.a) (S.rad z.n z.a) f → θ ((W.pl z).ev (ik f)) = (W.pl z').ev (ik (kill (dead z.a) f)))
    (a : (W.fd z).Ψ) : θ ((W.fd z).D a) = (W.fd z').D (θ a) := by
  have h1 : ∀ f, Cv (dead z.a) (S.rad z.n z.a) f →
      θ ((W.fd z).D ((W.pl z).ev (ik f))) = (W.fd z').D (θ ((W.pl z).ev (ik f))) := by
    intro f hf
    have hk : Cv (dead z'.a) (S.rad z'.n z'.a) (kill (dead z.a) f) :=
      Cv_of_isRestricted _ ((Cv_congr_radius (dead z.a) hρ f).2 hf)
    rw [ev_D W hIn z hf, map_div₀, hev _ (Cv_F_of_Cv S hIn (connection_radius_pos_and_lt_one S _ _) hf), hev _ (Cv_rad_s S hIn _ _ _),
      hev _ hf, ev_D W hIn z' hk, kill_faceVectorFieldApply S hIn, kill_s S hIn]
  have c1 : Continuous fun a => θ ((W.fd z).D a) :=
    AddMonoidHomClass.continuous_of_bound (θ.toAddMonoidHom.comp (W.fd z).D.toLinearMap.toAddMonoidHom)
      (|μ0| + 1) fun a => (hθ _).trans (point_norm_derivation_le _ a)
  have c2 : Continuous fun a => (W.fd z').D (θ a) :=
    AddMonoidHomClass.continuous_of_bound ((W.fd z').D.toLinearMap.toAddMonoidHom.comp θ.toAddMonoidHom)
      (|μ0| + 1) fun a => (point_norm_derivation_le _ (θ a)).trans (mul_le_mul_of_nonneg_left (hθ a) (by positivity))
  refine congrFun ((W.pl z).continuous_ext_of_eq_on_ev c1 c2 fun y hy => ?_) a
  obtain ⟨f, g, hf, hg, hg0, h⟩ := ((W.pl z).mem y).1 hy
  have hb : θ ((W.pl z).ev (ik g)) ≠ 0 :=
    (map_ne_zero θ).2 fun h0 => hg0 (((W.pl z).gaussPoint_ev_ik_eq_zero_iff hg).1 h0)
  have hm : (W.pl z).ev (ik f) = (W.pl z).ev y * (W.pl z).ev (ik g) := by
    rw [← h, (W.pl z).ev_mul _ hy _ ((W.pl z).ik_mem_L_of_Cv hg)]
  have h2 := h1 f hf
  have h3 := h1 g hg
  rw [hm, map_mul θ, Derivation.leibniz, Derivation.leibniz, map_add] at h2
  simp only [smul_eq_mul, map_mul] at h2
  rw [h3] at h2
  exact mul_left_cancel₀ hb (add_left_cancel h2)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
