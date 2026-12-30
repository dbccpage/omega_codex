import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebrasOverFamily.EdgeMaps

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ}

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem sp_eq_kill_dead (a : Fin m → ℕ∞) (f : PS m CC) : sp a f = kill (dead a) f := by
  classical
  ext I
  rw [kill_coeff]
  change (if ∀ i : Fin m, a i = ⊤ → I i.succ = 0 then MvPowerSeries.coeff I f else 0) = _
  refine if_congr ⟨fun h j hj => ?_, fun h i hi => h _ ⟨i, rfl, hi⟩⟩ rfl rfl
  obtain ⟨i, rfl, hi⟩ := hj
  exact h i hi

theorem dead_top_of_dead (a : Fin m → ℕ∞) (j : Fin (m + 1)) (h : dead a j) : dead (⊤ : Fin m → ℕ∞) j := by
  obtain ⟨i, rfl, -⟩ := h
  exact ⟨i, rfl, rfl⟩

theorem eq_zero_of_not_dead_top (j : Fin (m + 1)) (h : ¬ dead (⊤ : Fin m → ℕ∞) j) : j = 0 := by
  refine Fin.cases (fun _ => rfl) (fun i hi => ?_) j h
  exact absurd ⟨i, rfl, rfl⟩ hi

omit [CompleteSpace CC] in
theorem polyradiusGaussNorm_kill_sub_kill_le {T T' U : Fin (m + 1) → Prop} (h : ∀ j, T j → T' j) {ρ : Fin (m + 1) → ℝ} (hρ : ∀ j, 0 < ρ j)
    {f : PS m CC} (hf : MvPowerSeries.IsRestricted ρ f) :
    polyradiusGaussNorm ρ (kill U (f - kill T f)) ≤ polyradiusGaussNorm ρ (f - kill T' f) := by
  classical
  have hr : MvPowerSeries.IsRestricted ρ (f - kill T' f) :=
    (MvPowerSeries.IsRestricted.subring ρ).sub_mem hf (Cv_of_isRestricted T' hf)
  refine polyradiusGaussNorm_le_of_forall_le (polyradiusGaussNorm_nonneg _ _) fun I => le_trans ?_ (norm_coeff_mul_le_polyradiusGaussNorm hr I)
  refine mul_le_mul_of_nonneg_right ?_ (polyradius_prod_pow_pos₂ hρ I).le
  rw [kill_coeff, map_sub, map_sub, kill_coeff, kill_coeff]
  by_cases h0 : ∀ i, U i → I i = 0
  · rw [if_pos h0]
    by_cases h1 : ∀ i, T i → I i = 0
    · rw [if_pos h1, sub_self, norm_zero]; exact norm_nonneg _
    · rw [if_neg h1, if_neg fun h2 => h1 fun i hi => h2 i (h i hi)]
  · rw [if_neg h0, norm_zero]; exact norm_nonneg _

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem polyradiusGaussNorm_kill_le_kill {T T' : Fin (m + 1) → Prop} (h : ∀ j, T j → T' j) {ρ : Fin (m + 1) → ℝ} (hρ : ∀ j, 0 < ρ j)
    {f : PS m CC} (hf : MvPowerSeries.IsRestricted ρ f) :
    polyradiusGaussNorm ρ (kill T' f) ≤ polyradiusGaussNorm ρ (kill T f) := by
  classical
  have hr : MvPowerSeries.IsRestricted ρ (kill T f) := Cv_of_isRestricted T hf
  refine Real.iSup_le (fun I => le_trans ?_ (MvPowerSeries.le_gaussNorm _ ρ _
    (Filter.Tendsto.bddAbove_range_of_cofinite hr) I))
    (MvPowerSeries.gaussNorm_nonneg _ ρ _ fun a => norm_nonneg a)
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_pos fun i _ => pow_pos (hρ i) _).le
  change ‖MvPowerSeries.coeff I (kill T' f)‖ ≤ ‖MvPowerSeries.coeff I (kill T f)‖
  rw [kill_coeff, kill_coeff]
  by_cases h1 : ∀ i, T' i → I i = 0
  · rw [if_pos h1, if_pos fun i hi => h1 i (h i hi)]
  · rw [if_neg h1, norm_zero]; exact norm_nonneg _

variable {S : Con p CC μ0 m k r} (W : Tw0 S) (hP : TateAlgebraMapsExist CC m)

theorem exists_tateEdgeMap_mul_ev_denom_eq_one (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) :
    ∃ t, ∀ z' h, tateEdgeMap W hP z i z' h t * (W.pl z').ev (ik S.q) = 1 := by
  have hq : ∀ y : Ix m, MvPowerSeries.IsRestricted (S.rad y.n y.a) S.q := fun y =>
    S.Subring_converges _ S.q_mem _ (connection_radius_pos_and_lt_one S _ _)
  obtain ⟨t, ht⟩ := exists_tateEdgeMap_eq_ev W hP z i hi S.q (Cv_of_isRestricted _ (hq z))
  have hadj : Adj i z (z.top i) := ⟨rfl, fun j hj => levelMultiIndex_top_apply_of_ne z hj, by rw [levelMultiIndex_top_apply_self]; exact le_top⟩
  have h0 : z0 _ t = (W.pl (z.top i)).ev (ik S.q) := by rw [← ht _ hadj, tateEdgeMap_top_eq_evalZero]
  have hc1 : Cv (dead z.a) (S.rad z.n z.a) S.q := Cv_of_isRestricted _ (hq z)
  have hc2 : Cv (dead z.a) (S.rad z.n z.a) (kill (dead (z.top i).a) S.q) := Cv_of_isRestricted _ (Cv_of_isRestricted _ (hq z))
  have h1 : nT (t - cT _ (z0 _ t)) =
      polyradiusGaussNorm (S.rad z.n z.a) (kill (dead z.a) (S.q - kill (dead (z.top i).a) S.q)) := by
    rw [← (φ_iso W hP z i hi).1, map_sub, ht, h0,
      (isPhi_tateEdgeMap W hP z i z _).2.1 _ (Cv_of_isRestricted _ (hq (z.top i))),
      ← (W.pl z).gaussPoint_ev_sub ((W.pl z).ik_mem_L_of_Cv hc1) ((W.pl z).ik_mem_L_of_Cv hc2), ← map_sub,
      (W.pl z).ev_norm _ (Cv_sub₂ hc1 hc2)]
  have h2 : ‖z0 _ t‖ = polyradiusGaussNorm (S.rad (z.top i).n (z.top i).a) (kill (dead (z.top i).a) S.q) := by
    rw [h0, (W.pl (z.top i)).ev_norm _ (Cv_of_isRestricted _ (hq (z.top i)))]
  have h3 := S.q_dom z.n z.a z.ok
  unfold Grp.nm at h3
  rw [sp_eq_kill_dead] at h3
  have h4 : polyradiusGaussNorm (S.rad z.n z.a) (kill (dead ⊤) S.q) =
      polyradiusGaussNorm (S.rad (z.top i).n (z.top i).a) (kill (dead ⊤) S.q) :=
    polyradiusGaussNorm_kill_congr _ (fun j hj => by rw [eq_zero_of_not_dead_top j hj]; rfl) _
  have hu : IsUnit t := by
    refine (hP (W.fd (z.top i)).Ψ _ _ (W.pl (z.top i)) i.succ _ (ϱ_ne S z i.succ)).2.2.2 t ?_
    rw [h1, h2]
    refine ((polyradiusGaussNorm_kill_sub_kill_le (dead_top_of_dead _) (fun j => (connection_radius_pos_and_lt_one S _ _ j).1) (hq z)).trans_lt h3).trans_le ?_
    rw [h4]
    exact polyradiusGaussNorm_kill_le_kill (dead_top_of_dead _) (fun j => (connection_radius_pos_and_lt_one S _ _ j).1) (hq (z.top i))
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  exact ⟨u, fun z' h => by rw [← ht z' h, ← map_mul, hu, map_one]⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
