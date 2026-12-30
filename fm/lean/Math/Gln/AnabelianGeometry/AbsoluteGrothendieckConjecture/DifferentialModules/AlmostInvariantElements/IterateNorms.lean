import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.LowElements

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ} (S : Con p CC μ0 m k r)

theorem inv_rad_pos (n : ℕ) (a : Fin m → ℕ∞) (j : Fin (m + 1)) : 0 < S.rad n a j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact S.ρ_pos _ _
  · exact S.ρ_pos _ _

theorem inv_rad_ex (n : ℕ) (a : Fin m → ℕ∞) (j : Fin (m + 1)) : ∃ n', S.rad n a j = S.ρ j n' := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem inv_iter (hSb : OneVariableSubstitution CC m) {a : Fin m → ℕ} {n1 : ℕ} (ha : ∀ i, a i ≤ n1) {f : PS m CC}
    (hf : MvPowerSeries.IsRestricted (S.rad n1 (fin a)) f) (t : ℕ) :
    MvPowerSeries.IsRestricted (S.rad (n1 + t) (fin a)) (S.toGrp.P^[t] f) ∧
      S.nm (n1 + t) (fin a) (S.toGrp.P^[t] f) = S.nm n1 (fin a) f := by
  induction t with
  | zero => exact ⟨hf, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨((hSb S.pp fun i => (S.mulBySeriesIntegral i).1).2.2 (S.rad (n1 + t) (fin a)) (S.rad (n1 + t + 1) (fin a))
      (inv_rad_pos S _ _) (inv_rad_pos S _ _) (fun j => ?_) _ ih.1).1, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · exact S.mulBySeriesLe 0 (n1 + t)
      · have h := S.mulBySeriesLe i.succ (n1 + t - a i)
        have e : n1 + t - a i + 1 = n1 + t + 1 - a i := by have := ha i; omega
        rw [e] at h
        exact h
    · exact (S.P_iso (n1 + t) a _ (fun i => (ha i).trans (Nat.le_add_right _ _)) ih.1).trans ih.2

theorem inv_X_eq (j : Fin (m + 1)) : (MvPowerSeries.X j : PS m CC) = inV j PowerSeries.X :=
  (PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero (by simp))).symm

theorem inv_Z_eq (hSb : OneVariableSubstitution CC m) (j : Fin (m + 1)) (t : ℕ) :
    inv_Z S j t = inV j ((fun f => PowerSeries.subst (S.pp j) f)^[t] PowerSeries.X) := by
  obtain ⟨h, h1, -, -, h4⟩ := (hSb S.pp fun i => (S.mulBySeriesIntegral i).1).1
  induction t with
  | zero => exact inv_X_eq j
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← h4, ← ih, h1, inv_Z, Function.iterate_succ_apply']
    rfl

theorem kill_Z_eq_zero (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) {T : Fin (m + 1) → Prop} {j : Fin (m + 1)}
    (hj : T j) (t : ℕ) : kill T (inv_Z S j t) = 0 := by
  obtain ⟨⟨h, h1, -, -, -⟩, h2, -⟩ := hSb S.pp fun i => (S.mulBySeriesIntegral i).1
  induction t with
  | zero =>
    change kill T (MvPowerSeries.X j) = 0
    rw [inv_X_eq, ((hIn j _).2.1 T).2 hj]; simp
  | succ t ih =>
    rw [inv_Z, Function.iterate_succ_apply']
    change kill T (sb S.pp (inv_Z S j t)) = 0
    rw [h2, ih, ← h1, map_zero]

theorem kill_Z_eq_self (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) {T : Fin (m + 1) → Prop} {j : Fin (m + 1)}
    (hj : ¬ T j) (t : ℕ) : kill T (inv_Z S j t) = inv_Z S j t := by
  rw [inv_Z_eq S hSb]; exact ((hIn j _).2.1 T).1 hj

theorem inv_Z_const (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) (j : Fin (m + 1)) (t : ℕ) :
    MvPowerSeries.constantCoeff (inv_Z S j t) = 0 := by
  have h := congrArg (MvPowerSeries.coeff 0) (kill_Z_eq_zero S hSb hIn (T := fun _ => True) (j := j) trivial t)
  rw [kill_coeff, if_pos (by simp)] at h
  simpa using h

theorem inv_Z_norm (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) {a : Fin m → ℕ} {n1 : ℕ} (ha : ∀ i, a i ≤ n1)
    (z : Ix m) (hn : n1 ≤ z.n) (hz : ∀ i, z.a i = a i ∨ z.a i = ⊤) {j : Fin (m + 1)} (hj : ¬ dead z.a j) :
    Cv (dead z.a) (S.rad z.n z.a) (inv_Z S j (z.n - n1)) ∧
      polyradiusGaussNorm (S.rad z.n z.a) (kill (dead z.a) (inv_Z S j (z.n - n1))) = S.rad n1 (fin a) j := by
  have hX : MvPowerSeries.IsRestricted (S.rad n1 (fin a)) (MvPowerSeries.X j : PS m CC) := by
    rw [MvPowerSeries.X_def]; exact MvPowerSeries.isRestricted_monomial _ _ _
  have h := inv_iter S hSb ha hX (z.n - n1)
  rw [Nat.add_sub_cancel' hn] at h
  have hr : ∀ l, ¬ l ≠ j → S.rad z.n z.a l = S.rad z.n (fin a) l := by
    intro l hl
    obtain rfl : l = j := not_not.1 hl
    revert hj
    refine Fin.cases (fun _ => rfl) (fun i hj => ?_) l
    have : z.a i = a i := (hz i).resolve_right fun h => hj ⟨i, rfl, h⟩
    change S.ρ i.succ (z.n - (z.a i).toNat) = S.ρ i.succ (z.n - (fin a i).toNat)
    rw [this]; rfl
  have hk : kill (fun l => l ≠ j) (inv_Z S j (z.n - n1)) = inv_Z S j (z.n - n1) :=
    kill_Z_eq_self S hSb hIn (by simp) _
  have c1 := Cv_congr_radius (fun l => l ≠ j) hr (inv_Z S j (z.n - n1))
  have c2 := polyradiusGaussNorm_kill_congr (fun l => l ≠ j) hr (inv_Z S j (z.n - n1))
  unfold Cv at c1 ⊢
  rw [hk] at c1 c2
  rw [kill_Z_eq_self S hSb hIn hj, c2]
  exact ⟨c1.2 h.1, h.2.trans (polyradiusGaussNorm_X (inv_rad_pos S _ _) j)⟩

theorem inv_Z_small (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) {Ψ : Type} [NormedField Ψ] [NormedAlgebra CC Ψ]
    {T : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} (x : FaceGaussPointField (CC := CC) Ψ T ρ) (j : Fin (m + 1)) (t : ℕ) {η : ℝ}
    (hη : 0 ≤ η)
    (h : ¬ T j → BoundedOnClosedDisc (ρ j) ((fun f => PowerSeries.subst (S.pp j) f)^[t] PowerSeries.X) η) :
    ‖x.ev (ik (inv_Z S j t))‖ ≤ η := by
  by_cases hj : T j
  · have h0 := kill_Z_eq_zero S hSb hIn hj t
    have hc : Cv T ρ (inv_Z S j t) := by
      unfold Cv; rw [h0]; simpa using MvPowerSeries.isRestricted_C ρ (0 : CC)
    rw [(x.gaussPoint_ev_ik_eq_zero_iff hc).2 h0, norm_zero]; exact hη
  · have h1 := ((hIn j _).2.2 ρ η x.pos).1 (h hj)
    rw [← inv_Z_eq S hSb] at h1
    rw [x.ev_norm _ (Cv_of_isRestricted T h1.1), kill_Z_eq_self S hSb hIn hj]
    exact h1.2

theorem inv_Z_zero (hSb : OneVariableSubstitution CC m) (hIn : OneVariableSeriesInclusion CC m) {Ψ : Type} [NormedField Ψ] [NormedAlgebra CC Ψ]
    {T : Fin (m + 1) → Prop} {ρ : Fin (m + 1) → ℝ} (x : FaceGaussPointField (CC := CC) Ψ T ρ) {j : Fin (m + 1)} (hj : T j)
    (t : ℕ) : x.ev (ik (inv_Z S j t)) = 0 :=
  norm_le_zero_iff.1 (inv_Z_small S hSb hIn x j t le_rfl fun h => absurd hj h)

theorem inv_rad_c (n : ℕ) (a : Fin m → ℕ∞) (j : Fin (m + 1)) :
    ∃ c : CC, c ≠ 0 ∧ ‖c‖ = S.rad n a j ∧ S.ρ j 0 ≤ ‖c‖ := by
  obtain ⟨n', h⟩ := inv_rad_ex S n a j
  obtain ⟨c, hc⟩ := S.ρ_norm j n'
  exact ⟨c, norm_pos_iff.1 (by rw [hc]; exact S.ρ_pos _ _), by rw [h, hc],
    by rw [hc]; exact S.ρ_mono j (Nat.zero_le _)⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
