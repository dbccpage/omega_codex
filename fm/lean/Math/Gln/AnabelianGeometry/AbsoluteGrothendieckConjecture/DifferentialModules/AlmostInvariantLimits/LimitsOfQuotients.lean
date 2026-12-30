import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantLimits.IterateValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConnectionSubstitutions

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ}

theorem inv1_core (hSb : OneVariableSubstitution CC m) (S : Con p CC μ0 m k r) {H : Set S.G} {ε : ℝ} {e : ℕ} {a : Fin m → ℕ}
    {n1 : ℕ} (hp : 0 < p) (hε : 0 < ε) (hε1 : ε < 1) (ha : ∀ i, a i ≤ n1) (hIP : almostInvariantFromLevel S H ε e a n1)
    (t : ℕ) {Ψ : Type} [NormedField Ψ] [IsUltrametricDist Ψ] [NormedAlgebra CC Ψ] {T : Fin (m + 1) → Prop}
    (hT : ∀ j, ¬ T j) (x : FaceGaussPointField (CC := CC) Ψ T (S.rad (n1 + t) (fin a))) (F : Subfield Ψ)
    (hC : ∀ c, algebraMap CC Ψ c ∈ F) (hZ : ∀ j, x.ev (ik (inv_Z S j t)) ∈ F) (τ : S.G → Ψ →+* Ψ)
    (hτ : ∀ σ y, ‖τ σ y‖ = ‖y‖) (hτe : ∀ σ, ∀ y ∈ x.L, τ σ (x.ev y) = x.ev (S.τK σ y)) {κ : CC} (hκ : κ ≠ 0) {w : Ψ}
    (hw : w ∈ closure {y | ∃ f ∈ S.Dg, ∃ g ∈ S.Dg, y = x.ev (ik f) / x.ev (ik g)}) (hw1 : ‖w‖ ≤ ‖κ‖)
    (hw2 : ∀ σ ∈ H, ‖τ σ w - w‖ ≤ ε * ‖κ‖) : ∃ g ∈ F, ‖(κ⁻¹ • w) ^ p ^ e - g‖ ≤ (p : ℝ)⁻¹ := by
  have hκp : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  have hpp : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hop : ∀ {f : PS m CC}, ConvergesOnOpenPolydisc₃ f → ∀ n, MvPowerSeries.IsRestricted (S.rad n (fin a)) f := fun hf n =>
    hf _ (grp_rad_pos_and_lt_one S.toGrp n _)
  have hcv : ∀ {f : PS m CC}, f ∈ S.Dg → Cv T (S.rad (n1 + t) (fin a)) f := fun hf =>
    Cv_of_isRestricted T (hop (S.Subring_converges _ hf) _)
  have hn : ∀ {f : PS m CC}, Cv T (S.rad (n1 + t) (fin a)) f → S.nm (n1 + t) (fin a) f = ‖x.ev (ik f)‖ := fun hf => by
    rw [x.ev_norm _ hf, inv1_kill hT]; rfl
  obtain ⟨f, hf, g, hg, hg0, hu⟩ : ∃ f ∈ S.Dg, ∃ g ∈ S.Dg, x.ev (ik g) ≠ 0 ∧
      ‖w - x.ev (ik f) / x.ev (ik g)‖ ≤ min ε (p : ℝ)⁻¹ * ‖κ‖ := by
    obtain ⟨_, ⟨f, hf, g, hg, rfl⟩, h⟩ := Metric.mem_closure_iff.1 hw _ (mul_pos (lt_min hε hpp) hκp)
    rw [dist_eq_norm] at h
    by_cases h0 : x.ev (ik g) = 0
    · refine ⟨0, S.Dg.zero_mem, 1, S.Dg.one_mem, by rw [map_one, x.gaussPoint_ev_one]; exact one_ne_zero, ?_⟩
      rw [h0, div_zero] at h
      rw [map_zero, x.gaussPoint_ev_zero, zero_div]
      exact h.le
    · exact ⟨f, hf, g, hg, h0, h.le⟩
  have hu1 := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hκp.le)
  have hu2 := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hκp.le)
  have hun : ‖x.ev (ik f) / x.ev (ik g)‖ ≤ ‖κ‖ := by
    rw [← sub_sub_cancel w (x.ev (ik f) / x.ev (ik g))]
    exact (inv_sub_le _ _).trans (max_le hw1 (hu1.trans (mul_le_of_le_one_left hκp.le hε1.le)))
  have Lf := x.ik_mem_L_of_Cv (hcv hf)
  have Lg := x.ik_mem_L_of_Cv (hcv hg)
  obtain ⟨x0, y0, hx0, hy0, hy00, h⟩ := hIP t κ f g hκ hf hg
    (by rintro rfl; exact hg0 (by rw [map_zero, x.gaussPoint_ev_zero]))
    (by rwa [hn (hcv hf), hn (hcv hg), ← div_le_iff₀ (norm_pos_iff.2 hg0), ← norm_div]) fun σ hσ => by
      have tf := hcv ((S.action_mem_subring_iff σ f).2 hf)
      have tg := hcv ((S.action_mem_subring_iff σ g).2 hg)
      rw [hn (Cv_sub₂ (Cv_mul₂ tf (hcv hg)) (Cv_mul₂ (hcv hf) tg)), hn (hcv hg), map_sub, map_mul, map_mul,
        x.gaussPoint_ev_sub (x.L.mul_mem (x.ik_mem_L_of_Cv tf) Lg) (x.L.mul_mem Lf (x.ik_mem_L_of_Cv tg)),
        x.ev_mul _ (x.ik_mem_L_of_Cv tf) _ Lg, x.ev_mul _ Lf _ (x.ik_mem_L_of_Cv tg), ← S.fieldAction_embedding, ← S.fieldAction_embedding, ← hτe σ _ Lf,
        ← hτe σ _ Lg]
      exact inv1_τ (τ σ) (hτ σ) hg0 hu1 (hw2 σ hσ)
  obtain ⟨X1, -⟩ := inv_iter S hSb ha (hop hx0 n1) t
  obtain ⟨Y1, Y2⟩ := inv_iter S hSb ha (hop hy0 n1) t
  have cX := Cv_of_isRestricted T X1
  have cY := Cv_of_isRestricted T Y1
  have cC := Cv_C₂ T (S.rad (n1 + t) (fin a)) (κ ^ p ^ e)
  have c1 := Cv_pow₂ (hcv hf) (p ^ e)
  have c2 := Cv_pow₂ (hcv hg) (p ^ e)
  have hY0 : x.ev (ik (S.P^[t] y0)) ≠ 0 := fun h0 => hy00 ((polyradiusGaussNorm_eq_zero_iff (inv_rad_pos S _ _) (hop hy0 n1)).1
    (Y2.symm.trans (by rw [hn cY, h0, norm_zero])))
  rw [← Y2, hn (Cv_sub₂ (Cv_mul₂ c1 cY) (Cv_mul₂ (Cv_mul₂ cC c2) cX)), hn cY, hn (hcv hg), map_sub,
    x.gaussPoint_ev_sub (x.ik_mem_L_of_Cv (Cv_mul₂ c1 cY)) (x.ik_mem_L_of_Cv (Cv_mul₂ (Cv_mul₂ cC c2) cX)), map_mul, map_mul,
    x.ev_mul _ (x.ik_mem_L_of_Cv c1) _ (x.ik_mem_L_of_Cv cY), x.ev_mul _ (x.ik_mem_L_of_Cv (Cv_mul₂ cC c2)) _ (x.ik_mem_L_of_Cv cX),
    map_mul, x.ev_mul _ (x.ik_mem_L_of_Cv cC) _ (x.ik_mem_L_of_Cv c2), x.ev_C, map_pow ik f, map_pow ik g, x.gaussPoint_ev_pow Lf,
    x.gaussPoint_ev_pow Lg, map_pow, ← norm_algebraMap' Ψ κ] at h
  have h3 := inv1_div hg0 hY0 ((map_ne_zero _).2 hκ) h
  obtain ⟨q, hq, h4⟩ := Metric.mem_closure_iff.1 (F.topologicalClosure.div_mem
    (inv1_closure hSb S ha t hT x F hC hZ (hop hx0 n1)) (inv1_closure hSb S ha t hT x F hC hZ (hop hy0 n1))) _ hpp
  rw [dist_eq_norm] at h4
  refine ⟨q, hq, ?_⟩
  rw [Algebra.smul_def, map_inv₀]
  exact inv1_fin hκp (norm_algebraMap' Ψ κ) hw1 hun hu2 h3 h4.le

end
end AbsoluteGrothendieck.DifferentialModuleFamily
