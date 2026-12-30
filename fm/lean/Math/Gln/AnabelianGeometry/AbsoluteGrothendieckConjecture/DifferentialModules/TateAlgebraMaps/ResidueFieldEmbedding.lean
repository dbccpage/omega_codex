import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ContinuousExtension

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.T0 MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}
  {K Ψ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra CC K]
  [NontriviallyNormedField Ψ] [NormedAlgebra CC Ψ] {S S' : Fin (m + 1) → Prop} {ρ ρ' : Fin (m + 1) → ℝ}
  {i : Fin (m + 1)}

theorem kill_kill_of_over {r : ℝ} (h : Over i r S ρ S' ρ') (f : PS m CC) : kill S' (kill S f) = kill S f := by
  classical
  ext I
  rw [kill_coeff, kill_coeff]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · refine absurd (fun j hj => h2 j ?_) h1
    by_cases e : j = i
    · rw [e]; exact h.1
    · exact (h.2.1 j e).1 hj
  · rfl

theorem convergentOnFace_kill_of_over {r : ℝ} (h : Over i r S ρ S' ρ') {f : PS m CC} (hf : Cv S ρ f) : Cv S' ρ' (kill S f) := by
  unfold Cv
  rw [kill_kill_of_over h]
  exact (Cv_congr_radius S h.2.2.1 f).2 hf

theorem phi_norm_kill {r : ℝ} (h : Over i r S ρ S' ρ') (x : FaceGaussPointField (CC := CC) K S ρ) (x' : FaceGaussPointField (CC := CC) Ψ S' ρ')
    {f : PS m CC} (hf : Cv S ρ f) : ‖x'.ev (ik (kill S f))‖ = ‖x.ev (ik f)‖ := by
  rw [x'.ev_norm _ (convergentOnFace_kill_of_over h hf), kill_kill_of_over h, x.ev_norm _ hf, polyradiusGaussNorm_kill_congr S h.2.2.1]

theorem phi_emb [CompleteSpace Ψ] {r : ℝ} (h : Over i r S ρ S' ρ') (x : FaceGaussPointField (CC := CC) K S ρ)
    (x' : FaceGaussPointField (CC := CC) Ψ S' ρ') :
    ∃ e : K →+* Ψ, (∀ a, ‖e a‖ = ‖a‖) ∧ ∀ f, Cv S ρ f → e (x.ev (ik f)) = x'.ev (ik (kill S f)) := by
  let E : PS m CC → Ψ := fun f => x'.ev (ik (kill S f))
  have hL : ∀ f, Cv S ρ f → ik (kill S f) ∈ x'.L := fun f hf => x'.ik_mem_L_of_Cv (convergentOnFace_kill_of_over h hf)
  have Em : ∀ f g, Cv S ρ f → Cv S ρ g → E (f * g) = E f * E g := fun f g hf hg => by
    simp only [E, map_mul]; exact x'.ev_mul _ (hL f hf) _ (hL g hg)
  have Ea : ∀ f g, Cv S ρ f → Cv S ρ g → E (f + g) = E f + E g := fun f g hf hg => by
    simp only [E, map_add]; exact x'.ev_add _ (hL f hf) _ (hL g hg)
  have E1 : E 1 = 1 := by simp only [E, map_one]; exact x'.gaussPoint_ev_one
  have E0 : E 0 = 0 := by simp only [E, map_zero]; exact x'.gaussPoint_ev_zero
  have En : ∀ g, Cv S ρ g → kill S g ≠ 0 → E g ≠ 0 := fun g hg h0 he => by
    have := phi_norm_kill h x x' hg
    rw [show x'.ev (ik (kill S g)) = 0 from he, norm_zero, eq_comm, norm_eq_zero] at this
    exact h0 ((x.gaussPoint_ev_ik_eq_zero_iff hg).1 this)
  choose F G hF hG hG0 hFG using fun y : x.L => (x.mem y).1 y.2
  have sp : ∀ (y : x.L) f g, Cv S ρ f → Cv S ρ g → kill S g ≠ 0 → (y : LeafSeriesFractionField m CC) * ik g = ik f →
      E (F y) / E (G y) = E f / E g := fun y f g hf hg h0 hy => by
    have e : F y * g = f * G y := IsFractionRing.injective (PS m CC) (LeafSeriesFractionField m CC) (by
      change ik (F y * g) = ik (f * G y)
      rw [map_mul, map_mul, ← hFG y, ← hy]; ring)
    rw [div_eq_div_iff (En _ (hG y) (hG0 y)) (En _ hg h0), ← Em _ _ (hF y) hg, e, Em _ _ hf (hG y)]
  have c1 : Cv S ρ (1 : PS m CC) := FaceGaussPointField.Cv_one₂
  have k1 : kill S (1 : PS m CC) ≠ 0 := by rw [map_one]; exact one_ne_zero
  have k2 : ∀ a b : x.L, kill S (G a * G b) ≠ 0 := fun a b => by
    rw [map_mul]; exact mul_ne_zero (hG0 a) (hG0 b)
  let Θ : x.L →+* Ψ :=
    { toFun := fun y => E (F y) / E (G y)
      map_one' := by rw [sp 1 1 1 c1 c1 k1 (by simp), E1, div_one]
      map_zero' := by rw [sp 0 0 1 (faceConvergentSubring S ρ).zero_mem c1 k1 (by simp), E0, zero_div]
      map_mul' := fun a b => by
        rw [sp (a * b) (F a * F b) (G a * G b) (Cv_mul₂ (hF a) (hF b)) (Cv_mul₂ (hG a) (hG b)) (k2 a b)
          (by rw [map_mul, map_mul, ← hFG a, ← hFG b, Subring.coe_mul]; ring),
          Em _ _ (hF a) (hF b), Em _ _ (hG a) (hG b), div_mul_div_comm]
      map_add' := fun a b => by
        rw [sp (a + b) (F a * G b + G a * F b) (G a * G b)
          (Cv_add₂ (Cv_mul₂ (hF a) (hG b)) (Cv_mul₂ (hG a) (hF b))) (Cv_mul₂ (hG a) (hG b)) (k2 a b)
          (by rw [map_add, map_mul, map_mul, map_mul, ← hFG a, ← hFG b, Subring.coe_add]; ring),
          Ea _ _ (Cv_mul₂ (hF a) (hG b)) (Cv_mul₂ (hG a) (hF b)), Em _ _ (hF a) (hG b),
          Em _ _ (hG a) (hF b), Em _ _ (hG a) (hG b),
          div_add_div _ _ (En _ (hG a) (hG0 a)) (En _ (hG b) (hG0 b))] }
  obtain ⟨e, -, he, hle⟩ := x.exists_continuous_extension_ringHom Θ (C := 1) fun y => by
    change ‖E (F y) / E (G y)‖ ≤ _
    rw [one_mul, x.gaussPoint_ev_eq_div (hF y) (hG y) (hG0 y) (hFG y), norm_div, norm_div,
      phi_norm_kill h x x' (hF y), phi_norm_kill h x x' (hG y)]
  refine ⟨e, fun a => ?_, fun f hf => ?_⟩
  · refine le_antisymm (by simpa using hle a) ?_
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have h1 := hle a⁻¹
      rw [one_mul, map_inv₀, norm_inv, norm_inv] at h1
      exact (inv_le_inv₀ (norm_pos_iff.2 ((map_ne_zero e).2 ha)) (norm_pos_iff.2 ha)).1 h1
  · rw [he ⟨ik f, x.ik_mem_L_of_Cv hf⟩]
    change E (F _) / E (G _) = E f
    rw [sp _ f 1 hf c1 k1 (by simp), E1, div_one]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
