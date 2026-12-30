import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraMaps.OneVariableExpansion

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.T0 MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}
  {K Ψ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra CC K]
  [NontriviallyNormedField Ψ] [NormedAlgebra CC Ψ] {S S' : Fin (m + 1) → Prop} {ρ ρ' : Fin (m + 1) → ℝ}
  {i : Fin (m + 1)}
  {x : FaceGaussPointField (CC := CC) K S ρ} {x' : FaceGaussPointField (CC := CC) Ψ S' ρ'} {ϱ : CC} {φ : T1 K →+* Ψ}

open Classical in
theorem phi_pol_coeff (a : (Fin 1 →₀ ℕ) → K) (s : Finset (Fin 1 →₀ ℕ)) (J : Fin 1 →₀ ℕ) :
    coeff J ((∑ I ∈ s, cT K (a I) * phi_Y K ^ (I 0) : T1 K) : MvPowerSeries (Fin 1) K) =
      if J ∈ s then a J else 0 := by
  rw [AddSubmonoidClass.coe_finsetSum, map_sum]
  simp only [phi_mono, phi_single, coeff_monomial]
  rw [Finset.sum_ite_eq]

theorem norm_ev_mul_pow_le_norm_map_sum (h : Over i ‖ϱ‖ S ρ S' ρ') (h0 : ϱ ≠ 0) (hφ : IsPhi x x' i ϱ φ) (hi : ¬ S' i)
    (hr : ρ' i = ‖ϱ‖) (s : Finset (Fin 1 →₀ ℕ)) (g : (Fin 1 →₀ ℕ) → PS m CC) (hg : ∀ I ∈ s, Cv S ρ (g I))
    {J : Fin 1 →₀ ℕ} (hJ : J ∈ s) : ‖x.ev (ik (g J)) * algebraMap CC K ϱ ^ (J 0)‖ ≤
      ‖φ (∑ I ∈ s, cT K (x.ev (ik (g I)) * algebraMap CC K ϱ ^ (I 0)) * phi_Y K ^ (I 0))‖ := by
  classical
  have hc := Cv_sum₂ s (fun I : Fin 1 →₀ ℕ => kill S (g I) * X i ^ (I 0)) fun I hI => convergentOnFace_kill_mul_X_pow h (hg I hI) _
  have e : φ (∑ I ∈ s, cT K (x.ev (ik (g I)) * algebraMap CC K ϱ ^ (I 0)) * phi_Y K ^ (I 0)) =
      x'.ev (ik (∑ I ∈ s, kill S (g I) * X i ^ (I 0))) := by
    rw [phi_ev_sum h x' s hg, map_sum]
    exact Finset.sum_congr rfl fun I hI => by rw [map_mul φ, map_pow φ, phi_T h h0 hφ (hg I hI)]
  have e2 : kill S (phi_sl i (J 0) (∑ I ∈ s, kill S (g I) * X i ^ (I 0))) = kill S (g J) := by
    ext M
    rw [kill_coeff]
    split_ifs with hM
    · have h1 : (M + Finsupp.single i (J 0) : Fin (m + 1) →₀ ℕ) i = J 0 := by simp [hM i h.1]
      rw [phi_sl_coeff, phi_coeff_sum h.1, h1, phi_single, if_pos hJ, Finsupp.erase_add, Finsupp.erase_single,
        add_zero, Finsupp.erase_of_notMem_support (by simp [hM i h.1])]
    · rw [kill_coeff, if_neg hM]
  rw [e, x'.ev_norm _ hc, norm_mul, norm_pow, norm_algebraMap', x.ev_norm _ (hg J hJ), ← e2]
  exact phi_sl_le h hi hr x'.pos _ _ (polyradiusGaussNorm_nonneg _ _) fun M _ => norm_coeff_mul_le_polyradiusGaussNorm hc M

theorem norm_ev_le_norm_map_sum (h : Over i ‖ϱ‖ S ρ S' ρ') (h0 : ϱ ≠ 0) (hφ : IsPhi x x' i ϱ φ) (hi : ¬ S' i)
    (hr : ρ' i = ‖ϱ‖) (s : Finset (Fin 1 →₀ ℕ)) (y : (Fin 1 →₀ ℕ) → LeafSeriesFractionField m CC) (hy : ∀ I, y I ∈ x.L)
    {J : Fin 1 →₀ ℕ} (hJ : J ∈ s) : ‖x.ev (y J)‖ ≤ ‖φ (∑ I ∈ s, cT K (x.ev (y I)) * phi_Y K ^ (I 0))‖ := by
  classical
  choose F G hF hG hG0 hFG using fun I => (x.mem _).1 (hy I)
  have hn : algebraMap CC K ϱ ≠ 0 := (map_ne_zero _).2 h0
  have cG : Cv S ρ (∏ I ∈ s, G I) := Cv_prod₂ s G fun I _ => hG I
  have nG : x.ev (ik (∏ I ∈ s, G I)) ≠ 0 := fun e => by
    have := (x.gaussPoint_ev_ik_eq_zero_iff cG).1 e
    rw [map_prod] at this
    exact Finset.prod_ne_zero_iff.2 (fun I _ => hG0 I) this
  let g : (Fin 1 →₀ ℕ) → PS m CC := fun I => C (ϱ⁻¹ ^ (I 0)) * (F I * ∏ I' ∈ s.erase I, G I')
  have c1 : ∀ I, Cv S ρ (F I * ∏ I' ∈ s.erase I, G I') := fun I =>
    Cv_mul₂ (hF I) (Cv_prod₂ _ G fun I _ => hG I)
  have e : ∀ I ∈ s, x.ev (ik (g I)) * algebraMap CC K ϱ ^ (I 0) = x.ev (ik (∏ I ∈ s, G I)) * x.ev (y I) :=
    fun I hI => by
      have e1 : ik (F I * ∏ I' ∈ s.erase I, G I') = ik (∏ I ∈ s, G I) * y I := by
        rw [← Finset.mul_prod_erase s G hI, map_mul, map_mul, ← hFG I]; ring
      simp only [g]
      rw [map_mul ik, x.ev_mul _ (x.ik_mem_L_of_Cv (Cv_C₂ S ρ _)) _ (x.ik_mem_L_of_Cv (c1 I)), x.ev_C, e1,
        x.ev_mul _ (x.ik_mem_L_of_Cv cG) _ (hy I), map_pow, map_inv₀, mul_right_comm, ← mul_pow,
        inv_mul_cancel₀ hn, one_pow, one_mul]
  have H := norm_ev_mul_pow_le_norm_map_sum h h0 hφ hi hr s g (fun I _ => Cv_mul₂ (Cv_C₂ S ρ _) (c1 I)) hJ
  rw [e J hJ, Finset.sum_congr rfl fun I hI => by rw [e I hI, map_mul, mul_assoc], ← Finset.mul_sum, map_mul,
    norm_mul, norm_mul] at H
  have h1 := hφ.1 (cT K (x.ev (ik (∏ I ∈ s, G I))))
  rw [tateGaussNorm_const] at h1
  exact le_of_mul_le_mul_left (H.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) (norm_pos_iff.2 nG)

theorem phi_iso (h : Over i ‖ϱ‖ S ρ S' ρ') (h0 : ϱ ≠ 0) (hφ : IsPhi x x' i ϱ φ) (hi : ¬ S' i)
    (hr : ρ' i = ‖ϱ‖) (t : T1 K) : ‖φ t‖ = nT t := by
  classical
  refine le_antisymm (hφ.1 t) (tateGaussNorm_le_of_norm_coeff_le (norm_nonneg _) fun J => le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨s0, hs0⟩ := phi_tr_close t (half_pos hε)
  choose y hy hd using fun I : Fin 1 →₀ ℕ => x.dense (coeff I (t : MvPowerSeries (Fin 1) K)) _ (half_pos hε)
  have H := norm_ev_le_norm_map_sum h h0 hφ hi hr (insert J s0) y hy (Finset.mem_insert_self _ _)
  set u : T1 K := ∑ I ∈ insert J s0, cT K (x.ev (y I)) * phi_Y K ^ (I 0) with hu
  have h1 : nT (t - u) ≤ ε / 2 := tateGaussNorm_le_of_norm_coeff_le (half_pos hε).le fun I => by
    rw [AddSubgroupClass.coe_sub, map_sub, hu, phi_pol_coeff]
    split_ifs with hI
    · exact (hd I).le
    · have := (phi_coeff_le _ I).trans (hs0 _ (Finset.subset_insert J s0))
      rwa [AddSubgroupClass.coe_sub, map_sub, phi_tr_coeff, if_neg hI] at this
  have h2 := (hφ.1 _).trans h1
  rw [map_sub] at h2
  have h3 := norm_sub_norm_le (φ u) (φ t)
  rw [norm_sub_rev] at h3
  linarith [hd J, norm_sub_norm_le (coeff J (t : MvPowerSeries (Fin 1) K)) (x.ev (y J))]

end
end AbsoluteGrothendieck.DifferentialModuleFamily
