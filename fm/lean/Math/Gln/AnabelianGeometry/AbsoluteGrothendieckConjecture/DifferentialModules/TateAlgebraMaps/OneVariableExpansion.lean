import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraMaps.Slices
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraMaps.Evaluation

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.T0 MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}
  {K Ψ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra CC K]
  [NontriviallyNormedField Ψ] [NormedAlgebra CC Ψ] {S S' : Fin (m + 1) → Prop} {ρ ρ' : Fin (m + 1) → ℝ}
  {i : Fin (m + 1)}
  {x : FaceGaussPointField (CC := CC) K S ρ} {x' : FaceGaussPointField (CC := CC) Ψ S' ρ'} {ϱ : CC} {φ : T1 K →+* Ψ}

theorem convergentOnFace_X (S : Fin (m + 1) → Prop) (ρ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : Cv S ρ (X i : PS m CC) :=
  Cv_of_isRestricted S (by rw [X_def]; exact isRestricted_monomial _ _ _)

theorem convergentOnFace_of_update_radius {r : ℝ} (h : Over i r S ρ S' ρ') (hp : ∀ j, 0 < ρ' j) (hr : 0 < r) (hp0 : ∀ j, 0 < ρ j)
    {f : PS m CC} (hf : Cv (fun j => S j ∧ j ≠ i) (Function.update ρ i r) f) : Cv S' ρ' f := by
  classical
  have hq : ∀ j, 0 < Function.update ρ i r j := fun j => by
    rw [Function.update_apply]; split_ifs; exacts [hr, hp0 j]
  refine squeeze_zero (fun J => mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hp _).le) (fun J => ?_) hf
  rw [kill_coeff]
  split_ifs with hJ
  · rw [kill_coeff, if_pos fun j hj => hJ j ((h.2.1 j hj.2).2 hj.1)]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => pow_nonneg (hp j).le _) fun j hj =>
      pow_le_pow_left₀ (hp j).le ?_ _) (norm_nonneg _)
    have h1 : ¬ S' j := fun h1 => Finsupp.mem_support_iff.1 hj (hJ j h1)
    by_cases e : j = i
    · subst e; rw [Function.update_self]; exact h.2.2.2 h1
    · rw [Function.update_of_ne e, h.2.2.1 j fun h2 => h1 ((h.2.1 j e).2 h2)]
  · rw [norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hq _).le

theorem phi_T {r : ℝ} (h : Over i r S ρ S' ρ') (h0 : ϱ ≠ 0) (hφ : IsPhi x x' i ϱ φ) {g : PS m CC}
    (hg : Cv S ρ g) (k : ℕ) :
    φ (cT K (x.ev (ik g) * algebraMap CC K ϱ ^ k)) * φ (phi_Y K) ^ k = x'.ev (ik (kill S g * X i ^ k)) := by
  have hc := hφ.2.1 _ (Cv_C₂ S ρ ϱ)
  rw [x.ev_C, kill_C₂, x'.ev_C] at hc
  have hX := x'.ik_mem_L_of_Cv (convergentOnFace_X S' ρ' i)
  have hn : algebraMap CC Ψ ϱ ≠ 0 := (map_ne_zero _).2 h0
  rw [map_mul, map_mul, map_pow, map_pow, hc, hφ.2.1 g hg, hφ.2.2 _ phi_Y_coe, map_mul ik, map_pow ik,
    x'.ev_mul _ (x'.ik_mem_L_of_Cv (convergentOnFace_kill_of_over h hg)) _ (x'.L.pow_mem hX k), x'.gaussPoint_ev_pow hX, mul_assoc, ← mul_pow,
    Algebra.smul_def, map_inv₀, mul_inv_cancel_left₀ hn]

theorem convergentOnFace_kill_mul_X_pow {r : ℝ} (h : Over i r S ρ S' ρ') {g : PS m CC} (hg : Cv S ρ g) (k : ℕ) :
    Cv S' ρ' (kill S g * X i ^ k) := Cv_mul₂ (convergentOnFace_kill_of_over h hg) (Cv_pow₂ (convergentOnFace_X S' ρ' i) k)

theorem phi_ev_sum {r : ℝ} (h : Over i r S ρ S' ρ') (x' : FaceGaussPointField (CC := CC) Ψ S' ρ') {g : (Fin 1 →₀ ℕ) → PS m CC}
    (s : Finset (Fin 1 →₀ ℕ)) (hg : ∀ I ∈ s, Cv S ρ (g I)) :
    x'.ev (ik (∑ I ∈ s, kill S (g I) * X i ^ (I 0))) = ∑ I ∈ s, x'.ev (ik (kill S (g I) * X i ^ (I 0))) := by
  rw [map_sum, x'.gaussPoint_ev_sum _ _ fun I hI => x'.ik_mem_L_of_Cv (convergentOnFace_kill_mul_X_pow h (hg I hI) _)]

theorem phi_hs {r : ℝ} (h : Over i r S ρ S' ρ') (x' : FaceGaussPointField (CC := CC) Ψ S' ρ') {f : PS m CC} (hf : Cv S' ρ' f)
    (hs : ∀ k, Cv S ρ (phi_sl i k f)) :
    HasSum (fun I : Fin 1 →₀ ℕ => x'.ev (ik (kill S (phi_sl i (I 0) f) * X i ^ (I 0)))) (x'.ev (ik f)) := by
  classical
  change Tendsto (fun s : Finset (Fin 1 →₀ ℕ) => _) atTop (𝓝 _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have fin := eventually_cofinite.1 (Tendsto.eventually hf (gt_mem_nhds (half_pos hε)))
  refine ⟨fin.toFinset.image fun M => Finsupp.single 0 (M i), fun s hs0 => ?_⟩
  have hc := Cv_sum₂ s (fun I : Fin 1 →₀ ℕ => kill S (phi_sl i (I 0) f) * X i ^ (I 0))
    fun I _ => convergentOnFace_kill_mul_X_pow h (hs _) _
  rw [← phi_ev_sum h x' (g := fun I => phi_sl i (I 0) f) s fun I _ => hs _, dist_eq_norm, norm_sub_rev,
    ← x'.gaussPoint_ev_sub (x'.ik_mem_L_of_Cv hf) (x'.ik_mem_L_of_Cv hc), ← map_sub, x'.ev_norm _ (Cv_sub₂ hf hc)]
  refine (polyradiusGaussNorm_le_of_forall_le (half_pos hε).le fun M => ?_).trans_lt (half_lt_self hε)
  rw [kill_coeff]
  split_ifs with hM
  · rw [map_sub, phi_coeff_sum h.1 (fun I => phi_sl i (I 0) f)]
    split_ifs with h1
    · rw [kill_coeff, if_pos, phi_sl_coeff, Finsupp.single_eq_same, Finsupp.erase_add_single, sub_self, norm_zero,
        zero_mul]
      · exact (half_pos hε).le
      · intro j hj
        by_cases e : j = i
        · rw [e]; exact Finsupp.erase_same
        · rw [Finsupp.erase_ne e]; exact hM j ((h.2.1 j e).2 hj)
    · rw [sub_zero]
      by_contra h2
      refine h1 (hs0 (Finset.mem_image.2 ⟨M, fin.mem_toFinset.2 fun h3 => h2 (le_of_lt ?_), rfl⟩))
      rwa [kill_coeff, if_pos hM] at h3
  · rw [norm_zero, zero_mul]; exact (half_pos hε).le

theorem phi_lift {S0 : Fin (m + 1) → Prop} {ρ0 : Fin (m + 1) → ℝ} (x : FaceGaussPointField (CC := CC) K S ρ) (h0 : ϱ ≠ 0)
    (h : Over i ‖ϱ‖ S ρ S0 ρ0) (hi : ¬ S0 i) (hr : ρ0 i = ‖ϱ‖) (hp : ∀ j, 0 < ρ0 j) {f : PS m CC}
    (hf : Cv S0 ρ0 f) : ∃ t : T1 K, ∀ (Ψ : Type) [NontriviallyNormedField Ψ] [NormedAlgebra CC Ψ]
      (S' : Fin (m + 1) → Prop) (ρ' : Fin (m + 1) → ℝ) (x' : FaceGaussPointField (CC := CC) Ψ S' ρ') (φ : T1 K →+* Ψ),
      Over i ‖ϱ‖ S ρ S' ρ' → IsPhi x x' i ϱ φ → Cv S' ρ' f → φ t = x'.ev (ik f) := by
  have hs := convergentOnFace_slice h hi hr hp x.pos hf
  let u : MvPowerSeries (Fin 1) K := fun I => x.ev (ik (phi_sl i (I 0) f)) * algebraMap CC K ϱ ^ (I 0)
  have hu : IsRestricted (fun _ : Fin 1 => (1 : ℝ)) u := (phi_sl_tend h hi hr hp hf).congr fun I => by
    rw [finsupp_prod_one_pow_fin_one₂, mul_one]
    change _ = ‖x.ev _ * _‖
    rw [norm_mul, norm_pow, norm_algebraMap', x.ev_norm _ (hs _)]
  refine ⟨⟨u, hu⟩, fun Ψ _ _ S' ρ' x' φ h' hφ hf' => (phi_rep φ hφ.1 _).unique ?_⟩
  have := phi_hs h' x' hf' hs
  simp only [← phi_T h' h0 hφ (hs _)] at this
  exact this

end
end AbsoluteGrothendieck.DifferentialModuleFamily
