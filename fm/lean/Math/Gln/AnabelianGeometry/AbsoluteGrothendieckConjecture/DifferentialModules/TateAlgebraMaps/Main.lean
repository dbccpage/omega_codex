import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraMaps.GaussPointIsometry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraMaps.Units

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.T0 MvPowerSeries Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}
  {K Ψ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra CC K]
  [NontriviallyNormedField Ψ] [NormedAlgebra CC Ψ] {S S' : Fin (m + 1) → Prop} {ρ ρ' : Fin (m + 1) → ℝ}
  {i : Fin (m + 1)}
  {x : FaceGaussPointField (CC := CC) K S ρ} {x' : FaceGaussPointField (CC := CC) Ψ S' ρ'} {ϱ : CC} {φ : T1 K →+* Ψ}

theorem eq_tateVariable_of_coe_eq_X {t : T1 K} (ht : (t : MvPowerSeries (Fin 1) K) = X 0) : t = phi_Y K := Subtype.ext ht

theorem kill_X_eq_zero {S : Fin (m + 1) → Prop} (hi : S i) : kill S (X i : PS m CC) = 0 := by
  classical
  ext I
  rw [kill_coeff, coeff_X]
  split_ifs with h1 h2
  · have := h1 i hi
    simp [h2] at this
  all_goals rfl

theorem kill_X_of_not {S : Fin (m + 1) → Prop} (hi : ¬ S i) : kill S (X i : PS m CC) = X i := by
  classical
  ext I
  rw [kill_coeff]
  split_ifs with h1
  · rfl
  · rw [coeff_X, if_neg]
    rintro rfl
    exact h1 fun j hj => Finsupp.single_eq_of_ne fun e => hi (e ▸ hj)

theorem phi_tr_poly (t : T1 K) (s : Finset (Fin 1 →₀ ℕ)) :
    ∃ P : MvPolynomial (Fin 1) K, ((phi_tr t s : T1 K) : MvPowerSeries (Fin 1) K) = P := by
  classical
  refine ⟨∑ I ∈ s, MvPolynomial.monomial I (coeff I (t : MvPowerSeries (Fin 1) K)), ?_⟩
  ext J
  rw [phi_tr_coeff, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem phi_tr_tend (hφ : ∀ t, ‖φ t‖ ≤ nT t) (t : T1 K) : Tendsto (fun s => φ (phi_tr t s)) atTop (𝓝 (φ t)) := by
  simp only [phi_tr, map_sum, map_mul, map_pow]
  exact phi_rep φ hφ t

theorem phi_dense (h : Over i ‖ϱ‖ S ρ S' ρ') (h0 : ϱ ≠ 0) (hφ : IsPhi x x' i ϱ φ) (hi : ¬ S' i)
    (hr : ρ' i = ‖ϱ‖) (z : Ψ) (ε : ℝ) (hε : 0 < ε) : ∃ a b : T1 K,
      (∃ pa : MvPolynomial (Fin 1) K, (a : MvPowerSeries (Fin 1) K) = pa) ∧
      (∃ pb : MvPolynomial (Fin 1) K, (b : MvPowerSeries (Fin 1) K) = pb) ∧ b ≠ 0 ∧ ‖z - φ a / φ b‖ < ε := by
  obtain ⟨y, hy, hz⟩ := x'.dense z ε hε
  obtain ⟨f, g, hf, hg, hg0, e⟩ := (x'.mem y).1 hy
  obtain ⟨a, ha⟩ := phi_lift x h0 h hi hr x'.pos hf
  obtain ⟨b, hb⟩ := phi_lift x h0 h hi hr x'.pos hg
  have hb0 : φ b ≠ 0 := by
    rw [hb Ψ S' ρ' x' φ h hφ hg]; exact fun h1 => hg0 ((x'.gaussPoint_ev_ik_eq_zero_iff hg).1 h1)
  rw [x'.gaussPoint_ev_eq_div hf hg hg0 e, ← ha Ψ S' ρ' x' φ h hφ hf, ← hb Ψ S' ρ' x' φ h hφ hg] at hz
  have T := (((phi_tr_tend hφ.1 a).div (phi_tr_tend hφ.1 b) hb0).const_sub z).norm
  obtain ⟨s, h1, h2⟩ := ((T.eventually (gt_mem_nhds hz)).and ((phi_tr_tend hφ.1 b).eventually_ne hb0)).exists
  exact ⟨_, _, phi_tr_poly a s, phi_tr_poly b s, fun h3 => h2 (by rw [h3, map_zero]), h1⟩

theorem phi_uniq {φ' : T1 K →+* Ψ} (h : IsPhi x x' i ϱ φ) (h' : IsPhi x x' i ϱ φ') : φ = φ' := by
  refine phi_eq_of φ φ' h.1 h'.1 (map_tateConst_eq_of_dense φ φ' h.1 h'.1 {z | ∃ y ∈ x.L, x.ev y = z} (fun a ε hε => ?_) ?_)
    ((h.2.2 _ phi_Y_coe).trans (h'.2.2 _ phi_Y_coe).symm)
  · obtain ⟨y, hy, h1⟩ := x.dense a ε hε
    exact ⟨_, ⟨y, hy, rfl⟩, h1⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨f, g, hf, hg, hg0, e⟩ := (x.mem y).1 hy
    rw [x.gaussPoint_ev_eq_div hf hg hg0 e]
    change (φ.comp (cT K)) _ = (φ'.comp (cT K)) _
    rw [map_div₀, map_div₀]
    simp only [RingHom.comp_apply, h.2.1 f hf, h.2.1 g hg, h'.2.1 f hf, h'.2.1 g hg]

theorem phi_ex [IsUltrametricDist Ψ] [CompleteSpace Ψ] (h : Over i ‖ϱ‖ S ρ S' ρ') :
    ∃ φ, IsPhi x x' i ϱ φ := by
  obtain ⟨e, he, hx⟩ := phi_emb h x x'
  have hη : ‖ϱ⁻¹ • x'.ev (ik (X i))‖ ≤ 1 := by
    rw [norm_smul, norm_inv, x'.ev_norm _ (convergentOnFace_X S' ρ' i)]
    refine inv_mul_le_one_of_le₀ ?_ (norm_nonneg _)
    by_cases hi : S' i
    · rw [kill_X_eq_zero hi]; simp [polyradiusGaussNorm]
    · rw [kill_X_of_not hi, polyradiusGaussNorm_X x'.pos]; exact h.2.2.2 hi
  exact ⟨phi_ev e _ he hη, phi_ev_le he hη, fun f hf => by rw [tateEval_const, hx f hf],
    fun t ht => by rw [eq_tateVariable_of_coe_eq_X ht, phi_ev_Y]⟩
end

theorem phi_main (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] (m : ℕ) : TateAlgebraMapsExist CC m := by
  intro K _ _ _ _ S ρ x i ϱ h0
  refine ⟨fun Ψ _ _ _ _ S' ρ' x' h => ⟨phi_ex h, fun φ φ' => phi_uniq, fun φ hφ hi hr =>
    ⟨phi_iso h h0 hφ hi hr, phi_dense h h0 hφ hi hr⟩⟩, fun hi => ⟨fun t => phi_coeff_le t 0, fun f hf => ?_,
    fun t ht => ?_⟩, fun f hi hf => ?_, phi_unit⟩
  · rw [x.gaussPoint_ev_ik_kill hf]
    exact constantCoeff_C (σ := Fin 1) (x.ev (ik f))
  · rw [(x.gaussPoint_ev_ik_eq_zero_iff (convergentOnFace_X S ρ i)).2 (kill_X_eq_zero hi), smul_zero]
    change constantCoeff (t : MvPowerSeries (Fin 1) K) = 0
    rw [ht, constantCoeff_X]
  · have hr : 0 < ‖ϱ‖ := norm_pos_iff.2 h0
    obtain ⟨t, ht⟩ := phi_lift x h0 (S0 := fun j => S j ∧ j ≠ i) (ρ0 := Function.update ρ i ‖ϱ‖)
      ⟨hi, fun j hj => and_iff_left hj, fun j hj => Function.update_of_ne (fun e : j = i => hj (e ▸ hi)) _ _,
        fun _ => (Function.update_self ..).le⟩ (fun h => h.2 rfl) (Function.update_self ..)
      (fun j => by rw [Function.update_apply]; split_ifs; exacts [hr, x.pos j]) hf
    exact ⟨t, fun Ψ _ _ _ _ S' ρ' x' φ h hφ =>
      ⟨convergentOnFace_of_update_radius h x'.pos hr x.pos hf, ht Ψ S' ρ' x' φ h hφ (convergentOnFace_of_update_radius h x'.pos hr x.pos hf)⟩⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
