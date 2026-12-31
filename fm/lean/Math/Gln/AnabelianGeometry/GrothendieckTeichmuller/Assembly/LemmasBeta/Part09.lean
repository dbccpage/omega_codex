import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part04
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

theorem xi_ex {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (ι : K →+* ℂ) (h1 : 0 < d) {z : ℂ}
    (hz : f.eval₂ ι z = 0) (nz : ∀ p : K[X], p ≠ 0 → p.natDegree ≤ d → p.eval₂ ι z ≠ 0) :
    ∃ ε δ, Z.IsGoodBox D ι z ε δ := by
  have zx : ∀ x : K, z - ι x ≠ 0 := fun x => by
    simpa using nz (X - C x) (X_sub_C_ne_zero _) (by rw [natDegree_X_sub_C]; omega)
  have cp : ∀ l : K × K[X], Continuous fun w : ℂ × ℂ => (w.1 - ι l.1) * (w.1 ^ d + w.2) - l.2.eval₂ ι w.1 :=
    fun l => by have := continuous_polynomial_eval2_complex ι l.2; fun_prop
  have f0 := eval_eq_sub_mul_pow_sub_eval (ι := ι) (X_sub_C_j0_mul_X_pow_sub_eq D) z
  rw [hz] at f0
  have e1 : ∀ᶠ w : ℂ × ℂ in 𝓝 (z, 0), ‖Z.fb D ι (w.1, w.1 ^ d + w.2)‖ < 1 :=
    ContinuousAt.eventually_lt (cp D.j0.1).norm.continuousAt continuousAt_const (by simp [Z.fb, ← f0])
  have e2 : ∀ᶠ w : ℂ × ℂ in 𝓝 (z, 0), ∀ l ∈ D.Pl, (X - C l.1) * X ^ d - l.2 ≠ f →
      (w.1 - ι l.1) * (w.1 ^ d + w.2) - l.2.eval₂ ι w.1 ≠ 0 :=
    (eventually_all_finset _).2 fun l hl => eventually_imp_distrib_left.2 fun hn =>
      (cp l).continuousAt.eventually_ne fun e => by
        refine nz (C (D.j0.1.1 - l.1) * X ^ d + (D.j0.1.2 - l.2)) (fun k => hn ?_)
          ((natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _)
            ((natDegree_sub_le _ _).trans (max_le (D.deg.2 _ D.j0.2) (D.deg.2 _ hl))))) ?_
        · rw [map_sub] at k; linear_combination k + X_sub_C_j0_mul_X_pow_sub_eq D
        · simp [eval₂_pow] at e ⊢
          linear_combination e + f0
  have e3 : ∀ᶠ w : ℂ × ℂ in 𝓝 (z, 0), ∀ h ∈ D.Gr, h ≠ X ^ d → ‖w.2‖ < ‖h.eval₂ ι w.1 - w.1 ^ d‖ :=
    (eventually_all_finset _).2 fun h hh => eventually_imp_distrib_left.2 fun hn =>
      ContinuousAt.eventually_lt (by fun_prop) (by have := continuous_polynomial_eval2_complex ι h; fun_prop) (by
        simpa using nz (h - X ^ d) (sub_ne_zero.2 hn)
          ((natDegree_sub_le _ _).trans (max_le (D.deg.1 _ hh) (by simp))))
  obtain ⟨r, r0, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((e1.and e2).and e3)
  have hr' := fun (t a : ℂ) (p : ‖t - z‖ ≤ r) (q : ‖a‖ ≤ r) => hr (x := (t, a)) (by
    simp [Prod.dist_eq, dist_eq_norm, p, q])
  have e4 : ∀ᶠ t in 𝓝 z, ∀ x ∈ D.S, t ≠ ι x :=
    (eventually_all_finset _).2 fun x _ => eventually_ne_nhds (sub_ne_zero.1 (zx x))
  have e5 : ∀ᶠ t in 𝓝 z, Bad D ι t → t = z := by
    have := ((finite_setOf_bad D ι).subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds
      (x := z) (by simp)
    filter_upwards [this] with t a c
    by_contra b
    exact a ⟨c, b⟩
  have e6 : ∀ᶠ t in 𝓝 z, ‖f.eval₂ ι t‖ < r / 2 * ‖t - ι D.j0.1.1‖ :=
    ContinuousAt.eventually_lt (continuous_polynomial_eval2_complex ι f).norm.continuousAt (by fun_prop)
      (by rw [hz, norm_zero]; exact mul_pos (half_pos r0) (norm_pos_iff.2 (zx _)))
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ((e4.and (e5.and e6)).and
    (Metric.closedBall_mem_nhds z r0))
  simp only [dist_eq_norm] at hδ
  refine ⟨r, δ, ⟨r0, δ0, hz⟩, fun t ht => ⟨(hδ ht).1.1, (hδ ht).1.2.1, (hδ ht).1.2.2, fun h hh hn => ?_⟩,
    fun u hu => ?_⟩
  · simpa [abs_of_pos r0] using (hr' t r (hδ ht).2 (by simp [abs_of_pos r0])).2 h hh hn
  · have := (hr' u.1 (Z.fa d u) (hδ hu.1).2 hu.2.le).1
    simp only [Z.fa, add_sub_cancel] at this
    exact ⟨this.1, fun l hl e => by_contra fun hn => this.2 l hl hn (sub_eq_zero.2 e)⟩

theorem xiClauseSix_holds : Z.xiClauseSix := fun L wr K _ ι d f h1 h2 h3 h4 h5 D z hz => by
  refine ⟨xi_ex D ι h1 hz (eval2_ne_zero_of_natDegree_le_of_root ι L.rt h1 h3 h4 h5 hz), fun ε δ gb => ?_⟩
  obtain ⟨φ, ω, cφ, cω, hf, n1, n2, n3⟩ := exists_factor_functions_ne_zero_at_root ι L.rt h1 h3 h4 h5 hz
  have n3 := n3 _ _ (D.deg.2 _ D.j0.2) (X_sub_C_j0_mul_X_pow_sub_eq D)
  set δ0 := ι D.j0.1.1 with hδ0
  let u0 : ℂ → ℂ := fun t => φ t + (t - δ0) * ω t
  have cu : Continuous u0 := by fun_prop
  have near : ∀ g : ℂ → ℂ, Continuous g → ∀ c > 0, ∀ᶠ t in 𝓝 z, ‖g t - g z‖ < c := fun g hg c hc =>
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hc)
  have p1 := norm_pos_iff.2 n1
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (((near _ cω _ (norm_pos_iff.2 n2)).and
    (near _ cu _ (norm_pos_iff.2 n3))).and ((near _ cφ _ (half_pos p1)).and
    ((near (· ^ d) (by fun_prop) _ gb.pos.1).and (near id continuous_id _ gb.pos.2.1))))
  filter_upwards [Ioo_mem_nhdsGT r0] with ρ hρ
  have nρ : ‖(ρ : ℂ)‖ = ρ := by simp [hρ.1.le]
  have hs := fun s : ℝ => hr (y := z + ρ * unitCirclePoint₂ s) (by simp [xa_norm, abs_of_pos hρ.1, hρ.2])
  have hb : ∀ t p, Z.fb D ι (t, p) = (t - z) * φ t + (t - δ0) * (p - t ^ d) := fun t p => by
    rw [← (hf t).1, eval_eq_sub_mul_pow_sub_eval (X_sub_C_j0_mul_X_pow_sub_eq D), Z.fb]; ring
  have wn : ∀ (F : ℂ × ℂ → ℂ) (g : ℂ → ℂ), Continuous g → (∀ t, F (t, z ^ d) = (t - z) * g t) →
      (∀ s : ℝ, ‖g (z + ρ * unitCirclePoint₂ s) - g z‖ < ‖g z‖) → Z.HasWindingAlong F (fun s => arc z ρ d (unitCirclePoint₂ s)) 1 := by
    intro F g hg e k
    obtain ⟨θ, a, b⟩ := wr ⟨fun s => ρ * unitCirclePoint₂ s * g (z + ρ * unitCirclePoint₂ s), by fun_prop⟩ (ρ * g z) 1
      (by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one]) fun s => by
        show ‖ρ * unitCirclePoint₂ s * g (z + ρ * unitCirclePoint₂ s) - _‖ < _
        rw [zpow_one, mul_right_comm _ (g z), ← mul_sub, norm_mul, norm_mul, norm_mul, xa_norm, mul_one, nρ]
        exact mul_lt_mul_of_pos_left (k s) hρ.1
    exact ⟨θ, fun s => by rw [← a]; simp [arc, e], b⟩
  refine ⟨fun s => ⟨(hs s).2.2.2, by rw [Z.fa, norm_sub_rev]; exact (hs s).2.2.1⟩,
    wn _ ω cω (fun t => (hf t).2) fun s => (hs s).1.1,
    wn _ u0 cu (fun t => by rw [hb, (hf t).2]; ring) fun s => (hs s).1.2,
    ρ * (‖φ z‖ / 2) / (‖z - δ0‖ + ρ), by have := hρ.1; positivity, fun γ h01 hγ => ?_⟩
  have cb : Continuous (Z.fb D ι) := by
    have := continuous_polynomial_eval2_complex ι D.j0.1.2
    unfold Z.fb; fun_prop
  obtain ⟨θ, a, b⟩ := wr ⟨fun s => Z.fb D ι (γ s), by fun_prop⟩ (ρ * φ z) 1 (congrArg (Z.fb D ι) h01)
    fun s => by
      show ‖Z.fb D ι ((γ s).1, (γ s).2) - _‖ < _
      have k1 := (hγ s).2
      have k2 := (hs s).2.1
      have k3 : ‖z + ρ * unitCirclePoint₂ s - δ0‖ ≤ ‖z - δ0‖ + ρ := by
        rw [add_sub_right_comm]
        exact (norm_add_le _ _).trans_eq (by rw [norm_mul, xa_norm, mul_one, nρ])
      have k4 := hρ.1
      rw [lt_div_iff₀ (by positivity)] at k1
      have e : Z.fb D ι ((γ s).1, (γ s).2) - ρ * φ z * unitCirclePoint₂ s ^ (1 : ℤ) =
          ρ * unitCirclePoint₂ s * (φ (z + ρ * unitCirclePoint₂ s) - φ z) + (z + ρ * unitCirclePoint₂ s - δ0) * Z.fa d (γ s) := by
        rw [hb, Z.fa, (hγ s).1, zpow_one]; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, xa_norm, mul_one, nρ]
      nlinarith [norm_nonneg (Z.fa d (γ s))]
  exact ⟨θ, fun s => by rw [← a]; simp, b⟩

end PadicSections.GrothendieckTeichmullerTheory.X
