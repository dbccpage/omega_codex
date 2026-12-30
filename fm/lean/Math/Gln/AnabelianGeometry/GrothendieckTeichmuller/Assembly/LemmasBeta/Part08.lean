import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part06
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part04
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

theorem assembly_LQ : Z.PolynomialQuotientLimit := fun A B x hB => by
  obtain ⟨B1, e1, n1⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB x
  have p1 : 0 < ‖B1.eval x‖ := norm_pos_iff.2 fun e => n1 (dvd_iff_isRoot.2 e)
  have up : ∀ (m : ℕ) (c c' : ℝ) (U W : ℂ[X]), c * ‖U.eval x‖ < c' * ‖W.eval x‖ → ∀ᶠ t in 𝓝[≠] x,
      c * ‖((X - C x) ^ m * U).eval t‖ < c' * ‖((X - C x) ^ m * W).eval t‖ := fun m c c' U W h => by
    have := ContinuousAt.eventually_lt (f := fun t => c * ‖U.eval t‖) (g := fun t => c' * ‖W.eval t‖)
      (by fun_prop) (by fun_prop) h
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with t h1 h2
    have : 0 < ‖((X - C x) ^ m).eval t‖ := norm_pos_iff.2 (by simpa [sub_eq_zero] using fun k : t = x => (h2 k).elim)
    rw [eval_mul, eval_mul, norm_mul, norm_mul]; nlinarith
  by_cases hA : A = 0
  · filter_upwards [self_mem_nhdsWithin] with θ (h : 0 < θ)
    refine Or.inl ⟨?_, fun k => (k hA).elim⟩
    have := up (B.rootMultiplicity x) 1 θ 0 B1 (by simpa using mul_pos h p1)
    rw [← e1] at this
    simpa [hA] using this
  obtain ⟨A1, e2, n2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA x
  have p2 : 0 < ‖A1.eval x‖ := norm_pos_iff.2 fun e => n2 (dvd_iff_isRoot.2 e)
  rcases lt_or_ge (B.rootMultiplicity x) (A.rootMultiplicity x) with k | k
  · filter_upwards [self_mem_nhdsWithin] with θ (h : 0 < θ)
    refine Or.inl ⟨?_, fun _ => k⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt k
    have := up (B.rootMultiplicity x) 1 θ ((X - C x) ^ (j + 1) * A1) B1 (by simpa using mul_pos h p1)
    rw [← e1, ← mul_assoc, ← pow_add, ← add_assoc, ← hj, ← e2] at this
    simpa using this
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le k
    have ev := ContinuousAt.eventually_lt (f := fun θ : ℝ => 2 * θ * ‖((X - C x) ^ j * B1).eval x‖)
      (g := fun _ => 1 * ‖A1.eval x‖) (x₀ := 0) (by fun_prop) (by fun_prop) (by simpa using p2)
    filter_upwards [nhdsWithin_le_nhds ev] with θ h
    have := up (A.rootMultiplicity x) _ _ _ _ h
    rw [← e2, ← mul_assoc ((X - C x) ^ _), ← pow_add, ← hj, ← e1] at this
    exact Or.inr (by simpa using this)

theorem pl_unique_of_sub_mul_eq {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (ι : K →+* ℂ) (rt : SmallPolynomialsSplit)
    (hs : ∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) {t p : ℂ} {R : ℝ}
    (hb : ¬ Bad D ι t) (hg : ∀ h ∈ D.Gr, h ≠ X ^ d → R < ‖h.eval₂ ι t - t ^ d‖) (hp : ‖p - t ^ d‖ ≤ R)
    {l l' : K × K[X]} (hl : l ∈ D.Pl) (hl' : l' ∈ D.Pl) (e : (t - ι l.1) * p = l.2.eval₂ ι t)
    (e' : (t - ι l'.1) * p = l'.2.eval₂ ι t) : l' = l := by
  by_contra hn
  obtain ⟨h1, h2⟩ := D.pp l' hl' l hl hn
  by_cases k : l'.1 = l.1
  · obtain ⟨x, hx, e2⟩ := (rt K ι d hs (l'.2 - l.2) (sub_ne_zero.2 fun j => hn (Prod.ext k j))
      ((natDegree_sub_le _ _).trans (max_le (D.deg.2 _ hl') (D.deg.2 _ hl)))).2 t
      (by rw [eval₂_sub, ← e, ← e', k, sub_self])
    exact hb (Or.inl ⟨x, h2 k x hx, e2⟩)
  · have e3 : (C (l'.1 - l.1)⁻¹ * (l.2 - l'.2)).eval₂ ι t = p := by
      have : ι l'.1 - ι l.1 ≠ 0 := sub_ne_zero.2 (ι.injective.ne k)
      rw [eval₂_mul, eval₂_C, eval₂_sub, ← e, ← e', map_inv₀, map_sub]; field_simp; ring
    by_cases j : C (l'.1 - l.1)⁻¹ * (l.2 - l'.2) = X ^ d
    · rw [j, eval₂_X_pow] at e3
      exact hb (Or.inr ⟨l, hl, e3 ▸ e⟩)
    · have := hg _ (h1 k) j
      rw [e3] at this
      exact (this.trans_le hp).false

theorem xiClauseFour_holds : Z.xiClauseFour := fun L lq K _ ι d f h1 h2 h3 h4 h5 D x => by
  cases x with
  | none =>
    obtain ⟨a1, -, θ0, p0, a3⟩ := L.auxEvaluation K ι d f h1 h2 h3 h4 h5 D
    have a4 : ∀ᶠ t in Bornology.cobounded ℂ, ¬ Bad D ι t := (finite_setOf_bad D ι).isBounded
    obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1
      (((a1 (1 / 2) (by norm_num)).and a3).and a4)
    filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos p0) (by norm_num : (0 : ℝ) < 1 / 4))] with θ hθ
    obtain ⟨θ1, θ2⟩ := lt_min_iff.1 hθ.2
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (max R 1)),
      self_mem_nhdsWithin] with ρ hρ (ρ0 : 0 < ρ) w hw
    have nt : ‖((ρ : ℂ) * w)⁻¹‖ = ρ⁻¹ := by simp [hw, abs_of_pos ρ0]
    obtain ⟨⟨⟨-, b1⟩, b2⟩, b3⟩ := hR (x := ((ρ : ℂ) * w)⁻¹) (by
      show R ≤ _; rw [nt]; exact (le_max_left _ _).trans hρ)
    have t1 : 1 ≤ ‖((ρ : ℂ) * w)⁻¹‖ ^ d := one_le_pow₀ (by rw [nt]; exact (le_max_right _ _).trans hρ)
    have : ∀ r, r ≤ 2 * θ → Z.Ann D ι ((ρ : ℂ) * w)⁻¹ r := fun r hr => by
      refine ⟨b3, fun h hh hn => by linarith [b2 h hh hn], fun l hl p e hp => ?_⟩
      have h6 := norm_sub_norm_le (((ρ : ℂ) * w)⁻¹ ^ d) p
      rw [norm_sub_rev, norm_pow] at h6
      have := b1 p (by linarith) l hl
      rw [← e, show ι l.1 * p + (((ρ : ℂ) * w)⁻¹ - ι l.1) * p = ((ρ : ℂ) * w)⁻¹ * p by ring] at this
      exact this.false.elim
    exact ⟨this _ (by simp; linarith [hθ.1]), this _ (by simp)⟩
  | some x =>
    let B : ℂ[X] := (X - C (ι x)) ^ d
    have B0 : B ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
    have fx : f.eval₂ ι (ι x) ≠ 0 := fun e =>
      eval2_ne_zero_of_natDegree_le_of_root ι L.rt h1 h3 h4 h5 e (X - C x) (X_sub_C_ne_zero _) (by rw [natDegree_X_sub_C]; omega) (by simp)
    have e1 : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ h ∈ D.Gr, ∀ᶠ t in 𝓝[≠] ι x, h ≠ X ^ d →
        2 * θ * ‖t - ι x‖ ^ d < ‖h.eval₂ ι t - t ^ d‖ := (eventually_all_finset _).2 fun h hh => by
      by_cases hn : h = X ^ d
      · simp [hn]
      have A0 : (h - X ^ d).map ι ≠ 0 := map_ne_zero (sub_ne_zero.2 hn)
      filter_upwards [lq ((h - X ^ d).map ι) B (ι x) B0] with θ k
      rcases k with k | k
      · have k := k.2 A0
        have h6 := natDegree_le_of_dvd (pow_rootMultiplicity_dvd ((h - X ^ d).map ι) (ι x)) A0
        have h7 := (natDegree_sub_le h (X ^ d)).trans (max_le (D.deg.1 _ hh) (by simp))
        rw [natDegree_map, natDegree_pow, natDegree_X_sub_C] at h6
        rw [rootMultiplicity_X_sub_C_pow] at k
        omega
      · exact k.mono fun t k _ => by simpa [B, eval_map] using k
    have e2 : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ l ∈ D.Pl, ∀ᶠ t in 𝓝[≠] ι x,
        ‖(t - ι l.1) * t ^ d - l.2.eval₂ ι t‖ < θ * (‖t - ι l.1‖ * ‖t - ι x‖ ^ d) ∨
        2 * θ * (‖t - ι l.1‖ * ‖t - ι x‖ ^ d) < ‖(t - ι l.1) * t ^ d - l.2.eval₂ ι t‖ :=
      (eventually_all_finset _).2 fun l _ => by
        filter_upwards [lq ((X - C (ι l.1)) * X ^ d - l.2.map ι) ((X - C (ι l.1)) * B) (ι x)
          (mul_ne_zero (X_sub_C_ne_zero _) B0)] with θ k
        rcases k with k | k
        · exact k.1.mono fun t k => Or.inl (by simpa [B, eval_map] using k)
        · exact k.mono fun t k => Or.inr (by simpa [B, eval_map] using k)
    filter_upwards [e1, e2, self_mem_nhdsWithin] with θ e1 e2 (θ0 : 0 < θ)
    have e3 : ∀ᶠ t in 𝓝 (ι x), 2 * θ * (‖t - ι D.j0.1.1‖ * ‖t - ι x‖ ^ d) < ‖f.eval₂ ι t‖ :=
      ContinuousAt.eventually_lt (by fun_prop) (continuous_polynomial_eval2_complex ι f).norm.continuousAt (by simpa [h1.ne'] using fx)
    have e4 : ∀ᶠ t in 𝓝[≠] ι x, ¬ Bad D ι t := by
      have := ((finite_setOf_bad D ι).subset (sdiff_subset (t := {ι x}))).isClosed.isOpen_compl.mem_nhds
        (x := ι x) (by simp)
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with t a b c
      exact a ⟨c, b⟩
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((((eventually_all_finset _).2 e1).and ((eventually_all_finset _).2 e2)).and
        (e4.and (nhdsWithin_le_nhds e3))))
    filter_upwards [Ioo_mem_nhdsGT r0] with ρ hρ w hw
    have nt : ‖ι x + ρ * w - ι x‖ = ρ := by simp [hw, hρ.1.le]
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hr (y := ι x + ρ * w) (by rw [dist_eq_norm, nt]; exact hρ.2)
      (fun k => hρ.1.ne (by rw [← nt, show ι x + ρ * w = ι x from k]; simp))
    generalize ht : ι x + ρ * w = t at nt b1 b2 b3 b4
    rw [nt] at b1 b2 b4
    have : ∀ R, θ * ρ ^ d ≤ R → R ≤ 2 * θ * ρ ^ d → Z.Ann D ι t R := fun R r1 r2 => by
      have hg := fun h hh hn => r2.trans_lt (b1 h hh hn)
      refine ⟨b3, hg, fun l hl p e hp => ?_⟩
      have sl : 0 < ‖t - ι l.1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun k => b3 (Or.inl ⟨_, (D.sl l hl).1, k⟩))
      have nF : ‖(t - ι l.1) * t ^ d - l.2.eval₂ ι t‖ = ‖t - ι l.1‖ * ‖p - t ^ d‖ := by
        rw [← e, ← mul_sub, norm_mul, norm_sub_rev (t ^ d)]
      refine ⟨?_, ?_, fun l' hl' e' => pl_unique_of_sub_mul_eq D ι L.rt h5 b3 hg hp hl hl' e e'⟩
      · rcases b2 l hl with k | k <;> rw [nF] at k <;> nlinarith
      · rintro rfl
        rw [eval_eq_sub_mul_pow_sub_eval (X_sub_C_j0_mul_X_pow_sub_eq D), nF] at b4
        nlinarith
    have q : 0 < θ * ρ ^ d := mul_pos θ0 (pow_pos hρ.1 _)
    subst ht
    exact ⟨this _ le_rfl (by show θ * ρ ^ d ≤ _; linarith), this _ (by show _ ≤ 2 * θ * ρ ^ d; linarith) le_rfl⟩

end PadicSections.GrothendieckTeichmullerTheory.X
