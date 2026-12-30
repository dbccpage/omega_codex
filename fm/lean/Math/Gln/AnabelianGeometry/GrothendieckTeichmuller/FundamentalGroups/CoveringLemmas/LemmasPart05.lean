import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FibrePart02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set Filter Topology

theorem exists_loop_conjugates_iff {X K : Type} [TopologicalSpace X] [PathConnectedSpace X] (S : K → Prop)
    (b : K → X) (γ : K → G X) (hγ : ∀ k, γ k ∈ PathClassesBetween (b k) (b k)) (k0 : K) (h0 : S k0)
    (h : ∀ k, S k → ∃ t ∈ P (b k0) (b k), t * γ k0 = γ k * t) (x : X) :
    ∃ g ∈ PathClassesBetween x x, ∀ g', (∃ k, S k ∧ ∃ t ∈ P (b k) x, g' = t * γ k * t⁻¹) ↔
      ∃ c ∈ ProfiniteFundamentalGroup x, g' = c * g * c⁻¹ := by
  let p := PathConnectedSpace.somePath (b k0) x
  obtain ⟨q, hq⟩ := hγ k0
  refine ⟨cls p * γ k0 * (cls p)⁻¹, ⟨p.symm.trans (q.trans p), by
    rw [cls_trans, cls_trans, cls_symm, hq]⟩, fun g' => ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk, t, ht, rfl⟩
    obtain ⟨s, hs, e⟩ := h k hk
    refine ⟨t * s * (cls p)⁻¹, mem_Pi.2 (P.mul (P.mul ht hs) (P.inv (cls_mem p))), ?_⟩
    rw [← mul_inv_eq_iff_eq_mul] at e
    rw [← e]; group
  · rintro ⟨c, hc, rfl⟩
    exact ⟨k0, h0, c * cls p, P.mul (mem_Pi.1 hc) (cls_mem p), by group⟩

theorem norm_exp_two_pi_I_mul_ofReal (t : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
  rw [← Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)]; congr 2; push_cast; ring

theorem exists_circ_of_radius {I : Type} (a : PlaneConfiguration I) (z : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (h : ∀ k, ‖a.1 k - z‖ ≠ ρ) :
    ∃ (u : PuncturedLine a) (γ : Path u u), ‖u.1 - z‖ = ρ ∧ Circ z γ := by
  have m : ∀ t : ℝ, z + Complex.exp (2 * Real.pi * Complex.I * t) * ρ ∉ range a.1 := by
    rintro t ⟨k, hk⟩
    apply h k
    rw [hk, add_sub_cancel_left, norm_mul, norm_exp_two_pi_I_mul_ofReal, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ]
  refine ⟨⟨_, m 0⟩, ⟨⟨fun t => ⟨_, m t⟩, Continuous.subtype_mk (by fun_prop) _⟩, rfl,
    Subtype.ext ?_⟩, ?_, fun s => ?_⟩
  · simp [Complex.exp_two_pi_mul_I]
  · simpa using hρ
  · simp

theorem exists_circ_around_point {I : Type} [Finite I] (a : PlaneConfiguration I) (i : I) :
    ∃ (u : PuncturedLine a) (γ : Path u u), (∀ k, k ≠ i → ‖u.1 - a.1 i‖ < ‖a.1 k - a.1 i‖) ∧
      Circ (a.1 i) γ := by
  have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, k ≠ i → r < ‖a.1 k - a.1 i‖ :=
    eventually_all.2 fun k => eventually_all.2 fun hk => nhdsWithin_le_nhds
      (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 (a.2.ne hk))))
  obtain ⟨r, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
  have h2 : 0 < r := h2
  obtain ⟨u, γ, e, h⟩ := exists_circ_of_radius a (a.1 i) r h2.le fun k => by
    by_cases hk : k = i
    · simpa [hk] using h2.ne
    · exact (h1 k hk).ne'
  exact ⟨u, γ, e ▸ h1, h⟩

theorem exists_circ_enclosing_all {I : Type} [Finite I] (a : PlaneConfiguration I) :
    ∃ (u : PuncturedLine a) (γ : Path u u), (∀ k, ‖a.1 k‖ < ‖u.1‖) ∧ Circ 0 γ := by
  have : ∀ᶠ r in (atTop : Filter ℝ), ∀ k, ‖a.1 k‖ < r :=
    eventually_all.2 fun k => eventually_gt_atTop _
  obtain ⟨r, h1, h2⟩ := (this.and (eventually_ge_atTop 0)).exists
  obtain ⟨u, γ, e, h⟩ := exists_circ_of_radius a 0 r h2 fun k => by simpa using (h1 k).ne
  rw [sub_zero] at e
  exact ⟨u, γ, e ▸ h1, h⟩

theorem exists_mul_cls_eq_cls_mul_of_same_side (homotopy_holds : HomotopyStatement) {I : Type} (a : PlaneConfiguration I) (z : ℂ) {u v : PuncturedLine a}
    (γ : Path u u) (δ : Path v v) (hγ : Circ z γ) (hδ : Circ z δ)
    (h : ∀ k, (‖a.1 k - z‖ < ‖u.1 - z‖ ∧ ‖a.1 k - z‖ < ‖v.1 - z‖) ∨
      (‖u.1 - z‖ < ‖a.1 k - z‖ ∧ ‖v.1 - z‖ < ‖a.1 k - z‖)) :
    ∃ t ∈ P u v, t * cls γ = cls δ * t := by
  let f : unitInterval × unitInterval → ℂ := fun w => z +
    Complex.exp (2 * Real.pi * Complex.I * (w.2 : ℝ)) *
      ((((1 - w.1) * ‖u.1 - z‖ + w.1 * ‖v.1 - z‖ : ℝ) : ℂ) *
        Complex.exp ((((1 - w.1) * Complex.arg (u.1 - z) + w.1 * Complex.arg (v.1 - z) : ℝ) : ℂ) *
          Complex.I))
  have fc : Continuous f := by fun_prop
  have f0 : ∀ t, (γ t).1 = f (0, t) := fun t => by
    rw [hγ t]; simp [f]
  have f1 : ∀ t, (δ t).1 = f (1, t) := fun t => by
    rw [hδ t]; simp [f]
  have fm : ∀ w, f w ∉ range a.1 := by
    rintro ⟨s, t⟩ ⟨k, hk⟩
    have s0 := s.2.1
    have s1 := sub_nonneg.2 s.2.2
    have e2 : 0 ≤ (1 - (s : ℝ)) * ‖u.1 - z‖ + s * ‖v.1 - z‖ := by positivity
    have e : ‖a.1 k - z‖ = (1 - (s : ℝ)) * ‖u.1 - z‖ + s * ‖v.1 - z‖ := by
      rw [hk]
      simp only [f, add_sub_cancel_left, norm_mul, norm_exp_two_pi_I_mul_ofReal, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_of_nonneg e2, one_mul, mul_one]
    rcases h k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (convex_Ioi (𝕜 := ℝ) _ h1 h2 s1 s0 (by ring)).ne e
    · exact (convex_Iio (𝕜 := ℝ) _ h1 h2 s1 s0 (by ring)).ne' e
  let F : unitInterval × unitInterval → PuncturedLine a := fun w => ⟨f w, fm w⟩
  have Fc : Continuous F := fc.subtype_mk _
  have hF : ∀ s, F (s, 0) = F (s, 1) := fun s => Subtype.ext (by
    change f _ = f _
    simp [f, Complex.exp_two_pi_mul_I])
  let p : Path u v := ⟨⟨fun s => F (s, 0), by fun_prop⟩,
    (Subtype.ext (f0 0)).symm.trans γ.source, (Subtype.ext (f1 0)).symm.trans δ.source⟩
  have := discretePathClass_square_comm homotopy_holds F Fc δ p p γ (fun t => Subtype.ext (f1 t)) (fun _ => rfl) hF
    (fun t => Subtype.ext (f0 t))
  refine ⟨cls p, cls_mem p, ?_⟩
  rw [cls, cls, cls, ← map_mul, ← map_mul, this]

theorem exists_conf_separated_by_unit_circle {I : Type} [Finite I] (A : Set I) :
    ∃ b : PlaneConfiguration I, (∀ i ∈ A, ‖b.1 i - 0‖ < 1) ∧ ∀ i ∉ A, 1 < ‖b.1 i - 0‖ := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat I
  let g : I → ℝ := fun i => if i ∈ A then ((f i : ℝ) + 2)⁻¹ else f i + 2
  have p : ∀ i, (1 : ℝ) < f i + 2 := fun i => by have := Nat.cast_nonneg (α := ℝ) (f i); linarith
  have g0 : ∀ i, 0 ≤ g i := fun i => by simp only [g]; split_ifs <;> positivity
  have g1 : ∀ i ∈ A, g i < 1 := fun i h => by
    simp only [g, if_pos h]; exact inv_lt_one_of_one_lt₀ (p i)
  have g2 : ∀ i ∉ A, 1 < g i := fun i h => by simp only [g, if_neg h]; exact p i
  refine ⟨⟨fun i => g i, fun i j e => ?_⟩, fun i h => ?_, fun i h => ?_⟩
  · have e : g i = g j := Complex.ofReal_injective e
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · apply hf; simpa [g, hi, hj] using e
    · linarith [g1 i hi, g2 j hj]
    · linarith [g2 i hi, g1 j hj]
    · apply hf; simpa [g, hi, hj] using e
  · simpa [abs_of_nonneg (g0 i)] using g1 i h
  · simpa [abs_of_nonneg (g0 i)] using g2 i h

end PadicSections.GrothendieckTeichmullerTheory.T
