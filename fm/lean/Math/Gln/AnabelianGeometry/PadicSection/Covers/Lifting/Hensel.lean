import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift

variable {p : ℕ} [Fact p.Prime] {L ι : Type} [Field L] [Algebra (PadicAlgCl p) L] [Fintype ι]

theorem exists_fixedPoint (G : MvPolynomial ι L) (φ : L →ₗ[PadicAlgCl p] ι → PadicAlgCl p)
    {T : (ι → PadicAlgCl p) → ι → PadicAlgCl p}
    (hT : ∀ c, T c = c - φ (G.eval fun i => algebraMap _ L (c i))) {ε : ℝ} (hε : ε < 1)
    (h0 : ‖T 0‖ ≤ ε) (h : ∀ c c', ‖c‖ ≤ ε → ‖c'‖ ≤ ε → ‖T c - T c'‖ ≤ ε * ‖c - c'‖) :
    ∃ c, ‖c‖ ≤ ε ∧ T c = c := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans h0
  let E := Algebra.adjoin ℚ_[p] (Set.range fun m : G.support × ι => φ (G.coeff m.1) m.2)
  let V := Submodule.pi Set.univ fun _ : ι => Subalgebra.toSubmodule E
  have : FiniteDimensional ℚ_[p] V := Module.Finite.iff_fg.2 <| Submodule.fg_pi fun _ =>
    fg_adjoin_of_finite (Set.finite_range _) fun _ _ => Algebra.IsIntegral.isIntegral _
  have hV : Set.MapsTo T V V := fun c hc => by
    rw [hT, MvPolynomial.eval_eq', map_sum]
    refine V.sub_mem hc (V.sum_mem fun m hm i _ => ?_)
    simp only [← map_pow, ← map_prod]
    rw [mul_comm, ← Algebra.smul_def, map_smul]
    exact E.mul_mem (E.prod_mem fun j _ => E.pow_mem (hc j trivial) _)
      (Algebra.subset_adjoin ⟨(⟨m, hm⟩, i), rfl⟩)
  have hB : Set.MapsTo T {c | ‖c‖ ≤ ε} {c | ‖c‖ ≤ ε} := fun c (hc : ‖c‖ ≤ ε) => by
    have h1 := h c 0 hc (by simpa)
    rw [sub_zero] at h1
    simpa using (IsUltrametricDist.norm_add_le_max (T c - T 0) (T 0)).trans
      (max_le (h1.trans (mul_le_of_le_one_right hε0 (hc.trans hε.le))) h0)
  have hS : IsComplete ((V : Set (ι → PadicAlgCl p)) ∩ {c | ‖c‖ ≤ ε}) := fun f hf hs => by
    rw [← Filter.inf_principal, le_inf_iff] at hs
    obtain ⟨c, hc, hl⟩ := V.complete_of_finiteDimensional f hf hs.1
    have := hf.1
    exact ⟨c, ⟨hc, (isClosed_le continuous_norm continuous_const).mem_of_tendsto (f := id) hl
      (Filter.le_principal_iff.1 hs.2)⟩, hl⟩
  obtain ⟨c, hc, hfix, -⟩ := ContractingWith.exists_fixedPoint' (K := ⟨ε, hε0⟩) hS (hV.inter_inter hB)
    ⟨hε, .of_dist_le_mul fun c c' => by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact h c c' c.2.2 c'.2.2⟩ (x := 0) ⟨V.zero_mem, by simpa⟩ (edist_ne_top _ _)
  exact ⟨c, hc.2, hfix⟩

theorem exists_zero (v : AbsoluteValue L ℝ) (w : (ι → PadicAlgCl p) →ₗ[PadicAlgCl p] L)
    (hw : ∀ c, ‖c‖ ≤ v (w c)) {f : (ι → PadicAlgCl p) → L} (G : MvPolynomial ι L)
    (hG : ∀ c, f c = G.eval fun i => algebraMap _ L (c i)) (hf : ∀ c, f c ∈ LinearMap.range w)
    {ε : ℝ} (hε : ε < 1) (h0 : v (f 0) ≤ ε)
    (h : ∀ c c', ‖c‖ ≤ ε → ‖c'‖ ≤ ε → v (f c - f c' - w (c - c')) ≤ ε * ‖c - c'‖) :
    ∃ c, ‖c‖ ≤ ε ∧ f c = 0 := by
  obtain ⟨φ, hφ⟩ := w.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c hc => by simpa [hc] using hw c)
  have hwφ (c) : w (φ (f c)) = f c := by
    obtain ⟨a, ha⟩ := hf c
    rw [← ha, ← LinearMap.comp_apply φ, hφ, LinearMap.id_apply]
  obtain ⟨c, hc, hfix⟩ := exists_fixedPoint G φ (T := fun c => c - φ (f c)) (fun c => by rw [hG]) hε
    ((hw _).trans (by simpa [hwφ])) fun c c' hc hc' => (hw _).trans <| by
      rw [← v.map_neg]
      refine (congrArg v ?_).trans_le (h c c' hc hc')
      simp only [map_sub, hwφ]
      ring
  exact ⟨c, hc, by rw [← hwφ, sub_eq_self.1 hfix, map_zero]⟩

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift
