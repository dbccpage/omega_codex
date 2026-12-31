import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real
open Module (finrank)

namespace LogDerivativeResidueSum
variable [UptoPoisson]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ]

private theorem resSum {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} {Z : Multiset c.C}
    (h : Level Λ n s) (hZ : c.Zeros n s e Z) {T : Finset c.C} (hT : ∀ P ∈ Z, P ∈ T)
    {a : c.C → ℂ} (ha : ∀ P, c.HolAt 1 a P) (v : W) :
    ∑ P ∈ T, planeResidue (c.dlog n s e v P * c.rd 1 0 a P) (c.pt P) =
      n * c.int fun P => a P * conj (c.form v P) := by
  classical
  have hkf := fun P => Curve.Zeros.smoothAt_and_delb_translate_on_curve h hZ v P
  have hc : ∀ P ∉ T, c.SurfaceContDiffAt 1 1 0 (fun Q => logNormSqDeriv n s v (c.x Q - e) * a Q) P := by
    intro P hP
    have hPZ : P ∉ Z := fun hm => hP (hT P hm)
    exact Surf.SurfaceContDiffAt.fun_mul ((((hkf P).2 hPZ).1).surfaceContDiffAt_of_smoothAt 1) ((ha P).smoothAt.surfaceContDiffAt_of_smoothAt 1)
  have hpole : ∀ P ∈ T, c.PoleAt 1 (fun Q => logNormSqDeriv n s v (c.x Q - e) * a Q) P
      (c.dlog n s e v P * c.rd 1 0 a P) := by
    intro P _
    have hF : AnalyticAt ℂ (fun z => c.lf P z - e) (c.pt P) := (c.an P).sub analyticAt_const
    have hhol : AnalyticOnNhd ℂ (hol n s) univ := fun z _ => Level.analytic h z
    refine ⟨?_, fun z => -(π * n * ⟪c.lf P z - e, v⟫_ℂ) * c.rd 1 0 a P z, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun z => fderiv ℂ (hol n s) (c.lf P z - e) v) (c.pt P) :=
        (ContinuousLinearMap.apply ℂ ℂ v).analyticAt _ |>.comp ((hhol.fderiv _ (mem_univ _)).comp hF)
      have h2 : AnalyticAt ℂ (fun z => hol n s (c.lf P z - e)) (c.pt P) :=
        (Level.analytic h _).comp hF
      exact (h1.meromorphicAt.div h2.meromorphicAt).mul (ha P).meromorphicAt
    · have h1 : ContDiffAt ℝ 1 (fun z => c.lf P z - e) (c.pt P) :=
        ((c.an P).contDiffAt.restrict_scalars ℝ).sub contDiffAt_const
      have h2 : ContDiffAt ℝ 1 (fun z => ⟪c.lf P z - e, v⟫_ℂ) (c.pt P) := h1.inner ℂ contDiffAt_const
      have h3 : ContDiffAt ℝ 1 (c.rd 1 0 a P) (c.pt P) := (ha P).contDiffAt.restrict_scalars ℝ
      exact (contDiffAt_const.mul h2).neg.mul h3
    · refine ((hkf P).1).mono fun z hz => ?_
      rw [Surf.chartCoeff_type_zero_zero] at hz
      simp only at hz
      have e1 : c.rd 1 0 (fun Q => logNormSqDeriv n s v (c.x Q - e) * a Q) P z =
          logNormSqDeriv n s v (c.x (c.loc P z) - e) * c.rd 1 0 a P z := Surf.pull_fun_mul
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [e1, hz]
      unfold Curve.dlog logNormSqDeriv
      ring
  have hcong : c.delBar₂ 1 (fun Q => logNormSqDeriv n s v (c.x Q - e) * a Q) =ᶠ[cofinite]
      fun P => (-π * n) * (a P * conj (c.form v P)) := by
    refine (Z.toFinset.finite_toSet.eventually_cofinite_notMem).mono fun P hP => ?_
    have hPZ : P ∉ Z := by simpa using hP
    have hm := Surf.delBar_mul₂ (S := c.toSurf) (p := 0) (p' := 1) ((((hkf P).2 hPZ).1).surfaceContDiffAt_of_smoothAt 1)
      ((ha P).smoothAt.surfaceContDiffAt_of_smoothAt 1)
    rw [zero_add] at hm
    rw [hm, (ha P).delBar_eq_zero_of_holAt, ((hkf P).2 hPZ).2]
    ring
  obtain ⟨-, hint⟩ := Surf.stokes_poles T hc _ hpole
  rw [Surf.int_congr hcong, Surf.int_const_mul] at hint
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : (π : ℂ) * ((∑ P ∈ T, planeResidue (c.dlog n s e v P * c.rd 1 0 a P) (c.pt P)) -
      n * c.int fun P => a P * conj (c.form v P)) = 0 := by linear_combination hint
  exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hπ)

omit [UptoPoisson] in
private theorem planeResidue_div_simple_zero {F G : ℂ → ℂ} {z₀ : ℂ} (hF : AnalyticAt ℂ F z₀) (hG : AnalyticAt ℂ G z₀)
    (h1 : analyticOrderAt F z₀ = 1) :
    deriv F z₀ ≠ 0 ∧ planeResidue (fun z => G z / F z) z₀ = G z₀ / deriv F z₀ := by
  obtain ⟨g, hg, hg0, hFg⟩ := (hF.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast h1)
  have hFg' : F =ᶠ[𝓝 z₀] fun z => (z - z₀) * g z := hFg.mono fun z hz => by simpa using hz
  have hd : deriv F z₀ = g z₀ := by
    rw [hFg'.deriv_eq]
    have : HasDerivAt (fun z => (z - z₀) * g z) (1 * g z₀ + (z₀ - z₀) * deriv g z₀) z₀ :=
      ((hasDerivAt_id z₀).sub_const z₀).mul hg.differentiableAt.hasDerivAt
    simpa using this.deriv
  refine ⟨hd ▸ hg0, ?_⟩
  have hq : AnalyticAt ℂ (fun z => G z / g z) z₀ := hG.div hg hg0
  have hne : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have e : (fun z => G z / F z) =ᶠ[𝓝[≠] z₀] fun z => (G z / g z) / (z - z₀) ^ (0 + 1) := by
    filter_upwards [nhdsWithin_le_nhds hFg', nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with z hz hgz hz0
    rw [hz, zero_add, pow_one]
    have : z - z₀ ≠ 0 := sub_ne_zero.2 hz0
    field_simp
  rw [planeResidue_congr e, planeResidue_div_pow hq 0, hd]
  simp

private theorem dual {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W} (h : Level Λ n s) {T : Finset c.C}
    (hZ : c.Zeros n s e T.val) :
    ∃ ρ : c.C → W →L[ℂ] ℂ,
    (∀ P ∈ T, ρ P (c.vel P) = 1) ∧ ∀ a, (∀ P, c.HolAt 1 a P) → ∀ v,
      ∑ P ∈ T, ρ P v * a P = n * c.int fun P => a P * conj (c.form v P) := by
  classical
  set F : c.C → ℂ → ℂ := fun P z => hol n s (c.lf P z - e) with hFdef
  have hFan : ∀ P, AnalyticAt ℂ (F P) (c.pt P) := fun P =>
    (h.analytic _).comp ((c.an P).sub analyticAt_const)
  have hdF : ∀ P, deriv (F P) (c.pt P) = fderiv ℂ (hol n s) (c.x P - e) (c.vel P) := by
    intro P
    have h2 : HasDerivAt (fun z => c.lf P z - e) (c.vel P) (c.pt P) :=
      ((c.an P).differentiableAt.hasDerivAt).sub_const e
    exact ((h.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt (c.pt P) h2).deriv
  have h1 : ∀ P ∈ T, analyticOrderAt (F P) (c.pt P) = 1 := by
    intro P hP
    have := hZ P
    rw [Multiset.count_eq_one_of_mem T.nodup hP] at this
    simpa using this
  have hG : ∀ (a : c.C → ℂ), (∀ P, c.HolAt 1 a P) → ∀ v P, AnalyticAt ℂ
      (fun z => fderiv ℂ (hol n s) (c.lf P z - e) v * c.rd 1 0 a P z) (c.pt P) := by
    intro a ha v P
    have hf : AnalyticAt ℂ (fun z => fderiv ℂ (hol n s) (c.lf P z - e)) (c.pt P) :=
      (h.analytic _).fderiv.comp ((c.an P).sub analyticAt_const)
    exact (((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf).mul (ha P)
  refine ⟨fun P => (deriv (F P) (c.pt P))⁻¹ • fderiv ℂ (hol n s) (c.x P - e), ?_, ?_⟩
  · intro P hP
    have hne := (planeResidue_div_simple_zero (G := fun _ => 0) (hFan P) analyticAt_const (h1 P hP)).1
    simp only [smul_apply, smul_eq_mul, ← hdF P]
    exact inv_mul_cancel₀ hne
  · intro a ha v
    rw [← resSum h hZ (fun P hP => hP) ha v]
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hne, hres⟩ := planeResidue_div_simple_zero (hFan P) (hG a ha v P) (h1 P hP)
    have e1 : c.dlog n s e v P * c.rd 1 0 a P =
        fun z => fderiv ℂ (hol n s) (c.lf P z - e) v * c.rd 1 0 a P z / F P z := by
      funext z
      simp only [Pi.mul_apply, Curve.dlog, hFdef]
      ring
    rw [e1, hres, Surf.chartCoeff_center]
    simp only [smul_apply, smul_eq_mul, Curve.x]
    field_simp

private theorem finiteOrAll {c : Curve Λ} {n : ℕ} {s : W → ℂ} (h : Level Λ n s) (a : W) :
    ({P | s (a + c.x P) = 0}.Finite ∨ ∀ P, s (a + c.x P) = 0) ∧
    ({P | s (a - c.x P) = 0}.Finite ∨ ∀ P, s (a - c.x P) = 0) := by
  have key : ∀ {t : W → ℂ}, Level Λ n t → ∀ y : W,
      {P | t (c.x P - y) = 0}.Finite ∨ ∀ P, t (c.x P - y) = 0 := by
    classical
    intro t ht y
    by_cases hall : ∀ P, t (c.x P - y) = 0
    · exact Or.inr hall
    · push Not at hall
      obtain ⟨Z, hZ⟩ := (c.exists_zeros ht y).2 hall
      left
      refine Z.toFinset.finite_toSet.subset fun P hP => ?_
      simpa using (hZ.mem_iff ht P).2 hP
  refine ⟨?_, ?_⟩
  · have := key h (-a)
    simpa only [sub_neg_eq_add, add_comm (c.x _) a] using this
  · have := key h.neg a
    simpa only [neg_sub] using this

private theorem eqOfSubset {c : Curve Λ} {s : W → ℂ} {e : W} {Z : Multiset c.C}
    {K : Submodule ℂ W} (h : Level Λ 1 s) (hm : c.MinimalIn K) (hZ : c.Zeros 1 s e Z) {T : Multiset c.C}
    (hT : T.Nodup) (h0 : ∀ P ∈ T, s (c.x P - e) = 0) :
    Z.card = finrank ℂ K ∧ T ≤ Z ∧ (T.card = finrank ℂ K → Z = T) := by
  have hcard : Z.card = finrank ℂ K := by
    have h1 := hZ.card h
    rw [hm.deg] at h1
    exact_mod_cast (by simpa using h1)
  classical
  have hle : T ≤ Z := by
    rw [Multiset.le_iff_count]
    intro P
    by_cases hP : P ∈ T
    · rw [Multiset.count_eq_one_of_mem hT hP]
      exact Multiset.one_le_count_iff_mem.2 ((hZ.mem_iff h P).2 (h0 P hP))
    · simp [Multiset.count_eq_zero_of_notMem hP]
  refine ⟨hcard, hle, fun hc => (Multiset.eq_of_le_of_card_le hle ?_).symm⟩
  omega

end LogDerivativeResidueSum

theorem residueSumLemmas_holds : ResidueSumLemmasOf := by
  intro _
  exact ⟨LogDerivativeResidueSum.resSum, LogDerivativeResidueSum.dual, LogDerivativeResidueSum.finiteOrAll, LogDerivativeResidueSum.eqOfSubset⟩

end AbcNumberFields.Torelli
