import Gln.AnabelianGeometry.RiemannExistence.DivisionStatements

noncomputable section

namespace NonPolarizableAndCovers

open unitInterval

theorem homotopy_lift_eq_of_const {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace A] {p : E → X} (cov : IsCoveringMap p) (H : C(I × A, X)) (f : C(A, E))
    (G : C(I × A, E)) (hG : p ∘ G = H) (hG0 : ∀ a, G (0, a) = f a) (a : A)
    (hc : ∀ t, H (t, a) = H (0, a)) (t : I) : G (t, a) = f a := by
  have hpa : p (f a) = H (0, a) := by
    have := congrFun hG (0, a)
    rw [Function.comp_apply, hG0 a] at this
    exact this
  have h0 : (ContinuousMap.const I (H (0, a))) 0 = p (f a) := hpa.symm
  have e1 : ContinuousMap.const I (f a) =
      cov.liftPath (ContinuousMap.const I (H (0, a))) (f a) h0 := by
    rw [IsCoveringMap.eq_liftPath_iff']
    refine ⟨?_, rfl⟩
    funext s
    exact hpa
  have e2 : G.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I a)) =
      cov.liftPath (ContinuousMap.const I (H (0, a))) (f a) h0 := by
    rw [IsCoveringMap.eq_liftPath_iff']
    refine ⟨?_, ?_⟩
    · funext s
      show p (G (s, a)) = H (0, a)
      rw [← hc s]
      exact congrFun hG (s, a)
    · exact hG0 a
  have := congrArg (fun Γ : C(I, E) => Γ t) (e2.trans e1.symm)
  exact this

theorem lift_extends_over_convex_base : P9c := by
  intro m F Yt W _ _ _ N q π hq hπ hN σ1 φ1 hφc hφ
  have hqc := hq.continuous
  have mixmem : ∀ (t : I) (u : N),
      (1 - (t : ℝ)) • (u : Fin m → ℂ) + (t : ℝ) • (σ1 : Fin m → ℂ) ∈ N :=
    fun t u => hN u.2 σ1.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
  obtain ⟨mix, hmixc, hmix⟩ : ∃ mix : I × N → N, Continuous mix ∧ ∀ ts : I × N,
      (mix ts : Fin m → ℂ) = (1 - (ts.1 : ℝ)) • (ts.2 : Fin m → ℂ) + (ts.1 : ℝ) • (σ1 : Fin m → ℂ) :=
    ⟨fun ts => ⟨_, mixmem ts.1 ts.2⟩,
      Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)) _,
      fun _ => rfl⟩
  have mix0 : ∀ u : N, mix (0, u) = u := fun u => Subtype.ext (by rw [hmix]; simp)
  have mix1 : ∀ u : N, mix (1, u) = σ1 := fun u => Subtype.ext (by rw [hmix]; simp)
  have mixfix : ∀ t : I, mix (t, σ1) = σ1 := fun t =>
    Subtype.ext (by rw [hmix, ← add_smul, sub_add_cancel, one_smul])
  obtain ⟨H1, hH1⟩ : ∃ H1 : C(I × Yt, N × F), ∀ t y, H1 (t, y) = (mix (t, (q y).1), (q y).2) :=
    ⟨⟨fun ty => (mix (ty.1, (q ty.2).1), (q ty.2).2),
      (hmixc.comp (continuous_fst.prodMk (continuous_fst.comp (hqc.comp continuous_snd)))).prodMk
        (continuous_snd.comp (hqc.comp continuous_snd))⟩, fun _ _ => rfl⟩
  have H1_0 : ∀ y, H1 (0, y) = q (ContinuousMap.id Yt y) := by
    intro y
    rw [hH1, mix0]
    rfl
  obtain ⟨G, hGl, hG0⟩ : ∃ G : C(I × Yt, Yt), q ∘ G = H1 ∧ ∀ y, G (0, y) = ContinuousMap.id Yt y :=
    ⟨hq.liftHomotopy H1 _ H1_0, hq.liftHomotopy_lifts _ _ _, hq.liftHomotopy_zero _ _ _⟩
  have hG1 : ∀ y, (q (G (1, y))).1 = σ1 := by
    intro y
    have := congrFun hGl (1, y)
    rw [Function.comp_apply, hH1] at this
    rw [this]
    exact mix1 _
  let ψ : Yt → W := fun y => φ1 ⟨G (1, y), hG1 y⟩
  have hψc : Continuous ψ :=
    hφc.comp (Continuous.subtype_mk (G.continuous.comp (continuous_const.prodMk continuous_id)) _)
  have hψ : ∀ y, π (ψ y) = H1 (1, y) := by
    intro y
    rw [hφ]
    exact congrFun hGl (1, y)
  obtain ⟨H2, hH2⟩ : ∃ H2 : C(I × Yt, N × F), ∀ t y, H2 (t, y) = H1 (unitInterval.symm t, y) :=
    ⟨H1.comp ⟨fun ty => (unitInterval.symm ty.1, ty.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩, fun _ _ => rfl⟩
  have H2_0 : ∀ y, H2 (0, y) = π ((⟨ψ, hψc⟩ : C(Yt, W)) y) := by
    intro y
    rw [hH2, unitInterval.symm_zero]
    exact (hψ y).symm
  obtain ⟨K, hKl, hK0⟩ : ∃ K : C(I × Yt, W), π ∘ K = H2 ∧
      ∀ y, K (0, y) = (⟨ψ, hψc⟩ : C(Yt, W)) y :=
    ⟨hπ.liftHomotopy H2 _ H2_0, hπ.liftHomotopy_lifts _ _ _, hπ.liftHomotopy_zero _ _ _⟩
  refine ⟨fun y => K (1, y), K.continuous.comp (continuous_const.prodMk continuous_id),
    fun y => ?_, fun y => ?_⟩
  · have := congrFun hKl (1, y)
    rw [Function.comp_apply, hH2, unitInterval.symm_one, hH1, mix0] at this
    exact this
  · have hc1 : ∀ t, H1 (t, y.1) = H1 (0, y.1) := fun t => by
      simp only [hH1, y.2, mixfix]
    have hGy : G (1, y.1) = y.1 := homotopy_lift_eq_of_const hq H1 (ContinuousMap.id Yt) G hGl hG0 y.1 hc1 1
    have hc2 : ∀ t, H2 (t, y.1) = H2 (0, y.1) := fun t => by
      rw [hH2, hH2, hc1 (unitInterval.symm t), hc1 (unitInterval.symm 0)]
    have hKy := homotopy_lift_eq_of_const hπ H2 ⟨ψ, hψc⟩ K hKl hK0 y.1 hc2 1
    show K (1, y.1) = φ1 y
    rw [hKy]
    show φ1 ⟨G (1, y.1), hG1 y.1⟩ = φ1 y
    exact congrArg φ1 (Subtype.ext hGy)

end NonPolarizableAndCovers
