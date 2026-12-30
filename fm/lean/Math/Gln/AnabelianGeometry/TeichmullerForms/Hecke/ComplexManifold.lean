import Gln.AnabelianGeometry.TeichmullerForms.Hecke.ComplexPoints

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.ComplexPoint
open Transfer Filter Topology

variable {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ} {K K' : IntermediateField Qbar F} {t : Set F}
  {s f : F} {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]

structure IsAnalyticAt (Φ : E → ComplexPoint ι K t) (z : E) : Prop where
  continuousAt : ContinuousAt Φ z
  analyticAt : ∀ f ∈ (Φ z).ring, AnalyticAt ℂ (fun w => Φ w f) z

def IsHolomorphicAt (φ : ComplexPoint ι K t → V) (x : ComplexPoint ι K t) : Prop :=
  ∃ (m : ℕ) (a : Fin m → F) (G : (Fin m → ℂ) → V),
    (∀ i, a i ∈ x.ring) ∧ AnalyticAt ℂ G (fun i => x (a i)) ∧ ∀ᶠ y in 𝓝 x, φ y = G fun i => y (a i)

variable {Φ : E → ComplexPoint ι K t} {z : E} {x : ComplexPoint ι K t}

theorem IsAnalyticAt.comp {G : V → E} {v : V} (h : IsAnalyticAt Φ (G v)) (hG : AnalyticAt ℂ G v) :
    IsAnalyticAt (Φ ∘ G) v :=
  ⟨h.1.comp hG.continuousAt, fun f hf => (h.2 f hf).comp hG⟩

theorem IsHolomorphicAt.analyticAt_comp {φ : ComplexPoint ι K t → V} (h : IsHolomorphicAt φ (Φ z))
    (hΦ : IsAnalyticAt Φ z) : AnalyticAt ℂ (φ ∘ Φ) z := by
  obtain ⟨m, a, G, ha, hG, e⟩ := h
  exact (hG.comp_of_eq (.pi fun i => hΦ.2 _ (ha i)) rfl).congr (EventuallyEq.symm (hΦ.1.eventually e))

theorem isAnalyticAt_of_chart (ht : IsLinearSystem K t) (hs : ∀ᶠ w in 𝓝 z, (Φ w).InChart s)
    (h : ∀ f ∈ chart K t s, AnalyticAt ℂ (fun w => Φ w f) z) : IsAnalyticAt Φ z := by
  refine ⟨hs.self_of_nhds.tendsto ht hs fun f hf => (h f hf).continuousAt, fun f hf => ?_⟩
  obtain ⟨b, hb, hb₀, hbf⟩ := (hs.self_of_nhds.mem_ring_iff ht).1 hf
  refine ((h _ hbf).div (h b hb) hb₀).congr ?_
  filter_upwards [hs, (h b hb).continuousAt.eventually_ne hb₀] with w h₁ h₂
  exact ((Φ w).value_eq_div h₂ (h₁.2 hbf)).symm

structure IsRetraction {m : ℕ} (x : ComplexPoint ι K t) (a : Fin m → F) (Φ : (Fin m → ℂ) → ComplexPoint ι K t) :
    Prop where
  mem : ∀ i, a i ∈ x.ring
  left_inv : ∀ᶠ y in 𝓝 x, (Φ fun i => (y : ComplexPoint ι K t) (a i)) = y
  isAnalyticAt : ∀ᶠ z in 𝓝 fun i => x (a i), IsAnalyticAt Φ z

theorem InChart.exists_coordinates (ht : IsLinearSystem K t) (h : x.InChart s) [Algebra.Smooth Qbar (chart K t s)]
    {S : Set (chart K t s)} (hS : S.Finite)
    (hD : Submodule.span (chart K t s) (KaehlerDifferential.D Qbar (chart K t s) '' S) = ⊤) :
    ∃ (m : ℕ) (a : Fin m → chart K t s) (Φ : _), (∀ i, a i ∈ S) ∧ IsRetraction x (fun i => a i) Φ ∧
      ∀ᶠ z in 𝓝 fun i => x (a i), ∀ i, Φ z (a i) = z i := by
  let _ := ι.toAlgebra
  have hΨ (y : ComplexPoint ι K t) (h : y.InChart s) : ∃ φ : chart K t s →ₐ[Qbar] ℂ, ∀ f, φ f = y f :=
    ⟨⟨y.evalOn h.2, y.value_algebraMap⟩, fun _ => rfl⟩
  have := (hΨ x h).nonempty
  choose! Ψ hΨ using hΨ
  choose y hy e using fun φ : chart K t s →ₐ[Qbar] ℂ =>
    (existsUnique_of_hom (ι := ι) ht h.1 φ.toRingHom φ.commutes).exists
  have := hS.to_subtype
  obtain ⟨T, hT⟩ := SmoothPoints.exists_areCoordinates (x := Ψ x) (u := fun a : S => a.1)
    fun δ hδ e => SmoothPoints.eq_zero_of_span hδ hD fun a ha => e ⟨a, ha⟩
  obtain ⟨m, ⟨j⟩⟩ := Finite.exists_equiv_fin T
  obtain ⟨Φ, hl, hr⟩ := SmoothPoints.AreCoordinates.exists_chart (x := Ψ x) (u := fun i => (j.symm i).1.1)
    ⟨fun δ hδ e => hT.1 δ hδ (j.symm.surjective.forall.2 e),
      fun w => (hT.2 (w ∘ j)).imp fun δ e => ⟨e.1, fun i => by simpa using e.2 (j.symm i)⟩⟩
  simp only [hΨ x h] at hr
  have hc : Tendsto Ψ (𝓝 x) (SmoothPoints.nhdsPoint (Ψ x)) := SmoothPoints.tendsto_nhdsPoint.2 fun f =>
    (continuousAt_value (h.2 f.2)).congr ((h.eventually ht).mono fun y hy => (hΨ y hy f).symm)
  refine ⟨m, fun i => (j.symm i).1.1, fun z => y (Φ z), fun i => (j.symm i).1.2,
    ⟨fun i => h.2 (j.symm i).1.1.2, ?_, hr.mono fun z hz => ?_⟩, hr.mono fun z hz i => (e _ _).trans (hz.2 i)⟩
  · filter_upwards [hc.eventually hl, h.eventually ht] with w h₁ h₂
    simp only [← hΨ w h₂, h₁]
    exact (hy _).eq ht h₂ fun f hf => (e _ ⟨f, hf⟩).trans (hΨ w h₂ _)
  · exact isAnalyticAt_of_chart ht (.of_forall fun _ => hy _) fun f hf =>
      (hz.1 ⟨f, hf⟩).congr (.of_forall fun w => (e (Φ w) ⟨f, hf⟩).symm)

namespace IsRetraction
variable {m : ℕ} {a : Fin m → F} {r : (Fin m → ℂ) → ComplexPoint ι K t} (h : IsRetraction x a r)
include h

theorem continuousAt : ContinuousAt (fun (y : ComplexPoint ι K t) i => y (a i)) x :=
  continuousAt_pi.2 fun i => continuousAt_value (h.mem i)

theorem isHolomorphicAt {φ : ComplexPoint ι K t → V}
    (H : ∀ z, IsAnalyticAt r z → r z = x → AnalyticAt ℂ (φ ∘ r) z) : IsHolomorphicAt φ x :=
  ⟨m, a, _, h.mem, H _ h.isAnalyticAt.self_of_nhds h.left_inv.self_of_nhds,
    h.left_inv.mono fun _ e => congrArg φ e.symm⟩

theorem exists_isPreconnected {U : Set (ComplexPoint ι K t)} (hU : U ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, IsPreconnected N ∧ N ⊆ U := by
  rw [← h.left_inv.self_of_nhds] at hU
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1
    (h.isAnalyticAt.and (h.isAnalyticAt.self_of_nhds.1.eventually_mem hU))
  refine ⟨r '' _, ?_, (convex_ball _ _).isPreconnected.image r fun z hz => (H z hz).1.1.continuousWithinAt,
    Set.image_subset_iff.2 fun z hz => (H z hz).2⟩
  filter_upwards [h.left_inv, h.continuousAt.eventually_mem (Metric.ball_mem_nhds _ hε)] with y e hy
  exact ⟨_, hy, e⟩

end IsRetraction

theorem exists_projection (ht : IsLinearSystem K t) (hK : K ≤ K') :
    ∃ π : ComplexPoint ι K' t → ComplexPoint ι K t, ∀ x, LiesOver x (π x) :=
  Classical.skolem.1 fun x => (existsUnique_liesOver ht (ht.mono hK) (fun _ => Point.stalk_mono hK) x).exists

variable (ht : IsLinearSystem K t) {x' y' : ComplexPoint ι ⊤ t}
include ht

theorem map_mem_chart_iff (σ : F ≃ₐ[K] F) (hs : s ∈ t) : σ f ∈ chart ⊤ t s ↔ f ∈ chart ⊤ t s := by
  have H (σ : F ≃ₐ[K] F) {f} (hf : f ∈ chart ⊤ t s) : σ f ∈ chart ⊤ t s :=
    map_mem_chart (σ := σ.toRingEquiv) ht.finite (fun s hs => σ.commutes ⟨s, ht.subset hs⟩) hs hf trivial
  exact ⟨fun h => by simpa using H σ.symm h, H σ⟩

def conj (σ : F ≃ₐ[K] F) (x : ComplexPoint ι ⊤ t) : ComplexPoint ι ⊤ t where
  ring := x.ring.comap (σ.restrictScalars Qbar).toAlgHom
  value f := x (σ f)
  value_add f hf h hh := by rw [map_add]; exact x.value_add _ hf _ hh
  value_mul f hf h hh := by rw [map_mul]; exact x.value_mul _ hf _ hh
  value_algebraMap c := (congrArg x ((σ.restrictScalars Qbar).commutes c)).trans (x.value_algebraMap c)
  value_of_notMem f := x.value_of_notMem (σ f)
  exists_chart := x.exists_chart.imp fun s h => ⟨h.1, fun f => (h.2 (σ f)).trans <|
    σ.surjective.exists.trans (by simp only [← map_mul, map_mem_chart_iff ht σ h.1])⟩

@[simp] theorem conj_apply (σ : F ≃ₐ[K] F) : x'.conj ht σ f = x' (σ f) := rfl

theorem InChart.conj (h : x'.InChart s) (σ : F ≃ₐ[K] F) : (x'.conj ht σ).InChart s :=
  ⟨h.1, fun _ hf => h.2 ((map_mem_chart_iff ht σ h.1).2 hf)⟩

theorem LiesOver.conj (h : x'.LiesOver x) (σ : F ≃ₐ[K] F) : (x'.conj ht σ).LiesOver x := fun f hf => by
  change σ f ∈ x'.ring ∧ x' (σ f) = x f
  rw [show σ f = f from σ.commutes ⟨f, x.mem_of_mem_ring hf⟩]
  exact h f hf

theorem continuous_conj (σ : F ≃ₐ[K] F) : Continuous (conj (ι := ι) ht σ) :=
  continuous_generateFrom_iff.2 fun _ ⟨f, O, hO, e⟩ =>
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨σ f, O, hO, by rw [e]; rfl⟩

variable [IsGalois K F]

theorem exists_action (hs : s ∈ t) : ∃ _ : MulSemiringAction (F ≃ₐ[K] F) (chart ⊤ t s),
    (∀ (σ : F ≃ₐ[K] F) (f : chart ⊤ t s), (σ • f).1 = σ f) ∧
    (∀ f : chart ⊤ t s, IsOpen (MulAction.stabilizer (F ≃ₐ[K] F) f : Set (F ≃ₐ[K] F))) ∧
    ∀ f : chart ⊤ t s, (∀ σ : F ≃ₐ[K] F, σ • f = f) → f.1 ∈ chart K t s := by
  have : IsInvariantSubring (F ≃ₐ[K] F) (chart ⊤ t s).toSubring := ⟨fun σ _ => (map_mem_chart_iff ht σ hs).2⟩
  refine ⟨IsInvariantSubring.toMulSemiringAction _ (chart ⊤ t s).toSubring, fun _ _ => rfl, fun f => ?_, fun f h => ?_⟩
  · exact (congrArg IsOpen (Set.ext fun _ => Subtype.ext_iff)).mpr (stabilizer_isOpen_of_isIntegral (K := K) f.1)
  · obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) f.1).2 fun σ => congrArg Subtype.val (h σ)
    exact mem_chart.2 ⟨e ▸ a.2, (mem_chart.1 f.2).2⟩

theorem LiesOver.exists_conj (h : x'.LiesOver x) (h' : y'.LiesOver x) : ∃ σ, y' = x'.conj ht σ := by
  obtain ⟨s, hs⟩ := x.exists_inChart
  have hx := (h.inChart_congr ht le_top).2 hs
  have hy := (h'.inChart_congr ht le_top).2 hs
  obtain ⟨_, e, ho, hi⟩ := exists_action ht hs.1
  obtain ⟨σ, hσ⟩ := GaloisPoints.exists_conjugate ho (φ := x'.evalOn hx.2) (ψ := y'.evalOn hy.2)
    fun f hf => (h' f (hs.2 (hi f hf))).2.trans (h f (hs.2 (hi f hf))).2.symm
  exact ⟨σ, hy.eq (ht.mono le_top) (hx.conj ht σ) fun f hf => (hσ ⟨f, hf⟩).trans (congrArg x' (e σ _))⟩

theorem LiesOver.eventually (h : x'.LiesOver x) {Q : ComplexPoint ι ⊤ t → Prop} (hQ : ∀ᶠ y' in 𝓝 x', Q y') :
    ∀ᶠ y in 𝓝 x, ∃ y', Q y' ∧ y'.LiesOver y := by
  obtain ⟨π, hπ⟩ := exists_projection (ι := ι) ht le_top
  have := compactSpace (ι := ι) (ht.mono le_top)
  have := t2Space (ι := ι) ht
  refine ((continuous_of_liesOver ht hπ).isClosedMap.eventually_nhds_fiber
    (p := fun y' => ∃ σ, Q (y'.conj ht σ)) x fun y' (e : _ = _) => ?_).mono fun y hy => ?_
  · obtain ⟨σ, rfl⟩ := (hπ y').exists_conj ht (e ▸ h)
    exact (((continuous_conj ht σ).tendsto y').eventually hQ).mono fun _ h => ⟨σ, h⟩
  · obtain ⟨y', h'⟩ := y.exists_liesOver ht le_top
    obtain ⟨σ, hσ⟩ := hy y' ((hπ y').unique ht h')
    exact ⟨_, hσ, h'.conj ht σ⟩

theorem IsAnalyticAt.analyticAt_lift [CompleteSpace E] (hΦ : IsAnalyticAt Φ z) {Φ' : E → ComplexPoint ι ⊤ t}
    (h : ∀ᶠ w in 𝓝 z, (Φ' w).LiesOver (Φ w)) (hs : (Φ z).InChart s) (hf : f ∈ chart ⊤ t s)
    (hu : ∀ σ, (Φ' z).conj ht σ = Φ' z → σ f = f)
    (hc : ∀ b ∈ chart ⊤ t s, (∀ σ : F ≃ₐ[K] F, σ f = f → σ b = b) → ContinuousAt (fun w => Φ' w b) z) :
    AnalyticAt ℂ (fun w => Φ' w f) z := by
  obtain ⟨_, e, ho, hi⟩ := exists_action ht hs.1
  have hs₁ := h.and (hΦ.1.eventually (hs.eventually ht))
  have hs₂ := hs₁.mono fun w h => (h.1.inChart_congr ht le_top).2 h.2
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : E → chart ⊤ t s →+* ℂ, ∀ᶠ w in 𝓝 z, ∀ b, Ψ w b = Φ' w b :=
    Eventually.choice (r := fun w (φ : chart ⊤ t s →+* ℂ) => ∀ b, φ b = Φ' w b)
      (hs₂.mono fun w h => ⟨(Φ' w).evalOn h.2, fun _ => rfl⟩)
  have hfix (σ : F ≃ₐ[K] F) (b : chart ⊤ t s) : σ • b = b ↔ σ b = b := by rw [Subtype.ext_iff, e]
  refine (GaloisPoints.analyticAt_of_unramified ho (Ψ := Ψ) (ho ⟨f, hf⟩) (fun σ hσ => ?_) (fun b hb => ?_)
    (fun b hb => ?_) (b := ⟨f, hf⟩) fun σ => σ.2).congr (hΨ.mono fun w h => h _)
  · refine (hfix σ _).2 (hu σ ((hs₂.self_of_nhds.conj ht σ).eq (ht.mono le_top) hs₂.self_of_nhds fun b hb => ?_))
    simpa only [hΨ.self_of_nhds, e, conj_apply] using hσ ⟨b, hb⟩
  · refine (hΦ.2 b (hs.2 (hi b hb))).congr ?_
    filter_upwards [hs₁, hΨ] with w h e using ((e b).trans (h.1 b (h.2.2 (hi b hb))).2).symm
  · exact (hc b b.2 fun σ hσ => (hfix σ b).1 (hb ⟨σ, (hfix σ _).2 hσ⟩)).congr (hΨ.mono fun w h => (h b).symm)

end MainClauses.AnabelianReciprocity.Forms.Hecke.ComplexPoint
