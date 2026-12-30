import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelPrym
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Analytification
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.ComplexManifold
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Fibres
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.PowerQuotients
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points.Fibres
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Compactification

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Filter Topology Metric
open scoped Matrix.Norms.Elementwise

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : Moduli.GenericCurve g P} {ι : Qbar →+* ℂ}

namespace PrymAtlas
open Moduli SmoothPoints

theorem eventually_residual_injective (ι : Qbar →+* ℂ) (d : ℕ) :
    ∀ᶠ z in residual (Fin d → ℂ), Function.Injective (MvPolynomial.eval₂Hom ι z) := by
  have := Prym.Embeddings.countable_qbar
  have : Countable (MvPolynomial (Fin d) Qbar) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  simp only [injective_iff_map_eq_zero, eventually_countable_forall]
  intro q
  by_cases! h : ∀ z, MvPolynomial.eval₂Hom ι z q = 0
  · exact .of_forall fun _ _ => MvPolynomial.map_injective ι ι.injective (MvPolynomial.funext (by simpa using h))
  obtain ⟨z, hz⟩ := h
  let := ι.toAlgebra
  exact (eventually_residual_ne_zero isOpen_univ isPreconnected_univ (fun w _ => analyticAt_aeval q w)
    (Set.mem_univ z) hz).mono fun w h e => (h trivial e).elim

variable {N : OpenNormalSubgroup P} {Λ : Subgroup (Deck N)} {A : Transfer.PeriodMap p 𝒳.F}
  {Q : PeriodMap (ComplexPoint ι A.X A.t) A.genus} {M : EtaleModel 𝒳 N A.X A.t} {u : M.A →+* ℂ}
  {x : ComplexPoint ι A.X A.t}

theorem apply_algebraMap (h : M.LiesOver u x) (c : Qbar) : u (algebraMap Qbar M.A c) = ι c := by
  rw [← M.pullback.commutes, h.value_eq]
  exact x.value_algebraMap c

theorem isPowerQuotient_of_injective [Λ.Normal] (hA : Prym.IsPrymMap 𝒳 Λ A) (hQ : IsAnalytification A Q)
    (h : M.LiesOver u x) (hu : Function.Injective (MvPolynomial.eval₂Hom ι fun i => u (M.coordinate i)))
    {C : GaloisCurve ℂ g (Deck N)} (j : C.Presentation (M.cover.map u)) {n : ℕ} {τ : SiegelZilberPink.Pt n}
    (hτ : Prym.IsPrymPeriod C.F p Λ τ) {σ : SiegelZilberPink.Pt A.genus} (hσ : σ ∈ Q.periods x) : IsPowerQuotient τ σ := by
  have ht := A.isLinearSystem
  have e : u.comp (MvPolynomial.aeval (R := Qbar) M.coordinate).toRingHom =
      MvPolynomial.eval₂Hom ι fun i => u (M.coordinate i) :=
    MvPolynomial.ringHom_ext (by simp [apply_algebraMap h]) (by simp)
  rw [← e] at hu
  obtain ⟨η, rfl⟩ := M.exists_extension (EtalePoints.injective_of_etale M.etale hu)
  rw [← Cover.map_map] at j
  obtain ⟨_, e, θ, hθ, heq⟩ := hA.exists_isGenericNull
  obtain ⟨x', hx', (hv : ∀ f : Transfer.chart ⊤ A.t M.s, x' f = η (𝒳.val f))⟩ :=
    (ComplexPoint.existsUnique_of_hom (ι := ι) (ht.mono le_top) M.mem
      (η.comp (𝒳.val.comp (Subalgebra.val _)).toRingHom) (by simpa using apply_algebraMap h)).exists
  obtain ⟨w, hw⟩ := hQ.hasPeriod x' x M.s (h.inChart.liesOver ht ((Transfer.chart_mono le_top).trans hx'.2)
    fun f hf => (hv ⟨f, Transfer.chart_mono le_top hf⟩).trans
      (by simpa [M.embed_pullback] using h.value_eq ⟨f, hf⟩)) hx' σ hσ
  have : ∀ y, x' (A.θ y / M.s) = η (𝒳.val (θ (y ∘ e.sumCongr e))) / η (𝒳.val M.s) := fun y =>
    (hv ⟨_, A.θ_mem _ M.mem y⟩).trans (by simp only [map_div₀, heq])
  simp only [this] at hw
  exact isPowerQuotient_of_isPrymNull (hθ η C ((M.presentation.mapsTo_iff M.chart.isStable.pos).2 ⟨j⟩)) hτ e
    (by simpa using ht.ne_zero M.mem) hw

theorem exists_coordinates (hQ : IsAnalytification A Q) (h : M.LiesOver u x) {b} (hb : Q.IsBranch x b) :
    ∃ (t : (Fin (3 * g - 3) → ℂ) → M.A →+* ℂ) (Ψ : _ → ComplexPoint ι A.X A.t) (c : SiegelZilberPink.Pt A.genus → _),
      (∀ z, M.LiesOver (t z) (Ψ z)) ∧ AnalyticAt ℂ c (b x) ∧ (∀ᶠ y in 𝓝 x, Ψ (c (b y)) = y) ∧ t (c (b x)) = u ∧
      ∀ᶠ z in 𝓝 (c (b x)), (∀ a, AnalyticAt ℂ (t · a) z) ∧ ∀ i, t z (M.coordinate i) = z i := by
  have ht := A.isLinearSystem
  have := A.smooth _ M.mem
  let := ι.toAlgebra
  obtain ⟨u, rfl⟩ : ∃ v : M.A →ₐ[Qbar] ℂ, v.toRingHom = u := ⟨⟨u, apply_algebraMap h⟩, rfl⟩
  obtain ⟨t, hl, hr⟩ := (EtalePoints.areCoordinates_of_etale u M.etale).exists_chart
  obtain ⟨n, _, a, T, hT0, hT, hsec⟩ := EtalePoints.exists_section u M.etale_pullback
  choose Ψ hΨ hΨt using fun z =>
    (ComplexPoint.existsUnique_of_hom (ι := ι) ht M.mem _ ((t z).comp M.pullback).commutes).exists
  choose G hG hGb using fun i => (hQ.holomorphicAt x _ (h.inChart.2 (a i).2)).exists_eq hb
  have hG0 : (fun i => G i (b x)) = fun i => u (M.pullback (a i)) :=
    funext fun i => ((h.value_eq _).trans (hGb i).self_of_nhds).symm
  have hTG : ∀ r, AnalyticAt ℂ (fun σ => T (fun i => G i σ) r) (b x) := fun r => (hT r).comp_of_eq (.pi hG) hG0
  refine ⟨fun z => (t z).toRingHom, Ψ, fun σ i => T (fun i => G i σ) (M.coordinate i),
    fun z => ⟨hΨ z, fun f => (hΨt z f).symm⟩, .pi fun _ => hTG _, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := Eventually.choice
      (r := fun (y : ComplexPoint ι A.X A.t) (v : Transfer.chart A.X A.t M.s →ₐ[Qbar] ℂ) => ∀ f, v f = y f)
      ((h.inChart.eventually ht).mono fun y hy => ⟨⟨y.evalOn hy.2, y.value_algebraMap⟩, fun _ => rfl⟩)
    have h1 : Tendsto v (𝓝 x) (nhdsPoint (u.comp M.pullback)) := tendsto_nhdsPoint.2 fun f => by
      rw [show u.comp M.pullback f = x f from h.value_eq f]
      exact (ComplexPoint.continuousAt_value (h.inChart.2 f.2)).tendsto.congr' (hv.mono fun _ e => (e f).symm)
    have h2 : Tendsto (fun y => T fun i => G i (b y)) (𝓝 x) (nhdsPoint u) := tendsto_nhdsPoint.2 fun r => by
      simpa only [Function.comp_def, hG0, hT0] using ((hTG r).continuousAt.comp hb.continuousAt).tendsto
    filter_upwards [h.inChart.eventually ht, hv, eventually_all.2 hGb, h1.eventually hsec, h2.eventually hl]
      with y hy hv hGb h1 h2
    refine (hΨ _).eq ht hy fun f hf => (hΨt _ ⟨f, hf⟩).trans ?_
    simp only [hv, hGb, Function.comp] at h1
    rw [h2, h1]
    exact hv _
  · simp only [hG0, hT0, self_of_nhdsPoint hl, true_and]
    exact hr

variable (N Λ) in
def IsPrymChart (C : Q.AbelChart) : Prop :=
  ∀ y ∈ C.domain, ∃ (M : EtaleModel 𝒳 N A.X A.t) (u : M.A →+* ℂ), M.LiesOver u y ∧ (M.cover.map u).IsSmooth g ∧
    ∀ D : GaloisCurve ℂ g (Deck N), D.Presentation (M.cover.map u) →
      HasAbelDiscs Λ D C.weight (C.τ (C.branch y)) fun i v => C.z i (C.branch y, v)

theorem hasImaginaryEndomorphism [Λ.Normal] {C : GaloisCurve ℂ g (Deck N)} {n : ℕ} {τ : SiegelZilberPink.Pt n}
    (hτ : Prym.IsPrymPeriod C.F p Λ τ) {γ : Deck N} (hγ : γ ^ 2 ∉ Λ) : HasImaginaryEndomorphism τ := by
  obtain ⟨a, ha, hd⟩ := hτ.exists_endomorphism hγ
  refine ⟨a.map Int.cast, ?_⟩
  rw [show SiegelZilberPink.toR (a.map Int.cast) = a.map Int.cast by ext; simp [SiegelZilberPink.toR]]
  exact ⟨ha.symm, hd⟩

theorem exists_isPrymChart (hG : IsPGroup p (Deck N)) (hΛ : Prym.SatisfiesTorelli Λ g) {γ : Deck N}
    (hγ : γ ^ 2 ∉ Λ) (hA : Prym.IsPrymMap 𝒳 Λ A) (hQ : IsAnalytification A Q) (h : M.LiesOver u x)
    (hu : u M.boundary ≠ 0) : ∃ C : Q.AbelChart, IsPrymChart N Λ C ∧ x ∈ C.domain := by
  have := hΛ.normal
  let := Algebra.compHom M.A (Rat.castHom Qbar)
  obtain ⟨Δ, hΔ⟩ := Points.exists_isStable M.toSlice
  have hsep : (Δ.map u).Separable := by
    let := ι.toAlgebra
    obtain ⟨Δ', hΔ', hs⟩ := Points.isSmooth_fibre (S := M.toSlice) (η := ⟨u, apply_algebraMap h⟩) hu
    rwa [(hΔ.map u).toIsAdmissible.unique hΔ'.toIsAdmissible]
  obtain ⟨b, hb : Q.IsBranch x b⟩ := Q.immersion x
  obtain ⟨t, Ψ, c, hΨ, hc, hinv, rfl, ht⟩ := exists_coordinates hQ h hb
  obtain ⟨n, k, m, τ, Z, H⟩ := exists_analytic_abelDiscs hG hΔ t ht.self_of_nhds.1
    (.of_forall fun z => hΛ.hasNoResidues _ _ _ (hΔ.map (t z))) (fun e => hγ (e ▸ Subgroup.mem_top _)) hsep
  have hΨa : ComplexPoint.IsAnalyticAt Ψ (c (b x)) :=
    ComplexPoint.isAnalyticAt_of_chart A.isLinearSystem (.of_forall fun z => (hΨ z).inChart) fun f hf =>
      (ht.self_of_nhds.1 _).congr (.of_forall fun z => (hΨ z).value_eq ⟨f, hf⟩)
  have hb' : Q.IsBranch (Ψ (c (b x))) b := by rwa [hinv.self_of_nhds]
  have hbΨ : AnalyticAt ℂ (b ∘ Ψ) (c (b x)) := analyticAt_matrix.2 fun i j =>
    ComplexPoint.IsHolomorphicAt.analyticAt_comp (φ := fun y => b y i j) (hQ.exists_analyticAt _ _
      ⟨b, fun σ => σ i j, hb', analyticAt_matrix.1 analyticAt_id i j, .rfl⟩) hΨa
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1
    (ht.and (hbΨ.eventually_analyticAt.and ((hΨa.continuousAt.eventually hb'.1).and H)))
  simp only [← analyticAt_matrix] at H
  choose ht hbΨ hper hsep hτ hZ H using H
  have hs : ∀ z ∈ ball (c (b x)) ε, (M.cover.map (t z)).IsSmooth g := fun z hz => ⟨_, hΔ.map (t z), hsep z hz⟩
  choose D j using fun z hz => (hs z hz).exists_galoisCurve
  have hD := fun z hz => H z hz _ (j z hz).some
  have hquot := fun z => isPowerQuotient_of_residual (z := z) isOpen_ball (convex_ball _ _).isPreconnected hτ hbΨ <|
    (eventually_residual_injective ι _).mono fun z hi hz => isPowerQuotient_of_injective hA hQ (hΨ z)
      (by simpa only [(ht z hz).2] using hi) (j z hz).some (hD z hz).isPrymPeriod (hper z hz)
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1 (hinv.and (hb.eventually.and <| hb.continuousAt.eventually
    (hc.eventually_analyticAt.and (hc.continuousAt.eventually_mem (ball_mem_nhds _ hε)))))
  choose hinv hb hc hV using hV
  have hp := pow_pos (Fact.out : p.Prime).pos k
  exact ⟨{
    domain := V, branch := b, dim := n, weight := p ^ k, count := m, τ := τ ∘ c
    z := fun i q => Z i (c q.1, q.2)
    isOpen := hVo, weight_pos := hp, isBranch := hb
    mem := fun y hy => (hD _ (hV y hy)).mem
    analyticAt_τ := fun y hy => (hτ _ (hV y hy)).comp (hc y hy)
    analyticAt_z := fun y hy i v hv => (hZ _ (hV y hy) i v hv).comp₂
      ((hc y hy).comp_of_eq analyticAt_fst rfl) analyticAt_snd
    generates := fun y hy => (hD _ (hV y hy)).generates hp
    endomorphism := fun y hy => hasImaginaryEndomorphism (hD _ (hV y hy)).isPrymPeriod hγ
    isPowerQuotient := fun y hy => by simpa only [Function.comp, hinv y hy] using hquot _ (hV y hy) },
    fun y hy => ⟨M, _, by simpa only [hinv y hy] using hΨ (c (b y)), hs _ (hV y hy), H _ (hV y hy)⟩, hxV⟩

end PrymAtlas

theorem exists_isAbelAtlas [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
    {N : OpenNormalSubgroup P} {Λ : Subgroup (Moduli.Deck N)} (hΛ : Prym.SatisfiesTorelli Λ g)
    (hγ : ∃ γ : Moduli.Deck N, γ ^ 2 ∉ Λ) {A : Transfer.PeriodMap p 𝒳.F} (hA : Prym.IsPrymMap 𝒳 Λ A)
    {Q : PeriodMap (ComplexPoint ι A.X A.t) A.genus} (hQ : IsAnalytification A Q) :
    ∃ 𝒜 : Set Q.AbelChart, PeriodMap.IsAbelAtlas 𝒜 (complexPoints ι A.X A.t 𝒳.interior) := by
  obtain ⟨γ, hγ⟩ := hγ
  refine ⟨{C | PrymAtlas.IsPrymChart N Λ C}, fun x hx => ?_, fun C hC C' hC' y hy hy' => ?_⟩
  · obtain ⟨M, u, h, hu⟩ := EtaleModel.exists_liesOver hg hA.isCompactLevel hx
    exact PrymAtlas.exists_isPrymChart (hP.1 N) hΛ hγ hA hQ h hu
  obtain ⟨M, u, h, hs, H⟩ := hC y hy
  obtain ⟨M', u', h', hs', H'⟩ := hC' y hy'
  obtain ⟨D, ⟨j⟩⟩ := hs.exists_galoisCurve
  obtain ⟨j'⟩ := h.nonempty_presentation hg hA.isCompactLevel h' hs hs' j
  exact (H D j).isCoveredBy (H' D j') C'.weight_pos

end MainClauses.AnabelianReciprocity.Forms.Hecke
