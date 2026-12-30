import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelCharts
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelPrym.Families
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Moduli Prym Rigidity RiemannSurface Filter Topology Matrix Metric AbelPrym

variable {G : Type} [Group G] [Fintype G] {Λ : Subgroup G} {g h h' m m' c c' : ℕ}

variable (Λ) in
def HasAbelDiscs (C : GaloisCurve ℂ g G) (c : ℕ) (τ : SiegelZilberPink.Pt h) (z : Fin m → ℂ → Fin h → ℂ) : Prop :=
  ∃ (x : C.F) (v : Fin h → C.F) (φ : Place ℂ C.F → Fin h → ℂ) (pt : Fin m → ℂ → Place ℂ C.F),
    IsPrymBasis Λ c x v τ ∧ IsAbelMap x v τ φ ∧ (∀ i, (pt i '' ball 0 2).Infinite) ∧
    (∀ P, ∃ i, ∃ u ∈ closedBall (0 : ℂ) 1, pt i u = P) ∧ ∀ i, ∀ u ∈ ball (0 : ℂ) 2,
      z i u - ∑ γ : G, (φ (pt i u) - φ (γ • pt i u)) ∈ (periodVector τ).range ∧
      ∃ k : ℂ, k ≠ 0 ∧ deriv (z i) u = k • fun l => form x (v l) (pt i u)

namespace HasAbelDiscs
variable {C : GaloisCurve ℂ g G} {τ : SiegelZilberPink.Pt h} {τ' : SiegelZilberPink.Pt h'} {z : Fin m → ℂ → Fin h → ℂ}
  {z' : Fin m' → ℂ → Fin h' → ℂ}

theorem mem (H : HasAbelDiscs Λ C c τ z) : τ ∈ SiegelZilberPink.siegel h :=
  let ⟨_, _, _, _, hv, _⟩ := H; hv.mem

theorem isPrymPeriod {p k : ℕ} (H : HasAbelDiscs Λ C (p ^ k) τ z) : IsPrymPeriod C.F p Λ τ :=
  let ⟨x, v, _, _, hv, _⟩ := H; ⟨k, x, v, hv⟩

theorem generates (H : HasAbelDiscs Λ C c τ z) (hc : 0 < c) (i : Fin m) (a : Fin h → ℂ)
    (ha : ∀ u ∈ ball (0 : ℂ) 2, a ⬝ᵥ deriv (z i) u = 0) : a = 0 := by
  obtain ⟨x, v, φ, pt, hv, -, hi, -, H⟩ := H
  have h₀ : ∑ l, a l • v l = 0 := by
    refine eq_of_frequently_eval_eq (k := ℂ)
      (((hi i).frequently_cofinite.and_eventually (eventually_form_ne_zero hv.transcendental)).mono ?_)
    rintro _ ⟨⟨u, hu, rfl⟩, h⟩
    obtain ⟨-, k, hk, e⟩ := H i u hu
    have := ha u hu
    rw [e, dotProduct_smul, ← AbelPrym.form_sum hv.holomorphic, form_eq_mul_of_ne_zero h] at this
    simpa [hk, h] using this
  exact funext (Fintype.linearIndependent_iff.1 (hv.toIsNormalised.linearIndependent hc) a h₀)

theorem isCoveredBy (H : HasAbelDiscs Λ C c τ z) (H' : HasAbelDiscs Λ C c' τ' z') (hc' : 0 < c') :
    IsCoveredBy c τ z c' τ' z' := by
  obtain ⟨x, v, φ, pt, hv, hφ, -, -, H⟩ := H
  obtain ⟨x', v', φ', pt', hv', hφ', -, hcov, H'⟩ := H'
  obtain ⟨M, hM, hL, hgram⟩ := exists_change_of_basis hv hv'
  have hc : (c' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc'.ne'
  have period {k} (σ : SiegelZilberPink.Pt k) (y) : periodVector σ y = SiegelZilberPink.omL σ *ᵥ fun l => (y l : ℂ) := by
    simp [periodVector, SiegelZilberPink.omL, fromCols_mulVec, neg_mulVec, sub_eq_add_neg, Function.comp_def]
  have rational {w} (hw : (c' : ℂ) • w ∈ (periodVector τ).range) :
      ∃ n : SiegelZilberPink.SymplecticIndex h → ℚ, SiegelZilberPink.omL τ *ᵥ (fun l => (n l : ℂ)) = w := by
    obtain ⟨y, hy⟩ := hw
    refine ⟨fun l => y l / c', (smul_right_inj hc).1 ?_⟩
    rw [← hy, period, ← mulVec_smul]
    congr 1 with l
    simp [mul_div_cancel₀ _ hc]
  choose α hα using fun k => rational (hL (Pi.single k 1))
  refine ⟨.of fun l k => α k l, M, Matrix.ext fun l k => (congrFun (hα k) l).trans ?_, ?_, fun i u hu => ?_⟩
  · rw [period, mulVec_mulVec]
    simp [mulVec, dotProduct, Pi.single_apply, -Fintype.sum_sum_type]
  · have e {k} (σ : SiegelZilberPink.Pt k) : σ - SiegelZilberPink.bar σ = (2 * Complex.I) • imPart σ := by
      ext
      simp [SiegelZilberPink.bar, imPart, Complex.sub_conj, mul_right_comm]
    rw [e, e, smul_comm, hgram, smul_comm, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨j, w, hw, e⟩ := hcov (pt i u)
  obtain ⟨h₁, k, hk, h₂⟩ := H i u hu
  obtain ⟨⟨y, h₁'⟩, k', hk', h₂'⟩ := H' j w (closedBall_subset_ball one_lt_two hw)
  have smul {w} (hw : w ∈ (periodVector τ).range) : (c' : ℂ) • w ∈ (periodVector τ).range := by
    simpa only [Nat.cast_smul_eq_nsmul] using nsmul_mem hw c'
  have hf (P) : (fun l => form x ((c' : ℂ) • v l) P) = (c' : ℂ) • fun l => form x (v l) P := by
    ext
    simp [form, eval_smul]
  have a := isAbelMap_mulVec (τ' := τ) hφ ((c' : ℂ) • 1) (fun P => (hf P).trans (by rw [smul_mulVec, one_mulVec]))
    fun y => by simpa only [smul_mulVec, one_mulVec] using smul ⟨y, rfl⟩
  have a' := isAbelMap_mulVec (τ' := τ) hφ' ((c' : ℂ) • M) (fun P => (hf P).trans (by rw [smul_mulVec, hM]))
    fun y => by simpa only [smul_mulVec] using hL y
  obtain ⟨n, hn⟩ := rational (w := z i u - M *ᵥ z' j w) (by
    convert add_mem (sub_mem (smul h₁) (hL y))
      (sum_mem fun (γ : G) (_ : γ ∈ Finset.univ) => a.sub_mem a' hv.mem (γ • pt i u) (pt i u)) using 1
    simp only [h₁', e, smul_mulVec, one_mulVec, mulVec_sub, mulVec_sum, Finset.sum_sub_distrib, ← Finset.smul_sum]
    module)
  exact ⟨j, w, hw, n, k / k', div_ne_zero hk hk', by rw [hn, add_sub_cancel],
    by rw [h₂, h₂', e, hM, mulVec_smul, smul_smul, div_mul_cancel₀ _ hk']⟩

end HasAbelDiscs

theorem AbelPrym.exists_ring_of_analytic {E A : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CommRing A]
    {t : E → A →+* ℂ} {z₀ : E} (ht : ∀ a, AnalyticAt ℂ (t · a) z₀) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (θ : A →+* R) (ev : E → R →+* ℂ),
      t = (fun z => (ev z).comp θ) ∧ (∀ z, Function.Surjective (ev z)) ∧ (∀ r, AnalyticAt ℂ (ev · r) z₀) ∧
        ∀ f, AnalyticAt ℂ f z₀ → ∃ r, ∀ z, ev z r = f z := by
  let R : Subalgebra ℚ (E → ℂ) :=
    { carrier := {f | AnalyticAt ℂ f z₀}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      algebraMap_mem' := fun _ => analyticAt_const }
  exact ⟨R, inferInstance, inferInstance, (RingHom.pi t).codRestrict R ht,
    fun z => (Pi.evalRingHom _ z).comp R.val.toRingHom, rfl, fun _ c => ⟨⟨fun _ => c, analyticAt_const⟩, rfl⟩,
    fun r => r.2, fun f hf => ⟨⟨f, hf⟩, fun _ => rfl⟩⟩

theorem exists_analytic_abelDiscs {p n d : ℕ} [Fact p.Prime] [Λ.Normal] {A : Type} [CommRing A] [Algebra ℚ A]
    {W : Cover G n A} {Δ : Polynomial A} (hG : IsPGroup p G) (hW : W.IsStable g Δ) (t : (Fin d → ℂ) → A →+* ℂ)
    {z₀ : Fin d → ℂ} (ht : ∀ a, AnalyticAt ℂ (fun z => t z a) z₀)
    (hres : ∀ᶠ z in 𝓝 z₀, HasNoResidues Λ (W.map (t z))) (hΛ : Λ ≠ ⊤) (hΔ : (Δ.map (t z₀)).Separable) :
    ∃ (h k m : ℕ) (τ : (Fin d → ℂ) → SiegelZilberPink.Pt h) (Z : Fin (m + 1) → (Fin d → ℂ) × ℂ → Fin h → ℂ),
      ∀ᶠ z in 𝓝 z₀, (Δ.map (t z)).Separable ∧ (∀ i j, AnalyticAt ℂ (fun z => τ z i j) z) ∧
        (∀ i, ∀ u ∈ ball (0 : ℂ) 2, AnalyticAt ℂ (Z i) (z, u)) ∧
        ∀ C : GaloisCurve ℂ g G, C.Presentation (W.map (t z)) →
          HasAbelDiscs Λ C (p ^ k) (τ z) fun i u => Z i (z, u) := by
  obtain ⟨h, k, u, τ, M, hu, han, -, hbasis, -⟩ := exists_analytic_period hG hW t ht hres
  obtain ⟨R, _, _, θ, ev, rfl, hs, hev, hR⟩ := exists_ring_of_analytic ht
  choose N hN using fun i l => hR _ (han i l).2
  let v (i) := ∑ l, N i l • Series.map θ (u l)
  have hrat (i) : v i ∈ (W.map θ).fractions := sum_mem fun l _ => Subalgebra.smul_mem _
    (AbelPrym.map_mem_fractions θ (W.dualizing_le_fractions ((pow_one W.dualizing).le (hu l).1.1))) _
  have hsep := AbelPrym.eventually_separable ht hW.monic hΔ
  let S (q : (Fin d → ℂ) × GaloisCurve ℂ g G) := ∃ j : SmoothFibre g (W.map θ) (ev q.1) q.2,
    IsPrymBasis Λ (p ^ k) j.x (fun l => j.restrict (v l)) (τ q.1)
  have hS : ∀ᶠ z in 𝓝 z₀, ∀ C : GaloisCurve ℂ g G, C.Presentation (W.map ((ev z).comp θ)) → S (z, C) := by
    filter_upwards [hsep, hbasis] with z hz H C j
    obtain ⟨x, w, hx, hw, H⟩ := H hz C j
    let j' : SmoothFibre g (W.map θ) (ev z) C := ⟨⟨j.expand, j.expand_smul, by rw [Cover.map_map, j.range_eq]⟩,
      by rw [Cover.map_map]; exact ⟨_, hW.map _, hz⟩⟩
    have e₁ : j'.x = x := j'.injective (j'.expand_x.trans hx.symm)
    have e₂ (l) : j'.restrict (v l) = w l := j'.restrict_eq (by simp [j', hw, v, hN, Series.map_map])
    exact ⟨j', by simpa only [e₁, e₂] using H⟩
  let _ : TopologicalSpace (Subtype S) := .induced (·.1.1) inferInstance
  obtain ⟨C₀, ⟨j₀⟩⟩ := Cover.IsSmooth.exists_galoisCurve ⟨_, hW.map _, hΔ⟩
  choose j hj using fun i : Subtype S => i.2
  choose φ hφ using fun i => (hj i).exists_abelMap
  obtain ⟨m, pt, hcov, H⟩ := exists_discs (t := ev) (z := fun i : Subtype S => i.1.1) j ⟨_, hS.self_of_nhds C₀ j₀⟩
    (hW.toIsAdmissible.map θ) continuous_induced_dom hev hs hΛ hrat hj hφ
  choose Z hZ using H
  have H := hcov.and (eventually_all.2 fun l => (hZ l).injOn.and (hZ l).lift)
  rw [nhds_induced, eventually_comap] at H
  refine ⟨h, k, m, τ, Z, hsep.and (.and (eventually_all.2 fun i => eventually_all.2 fun l =>
    (han i l).1.eventually_analyticAt) (.and (eventually_all.2 fun l => (hZ l).analyticAt) ?_))⟩
  filter_upwards [hS, H] with z hS H C j
  let i : Subtype S := ⟨_, hS C j⟩
  obtain ⟨hcov, H⟩ := H i rfl
  exact ⟨_, _, φ i, (pt · i), hj i, hφ i, fun l => (infinite_of_mem_nhds _ (ball_mem_nhds _ two_pos)).image (H l).1,
    hcov, fun l => (H l).2⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke
