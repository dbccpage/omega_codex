import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.BilinearRelations
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families.CohomologyTransport

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Series Polynomial Siegel Topology

variable {p g n d : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] {Λ : Subgroup G} [Λ.Normal]
  {A : Type} [CommRing A] [Algebra ℚ A] {W : Cover G n A} {Δ : A[X]}

namespace Families
open Filter Module

variable {t : (Fin d → ℂ) → A →+* ℂ} {z₀ : Fin d → ℂ} {a : G → ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem analyticAt_det {P : (Fin d → ℂ) → Matrix ι ι ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => P z i j) z₀) :
    AnalyticAt ℂ (fun z => (P z).det) z₀ := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem analyticAt_inv {P : (Fin d → ℂ) → Matrix ι ι ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => P z i j) z₀)
    (h₀ : (P z₀).det ≠ 0) (i j : ι) : AnalyticAt ℂ (fun z => (P z)⁻¹ i j) z₀ := by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, Matrix.adjugate_apply, smul_eq_mul]
  refine ((analyticAt_det h).inv h₀).mul (analyticAt_det fun k l => ?_)
  by_cases hk : k = j <;> simp [hk, h, analyticAt_const]

omit [Λ.Normal] in
theorem mem_etaleRing_of_prym (hW : W.IsStable g Δ) {u : Series G n A} (hu : u ∈ prymDifferentials Λ W) :
    u ∈ etaleRing W Δ := by
  have h : u * 1 ∈ W.dualizing ^ (1 + 1) :=
    pow_succ W.dualizing 1 ▸ Submodule.mul_mem_mul hu.1.1 (W.ring_le_dualizing W.ring.one_mem)
  exact ⟨1, by simpa using hW.toIsAdmissible.poly_mul_mem h⟩

omit [Λ.Normal] in
theorem eventually_finrank_le (hW : W.IsStable g Δ) (ha : IsProjector Λ a)
    (ht : ∀ r, ContinuousAt (fun z => t z r) z₀) : ∀ᶠ z in 𝓝 z₀,
    finrank ℂ (prymDifferentials Λ (W.map (t z))) ≤ finrank ℂ (prymDifferentials Λ (W.map (t z₀))) := by
  obtain ⟨r, hr⟩ := exists_eq_finrank hW ha
  filter_upwards [(ht r).norm.eventually_lt_const (lt_add_one _)] with z hz
  simp only [hr, norm_mul, Complex.norm_natCast] at hz
  exact Nat.le_of_mul_le_mul_left (Nat.lt_add_one_iff.1 (mod_cast hz)) (Nat.card_pos (α := G))

omit [Algebra ℚ A] in
theorem IsSymplectic.eventually {c : ℕ} {α : ι ⊕ ι → Point (W.map (t z₀)) (Δ.map (t z₀)) → ℂ × ℂ}
    (h : IsSymplectic a c α) (T : Transport W Δ t z₀) : ∀ᶠ z in 𝓝 z₀, IsSymplectic a c fun l => T.map z (α l) := by
  choose β hβ e using h.exists_project
  filter_upwards [eventually_all.2 fun l => T.map_mem _ (hβ l),
    eventually_all.2 fun l => eventually_all.2 (T.map_deck _ (hβ l)),
    eventually_all.2 fun l => eventually_all.2 fun m => T.cup_map _ (h.mem l) _ (h.mem m)] with z h₁ h₂ h₃
  refine ⟨h.pos, fun l => ⟨_, h₁ l, ?_⟩, fun l m => (h₃ l m).trans (h.cup_eq l m)⟩
  simp only [e, project, map_sum, map_zsmul, h₂]

omit [Λ.Normal] in
theorem isStationary (hW : W.IsStable g Δ) (T : Transport W Δ t z₀) {c : ℕ}
    {α : ι ⊕ ι → Point (W.map (t z₀)) (Δ.map (t z₀)) → ℂ × ℂ} (hα : IsSymplectic a c α)
    {v : (Fin d → ℂ) → ι → Series G n ℂ} {τ : (Fin d → ℂ) → Matrix ι ι ℂ}
    (hv : ∀ᶠ z in 𝓝 z₀, HasPeriods Λ c (fun l => T.map z (α l)) (v z) (τ z))
    (hτ : ∀ i j, AnalyticAt ℂ (fun z => τ z i j) z₀) (ζ : Fin d → ℂ) (δ : A →+ ℂ)
    (hδ : ∀ a, δ a = fderiv ℂ (fun z => t z a) z₀ ζ) (hζ : ∀ i j, fderiv ℂ (fun z => τ z i j) z₀ ζ = 0) :
    IsStationary Λ W (t z₀) δ := by
  intro u hu
  have hu' := mem_etaleRing_of_prym hW hu
  have hv₀ := hv.self_of_nhds
  simp only [T.map_self _ (hα.mem _)] at hv₀
  let q (i z) := period (T.map z (α (.inl i))) (Series.map (t z) u) / c
  have hq (i) : AnalyticAt ℂ (q i) z₀ := (T.analyticAt _ (hα.mem _) u hu').div_const
  have hw : ∑ i, fderiv ℂ (q i) z₀ ζ • v z₀ i ∈ prymDifferentials Λ (W.map (t z₀)) :=
    hv₀.span_eq.le ((Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨_, rfl⟩)
  obtain ⟨h₁, h₂⟩ := T.fderiv_eq ζ δ hδ u hu'
  refine (exists_deriv_eq (hW.map (t z₀)) h₁ (mem_etaleRing_of_prym (hW.map (t z₀)) hw) fun β hβ => ?_).imp
    fun f hf => ⟨hf.1, by rwa [hf.2, sub_sub_cancel]⟩
  have : (fun z => period (T.map z β) (Series.map (t z) u)) =ᶠ[𝓝 z₀]
      fun z => ∑ i, q i z * (∑ j, τ z i j * cup β (α (.inl j)) - cup β (α (.inr i))) := by
    filter_upwards [hv, hα.eventually T, T.map_mem β hβ, eventually_all.2 fun l => T.cup_map β hβ _ (hα.mem l)]
      with z hv hα hβ hc
    rw [← hv.sum_period_smul hα (map_mem_prymDifferentials hW (t z) hu), hv.period_eq _ hβ]
    simp only [hc, q]
  rw [← h₂ β hβ, this.fderiv_eq, hv₀.period_eq β hβ,
    (HasFDerivAt.fun_sum fun i _ => (hq i).differentiableAt.hasFDerivAt.fun_mul
      ((HasFDerivAt.fun_sum fun j _ => (hτ i j).differentiableAt.hasFDerivAt.mul_const _).sub_const _)).fderiv]
  simp [hζ, mul_comm]

end Families

open Families Filter Module in
theorem exists_analytic_period (hG : IsPGroup p G) (hW : W.IsStable g Δ) (t : (Fin d → ℂ) → A →+* ℂ)
    {z₀ : Fin d → ℂ} (ht : ∀ a, AnalyticAt ℂ (fun z => t z a) z₀) 
    (hΛ : ∀ᶠ z in 𝓝 z₀, HasNoResidues Λ (W.map (t z))) :
    ∃ (h k : ℕ) (u : Fin h → Series G n A) (τ M : (Fin d → ℂ) → Matrix (Fin h) (Fin h) ℂ),
      (∀ i, u i ∈ prymDifferentials Λ W) ∧
      (∀ i j, AnalyticAt ℂ (fun z => τ z i j) z₀ ∧ AnalyticAt ℂ (fun z => M z i j) z₀) ∧
      (∀ᶠ z in 𝓝 z₀, τ z ∈ upperHalfSpace (Fin h)) ∧
      (∀ᶠ z in 𝓝 z₀, (Δ.map (t z)).Separable →
        ∀ (C : GaloisCurve ℂ g G) (j : C.Presentation (W.map (t z))), ∃ (x : C.F) (v : Fin h → C.F),
          j.expand x = coord ∧ (∀ i, j.expand (v i) = ∑ l, M z i l • Series.map (t z) (u l)) ∧
          IsPrymBasis Λ (p ^ k) x v (τ z)) ∧
      ∀ (ζ : Fin d → ℂ) (δ : A →+ ℂ), (∀ a, δ a = fderiv ℂ (fun z => t z a) z₀ ζ) →
        (∀ i j, fderiv ℂ (fun z => τ z i j) z₀ ζ = 0) → IsStationary Λ W (t z₀) δ := by
  obtain ⟨a, ha⟩ := exists_isProjector Λ
  obtain ⟨T⟩ := nonempty_transport t z₀ hW.toIsAdmissible ht
  obtain ⟨h, α, hα, hd⟩ := exists_isSymplectic (hW.map (t z₀)) ha hΛ.self_of_nhds
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hG
  rw [hk, ← pow_mul] at hα
  set c := p ^ (k * 3)
  have hα' := hα.eventually T
  have : ∀ᶠ z in 𝓝 z₀, ∃ v τ, HasPeriods Λ c (fun l => T.map z (α l)) v τ := by
    filter_upwards [hα', hΛ, eventually_finrank_le hW ha fun r => (ht r).continuousAt] with z h₁ h₂ h₃
    exact h₁.exists_hasPeriods (hW.map _) ha h₂ (by simpa using h₃.trans hd)
  obtain ⟨v, hv⟩ := this.choice
  obtain ⟨τ, hv⟩ := hv.choice
  obtain ⟨u₀, hu₀, -, hi⟩ : ∃ u₀ : Fin h → Series G n ℂ, (∀ i, u₀ i ∈ Series.map (t z₀) '' prymDifferentials Λ W) ∧
      Submodule.span ℂ (Set.range u₀) = prymDifferentials Λ (W.map (t z₀)) ∧ LinearIndependent ℂ u₀ := by
    have e := span_map_prymDifferentials hW ha (t z₀)
    have := finite_prymDifferentials (Λ := Λ) (hW.map (t z₀))
    rw [← e] at this
    have := Submodule.exists_fun_fin_finrank_span_eq ℂ
      (Series.map (t z₀) '' (prymDifferentials Λ W : Set (Series G n A)))
    rwa [e, hv.self_of_nhds.finrank_eq hα'.self_of_nhds, Fintype.card_fin] at this
  choose u hu hu₀ using hu₀
  let Q (z i l) := period (T.map z (α l)) (Series.map (t z) (u i)) / c
  let P (z) : Matrix (Fin h) (Fin h) ℂ := .of fun i j => Q z i (.inl j)
  have hQ (i l) : AnalyticAt ℂ (fun z => Q z i l) z₀ :=
    (T.analyticAt _ (hα.mem _) _ (mem_etaleRing_of_prym hW (hu i))).div_const
  have hP : ∀ᶠ z in 𝓝 z₀, ∀ i, ∑ j, P z i j • v z j = Series.map (t z) (u i) := by
    filter_upwards [hv, hα'] with z hv hα i
    exact hv.sum_period_smul hα (map_mem_prymDifferentials hW _ (hu i))
  have hdet : (P z₀).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
    refine .of_comp (Fintype.linearCombination ℂ (v z₀)) ?_
    convert hi using 1
    exact funext fun i => (hP.self_of_nhds i).trans (hu₀ i)
  have hinv : ∀ᶠ z in 𝓝 z₀, (P z)⁻¹ * P z = 1 :=
    ((analyticAt_det (P := P) fun _ _ => hQ _ _).continuousAt.eventually_ne hdet).mono
      fun z hz => Matrix.nonsing_inv_mul _ hz.isUnit
  have hM := Families.analyticAt_inv (P := P) (fun _ _ => hQ _ _) hdet
  have hτ (i j) : AnalyticAt ℂ (fun z => τ z i j) z₀ := by
    refine (Finset.analyticAt_fun_sum .univ fun l _ => (hM i l).fun_mul (hQ l (.inr j))).congr ?_
    filter_upwards [hv, hα', hP, hinv] with z hv hα hP hinv
    have (l : Fin h) : Q z l (.inr j) = (P z * τ z) l j := by rw [Matrix.mul_apply, ← hv.period_inr hα, hP]
    simp only [this]
    rw [← Matrix.mul_apply, ← mul_assoc, hinv, one_mul]
  refine ⟨h, k * 3, u, τ, fun z => (P z)⁻¹, hu, fun i j => ⟨hτ i j, hM i j⟩, hv.mono fun _ h => h.mem, ?_,
    isStationary hW T hα hv hτ⟩
  filter_upwards [hv, hα', hP, hinv] with z hv hα hP hinv hΔ C j
  obtain ⟨x, w, hx, hw, H⟩ := hv.exists_isPrymBasis hα (hW.map _) hΔ j
  refine ⟨x, w, hx, fun i => ?_, H⟩
  simp only [hw, ← hP, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, ← Matrix.mul_apply, hinv, Matrix.one_apply]

end MainClauses.AnabelianReciprocity.Forms.Prym
