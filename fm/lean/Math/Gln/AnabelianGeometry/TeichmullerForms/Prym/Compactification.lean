import Gln.AnabelianGeometry.TeichmullerForms.Prym.LocalPeriods
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Reindex
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Charts
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Monodromy
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Statement
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Transfer Siegel

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} (𝒳 : GenericCurve g P)

structure IsPrymMap {N : OpenNormalSubgroup P} (Λ : Subgroup (Deck N)) (A : PeriodMap p 𝒳.F) : Prop where
  isCompactLevel : 𝒳.IsCompactLevel N A.X A.t
  exists_isGenericNull : ∃ (h : ℕ) (e : Fin h × Fin 8 ≃ Fin A.genus)
    (θ : (Fin h × Fin 8 ⊕ Fin h × Fin 8 → ℚ_[p]) → 𝒳.F), IsGenericNull 𝒳 Λ θ ∧ ∀ y, A.θ y = θ (y ∘ e.sumCongr e)

section
variable {𝒳} {N : OpenNormalSubgroup P} {Λ : Subgroup (Deck N)} (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
  (hΛ : SatisfiesTorelli Λ g) {h : ℕ} {θ : (Fin h × Fin 8 ⊕ Fin h × Fin 8 → ℚ_[p]) → 𝒳.F} {ψ : ℚ_[p] → Qbar}
  (hθ : IsGenericNull 𝒳 Λ θ) (h1 : 1 ∈ Set.range θ)
  (hψ : ∀ η : 𝒳.K →+* ℂ, IsThetaNull (fun t => η (algebraMap Qbar _ (ψ t))) fun y => η (𝒳.val (θ y)))
include hg hP hΛ hθ h1 hψ

theorem IsGenericNull.isImmersive : IsImmersive N (Set.range θ) (θ '' Metric.closedBall 0 p) := by
  have := countable_genericField 𝒳
  obtain ⟨η⟩ := Embeddings.nonempty_embedding 𝒳.K
  refine ⟨?_, Set.image_subset_range _ _, h1, fun M w u hw => ?_⟩
  · obtain ⟨τ, u, -, -, κ, e⟩ := hψ η
    have : IsLocallyConstant θ := .desc θ (η ∘ 𝒳.val) (by
      rw [show (η ∘ 𝒳.val) ∘ θ = _ from funext e]
      exact ((isLocallyConstant_theta τ).comp_continuous (continuous_const.matrix_mulVec continuous_id)).comp (κ * ·))
      (η.injective.comp 𝒳.val.injective)
    let _ : TopologicalSpace 𝒳.F := ⊥
    have _ : DiscreteTopology 𝒳.F := ⟨rfl⟩
    exact ((isCompact_closedBall _ _).image this.continuous).finite_of_discrete
  let ι := η.comp (algebraMap Qbar _)
  let x : w.ring →+* ℂ := ι.comp (w.eval w.subalgebra le_rfl).toRingHom
  have : IsLocalHom x := ⟨fun f hf => by
    have h0 : w f ≠ 0 := (map_ne_zero ι).1 hf.ne_zero
    exact .of_mul_eq_one ⟨_, w.inv_mem h0⟩ (Subtype.ext (mul_inv_cancel₀ (w.ne_zero_of_value_ne_zero h0)))⟩
  obtain ⟨y', ϑ, hy', h0, -, hreg, himm⟩ := hθ.exists_regular hg hP hΛ h1 hψ M w.ring x (ι.comp (u : M.A →+* Qbar))
    fun a => ⟨(hw a).1, congrArg ι (hw a).2⟩
  exact ⟨_, ⟨y', mem_closedBall_zero_iff.2 hy', rfl⟩, h0, Set.forall_mem_range.2 fun y => (hreg y).1,
    fun e D c hD hv => himm ι D c (by rw [e]) hD fun y _ => (map_eq_zero ι).2 (hv _ ⟨y, rfl⟩)⟩

theorem IsGenericNull.isThetaFamily (R : Subalgebra Qbar 𝒳.F) (s : 𝒳.F) (hR : ∀ y, θ y / s ∈ R) :
    IsThetaFamily (R := R) (algebraMap Qbar _ ∘ ψ) fun y => ⟨θ y / s, hR y⟩ := fun x => by
  have := countable_genericField 𝒳
  let j := 𝒳.val.comp R.val
  obtain ⟨O, x', _, hx⟩ := Embeddings.exists_place j.toRingHom (𝒳.val.injective.comp Subtype.val_injective) x
  obtain ⟨w, hO, -⟩ := Point.exists_ring_le O (fun c => j.commutes c ▸ (hx (algebraMap Qbar _ c)).1)
    Set.finite_empty (Set.empty_subset _)
  obtain ⟨M, hw⟩ := 𝒳.exists_localModel N w hg
  obtain ⟨y', ϑ, -, h0, hϑ, hreg, -⟩ := hθ.exists_regular hg hP hΛ h1 hψ M O x'
    (x'.comp (M.embed.toRingHom.codRestrict O fun a => hO (hw a).1)) fun a => ⟨hO (hw a).1, rfl⟩
  convert hϑ.const_mul (x ⟨_, hR y'⟩) using 2 with t y
  · exact (hx _).2.symm.trans (congrArg x' (Subtype.ext ((j.commutes _).trans (M.embed.commutes _).symm)))
  · rw [Function.comp, ← (hx _).2, ← (hx _).2, ← (hreg y).2.2, ← map_mul]
    refine congrArg x' (Subtype.ext ?_)
    change 𝒳.val (θ y / s) = 𝒳.val (θ y' / s) * 𝒳.val (θ y / θ y')
    rw [← map_mul, div_mul_div_cancel₀' h0]

end

variable [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
include hg hP

theorem exists_isPrymMap : ∃ ψ : ℚ_[p] → Qbar, ∀ (N : OpenNormalSubgroup P) (Λ : Subgroup (Deck N)),
    SatisfiesTorelli Λ g → ∃ A : PeriodMap p 𝒳.F, A.ψ = ψ ∧ IsPrymMap 𝒳 Λ A := by
  have := countable_genericField 𝒳
  obtain ⟨η⟩ := Embeddings.nonempty_embedding 𝒳.K
  obtain ⟨ψ, H⟩ := exists_isGenericNull 𝒳 hg hP
  refine ⟨ψ, fun N Λ hΛ => ?_⟩
  obtain ⟨h, θ, hθ, h1, hψ⟩ := H N Λ hΛ.normal
  let e : Fin h × Fin 8 ≃ Fin (h * 8) := finProdFinEquiv
  let θ' (y : Fin (h * 8) ⊕ Fin (h * 8) → ℚ_[p]) := θ (y ∘ e.sumCongr e)
  have hr : Set.range θ' = Set.range θ := (e.sumCongr e).injective.surjective_comp_right.range_comp θ
  let η' := η.comp 𝒳.val.toRingHom
  have hnull : IsThetaNull (η' ∘ algebraMap Qbar _ ∘ ψ) (η' ∘ θ') := by
    rw [show η' ∘ algebraMap Qbar _ ∘ ψ = _ from funext fun t => congrArg η (𝒳.val.commutes (ψ t))]
    exact (hψ η).reindex e
  obtain ⟨S, hS, hsub, hact⟩ := Monodromy.exists_finite η' hnull 0
  obtain ⟨X, t, ht, hSX, hX, halg, comp_eq_chart⟩ := (hθ.isImmersive hg hP hΛ h1 hψ).exists_isCompactLevel hg
    (S ∩ Set.range θ) (hS.inter_of_left _) Set.inter_subset_right
  have hgal := 𝒳.isGalois N hg hP hX.le
  have acts (σ : 𝒳.F ≃ₐ[X] 𝒳.F) : ∃ ρ, Monodromy.Acts θ' σ ρ ∧ IsSimilitude 1 ρ := by
    have hc (c) : σ (algebraMap Qbar _ c) = algebraMap Qbar _ c := σ.commutes (algebraMap Qbar X c)
    obtain ⟨ρ, h₁, -, h₂⟩ := hact σ.toRingEquiv fun f hf => by
      obtain hf' | ⟨t, rfl⟩ := hsub hf
      exacts [σ.commutes ⟨f, hSX ⟨hf, hr ▸ hf'⟩⟩, hc _]
    exact ⟨ρ, h₁, h₂ fun t => hc _⟩
  obtain ⟨ρ, hρ, hρ'⟩ := Monodromy.exists_monoidHom η' hnull (fun e => by simp [← hr, e] at h1) X
    fun σ => (acts σ).imp fun _ => And.left
  have hmem (s) (hs : s ∈ t) (y) : θ y / s ∈ chart ⊤ t s := (comp_eq_chart s hs).1 _ ⟨y, rfl⟩
  have family (s) (hs : s ∈ t) (x) := (hθ.isThetaFamily hg hP hΛ h1 hψ _ s (hmem s hs) x).reindex e
  exact ⟨{
    X, t, ψ, ρ
    genus := h * 8
    θ := θ'
    fg := hX.fg
    isGalois := hgal
    isLinearSystem := hX.isLinearSystem
    one_mem := hX.one_mem
    subset_range := hr ▸ ht
    isAlgebraic := halg
    isThetaNull := fun z s hs => ⟨fun y => hs.chart_le (hmem s hs.1 _), fun ι => by
      have := family s hs.1 (ι.comp (z.eval _ hs.chart_le).toRingHom)
      convert! this using 1
      exact funext fun t => congrArg ι (z.value_algebraMap _).symm⟩
    θ_mem := fun s hs y => hmem s hs _
    isThetaFamily := family
    smooth := fun s hs => (comp_eq_chart s hs).2.1
    unramified := fun s hs => (comp_eq_chart s hs).2.2
    continuous := hρ
    isSimilitude := fun σ => let ⟨_, h₁, h₂⟩ := acts σ; (hρ' σ _).1 h₁ ▸ h₂
    congruent := fun σ => ((hρ' σ _).2 rfl).congruent
    map_θ := fun σ => ((hρ' σ _).2 rfl).apply }, rfl, hX, h, e, θ, hθ, fun _ => rfl⟩

theorem TorelliLevels.hasPrymLevels (h : TorelliLevels g P) (h' : LargeRamification g P) : 𝒳.HasPrymLevels p where
  index m := (h' m).imp fun _ h N hN M => h N hN _ M.chart
  exists_characteristic N₀ := by
    obtain ⟨N, hN, hα, Λ, hΛ, -⟩ := h N₀
    obtain ⟨ψ, hψ⟩ := exists_isPrymMap 𝒳 hg hP
    obtain ⟨A, -, hA⟩ := hψ N Λ hΛ
    exact ⟨N, hN, hα, A, hA.isCompactLevel⟩

end MainClauses.AnabelianReciprocity.Forms.Prym
