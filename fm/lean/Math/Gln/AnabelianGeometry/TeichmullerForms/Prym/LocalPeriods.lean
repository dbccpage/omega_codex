import Gln.AnabelianGeometry.TeichmullerForms.Prym.GenericThetaNullRationality
import Gln.AnabelianGeometry.TeichmullerForms.Prym.ThetaBranches
import Gln.AnabelianGeometry.TeichmullerForms.Prym.SliceTorelli
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Families
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Nash
import Gln.AnabelianGeometry.TeichmullerForms.Prym.ProjectiveModel
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SliceExistence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Siegel Filter Topology ThetaBranches

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N : OpenNormalSubgroup P}
  {Λ : Subgroup (Deck N)} (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (hΛ : SatisfiesTorelli Λ g)
include hg hP hΛ

theorem SatisfiesTorelli.exists_period (M : 𝒳.LocalModel N) (x : M.A →+* ℂ) :
    ∃ (h : ℕ) (t : _ → M.A →+* ℂ) (U : Set (Fin (3 * g - 3) → ℂ)) (τ : _ → Matrix (Fin h) (Fin h) ℂ),
      IsParametrisation M.coordinate t U ∧ ∃ ζ₀ ∈ U, t ζ₀ = x ∧
      (∀ ζ ∈ U, τ ζ ∈ upperHalfSpace _ ∧ (∀ i j, AnalyticAt ℂ (τ · i j) ζ) ∧
        ∀ (η : 𝒳.K →+* ℂ) (C : GaloisCurve ℂ g (Deck N)), η.comp (M.embed : M.A →+* 𝒳.K) = t ζ →
          (𝒳.curve.level N).MapsTo η C → IsPrymPeriod C.F p Λ (τ ζ)) ∧
      ∀ (ι : Qbar →+* ℂ) (c : Fin (3 * g - 3) → Qbar), x = ι.comp (M.centre : M.A →+* Qbar) →
        (∀ i j, fderiv ℂ (τ · i j) ζ₀ (fun i => ι (c i)) = 0) → c = 0 := by
  let _ : Algebra ℚ M.chart.A := ((algebraMap Qbar _).comp (Rat.castHom Qbar)).toAlgebra
  let _ : Algebra ℚ M.A := ((algebraMap Qbar _).comp (Rat.castHom Qbar)).toAlgebra
  have := hΛ.normal
  obtain ⟨Δ, hW⟩ : ∃ Δ, M.cover.IsStable g Δ := ⟨_, M.chart.isStable.map _⟩
  obtain ⟨t, U, ht, hζ₀, hx⟩ := exists_isParametrisation M.etale x
  generalize x ∘ M.coordinate = ζ₀ at hζ₀ hx
  obtain ⟨h, k, u, τ, B, -, han, hmem, hper, hker⟩ := exists_analytic_period (show IsPGroup p (Deck N) from hP.1 N) hW t
    (fun a => ht.analytic a _ hζ₀) (.of_forall fun ζ => hΛ.hasNoResidues _ _ _ (hW.map (t ζ)))
  have han' : ∀ᶠ ζ in 𝓝 ζ₀, ∀ i j, AnalyticAt ℂ (τ · i j) ζ :=
    eventually_all.2 fun i => eventually_all.2 fun j => (han i j).1.eventually_analyticAt
  obtain ⟨V, hV, ho, hζ₁⟩ := eventually_nhds_iff.1 (hmem.and (han'.and hper))
  refine ⟨h, t, U ∩ V, τ, ⟨ht.isOpen.inter ho, fun ζ hζ => ht.coordinate ζ hζ.1, ht.const,
    fun a ζ hζ => ht.analytic a ζ hζ.1⟩, ζ₀, ⟨hζ₀, hζ₁⟩, hx,
    fun ζ hζ => ⟨(hV ζ hζ.2).1, (hV ζ hζ.2).2.1, fun η C hη hC => ?_⟩, fun ι c e h0 => ?_⟩
  · have hj := hC.nonempty_presentation M.presentation
    have hs := ((M.isSmooth_fibre M.embed).2
      ((map_ne_zero_iff _ M.injective).2 M.boundary_ne_zero).isUnit).map η
    rw [Slice.fibre, Cover.map_map, hη] at hj hs
    obtain ⟨Δ', h₁, h₂⟩ := hs
    obtain ⟨x, v, -, -, hv⟩ := (hV ζ hζ.2).2.2 (h₁.toIsAdmissible.unique (hW.map (t ζ)).toIsAdmissible ▸ h₂) C hj.some
    exact ⟨k, x, v, hv⟩
  · obtain ⟨D, hD⟩ := exists_derivation_of_etale M.etale fun i => algebraMap Qbar _ (c i)
    have hst := hker (fun i => t ζ₀ (D (M.coordinate i))) ((t ζ₀).toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
      (fun a => (ht.fderiv_eq M.etale hζ₀ D a).symm) (by simpa [hD, hx, e] using h0)
    rw [hx, e] at hst
    exact funext fun i => by simpa [hD] using hΛ.centre_eq_zero M.toSlice ι D hst (M.coordinate i)

variable {h : ℕ} {θ : (Fin h × Fin 8 ⊕ Fin h × Fin 8 → ℚ_[p]) → 𝒳.F} {ψ : ℚ_[p] → Qbar} (hθ : IsGenericNull 𝒳 Λ θ)
  (h1 : 1 ∈ Set.range θ) (hψ : ∀ η : 𝒳.K →+* ℂ, IsThetaNull (fun t => η (algebraMap Qbar _ (ψ t))) fun y => η (𝒳.val (θ y)))
include hθ h1 hψ

theorem IsGenericNull.exists_regular (M : 𝒳.LocalModel N) (O : ValuationSubring 𝒳.K) (x : O →+* ℂ) [IsLocalHom x]
    (x₀ : M.A →+* ℂ) (hx : ∀ a, ∃ h : M.embed a ∈ O, x ⟨_, h⟩ = x₀ a) :
    ∃ y' ϑ, ‖y'‖ ≤ p ∧ θ y' ≠ 0 ∧ IsThetaNull (fun t => x₀ (algebraMap Qbar _ (ψ t))) ϑ ∧
      (∀ y, 𝒳.val (θ y / θ y') ∈ henselization M.A O ∧ ∃ h : 𝒳.val (θ y / θ y') ∈ O, x ⟨_, h⟩ = ϑ y) ∧
      ∀ (ι : Qbar →+* ℂ) (D : Derivation Qbar 𝒳.K 𝒳.K) (c : Fin (3 * g - 3) → Qbar),
        x₀ = ι.comp (M.centre : M.A →+* Qbar) → (∀ i, D (M.embed (M.coordinate i)) = algebraMap Qbar _ (c i)) →
        (∀ y (h : D (𝒳.val (θ y / θ y')) ∈ O), x ⟨_, h⟩ = 0) → c = 0 := by
  have := isAlgebraic_localModel hg M
  obtain ⟨h', t, U, τ, ht, ζ₀, hζ₀, rfl, hU, himm⟩ := hΛ.exists_period hg hP M x₀
  have hne : (fun y => 𝒳.val (θ y)) ≠ 0 := fun e => by
    obtain ⟨y, hy⟩ := h1
    simpa [hy] using congrFun e y
  have branch := fun 𝒯 hc ha hv => ht.exists_branch M.etale hζ₀ hne 𝒯 hc ha hv O x hx
  obtain rfl : h = h' := by
    by_contra hh
    refine (branch ∅ (by simp) (by simp) fun ζ hζ η hη => absurd ?_ hh).elim fun _ h => h.1
    obtain ⟨C, hC⟩ := (𝒳.curve.level N).exists_mapsTo η hg
    obtain ⟨τ', -, -, -, hτ', -⟩ := hθ η C hC
    simpa using hτ'.card_eq ((hU ζ hζ).2.2 η C hη hC)
  have pos (k : ℕ) : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  obtain ⟨_, ⟨k, γ, u, hγ, hu, hmark, rfl⟩, hb⟩ := branch
    {Θ | ∃ k γ u, HasMultiplier (p ^ k) γ ∧ IsUnit u ∧ IsMarking (fun s => t ζ₀ (algebraMap Qbar _ (ψ s))) (e8Matrix u) ∧
      Θ = fun y ζ => e8Theta (moebius γ (τ ζ)) u y}
    (by
      refine (Set.countable_iUnion fun γ : Fin h ⊕ Fin h → Fin h ⊕ Fin h → ℤ =>
        (countable_range_theta p (Fin h × Fin 8)).image fun f ζ => f (e8Period (moebius (.of γ) (τ ζ)))).mono
        (Set.iUnion₂_subset ?_)
      rintro _ ⟨k, γ, u, -, -, -, rfl⟩ _ ⟨y, rfl⟩
      exact Set.mem_iUnion.2 ⟨γ, _, ⟨act (e8Matrix u) y, rfl⟩, rfl⟩)
    (by
      rintro _ ⟨k, γ, u, hγ, -, -, rfl⟩ y ζ hζ
      exact analyticAt_e8Theta (analyticAt_moebius (hU ζ hζ).2.1 (hU ζ hζ).1 hγ (pos k))
        (hγ.moebius_mem (pos k) (hU ζ hζ).1).2.1 u y)
    (fun ζ hζ η hη => by
      obtain ⟨C, hC⟩ := (𝒳.curve.level N).exists_mapsTo η hg
      obtain ⟨τ', u, ν, κ, hτ', hu, hκ, e⟩ := hθ η C hC
      obtain ⟨k, γ, hγ, rfl⟩ := ((hU ζ hζ).2.2 η C hη hC).iff_moebius.1 hτ'
      refine ⟨_, ⟨k, γ, u, hγ, isUnit_of_pairing hu, ?_, rfl⟩, κ, congrFun e⟩
      have hn := hψ η
      rw [e] at hn
      have hc (c) : t ζ₀ (algebraMap Qbar _ c) = η (algebraMap Qbar _ c) := by
        rw [ht.const ζ₀ ζ, ← hη, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
      simp only [hc]
      exact isMarking_of_isThetaNull (e8Period_mem (hγ.moebius_mem (pos k) (hU ζ hζ).1).2.1)
        (isSimilitude_e8Matrix hu).isUnit hκ hn)
  have hmem := (hγ.moebius_mem (pos k) (hU ζ₀ hζ₀).1).2.1
  obtain ⟨y', hy', h0⟩ := exists_e8Theta_ne_zero hmem hu
  obtain ⟨hθ0, hb⟩ := hb y' h0
  simp only [← map_div₀] at hb
  refine ⟨y', _, hy', (map_ne_zero _).1 hθ0, ⟨_, _, e8Period_mem hmem, hmark, _, fun y => div_eq_inv_mul _ _⟩,
    fun y => ⟨(hb y).1, (hb y).2.1⟩, fun ι D c e hD hv => himm ι c e ?_⟩
  refine fderiv_eq_zero (hU ζ₀ hζ₀).2.1 (eventually_of_mem (ht.isOpen.mem_nhds hζ₀) fun ζ hζ => (hU ζ hζ).1) hγ (pos k)
    hu h0 fun y => ?_
  obtain ⟨hO, hd⟩ := (hb y).2.2 D (fun i => algebraMap Qbar _ (c i)) fun i => (hD i).trans (M.embed.commutes _).symm
  simpa [e] using hd.symm.trans (hv y hO)

end MainClauses.AnabelianReciprocity.Forms.Prym
