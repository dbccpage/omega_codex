import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Torelli.DoubleCovers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology Descent Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism
open AnabelianReciprocityLaw.DeRham (LocalGroup AxSenTate)

attribute [local instance] Levels.compactSpace_openSubgroup

variable [RiemannExistence] {p g : ℕ} [Fact p.Prime]

namespace Torelli
variable {P : ProfiniteGrp.{0}}

open scoped Matrix.Norms.Operator in
theorem eventually_hasWeightZero (tate : AxSenTate p) (cartan : Cartan p) (Y : Curve p (PadicAlgCl p) P)
    (hP : IsProSurfaceGroup p g P) (hg : 2 ≤ g) {V : OpenNormalSubgroup P} (h : ∀ W ≤ V, ∀ᶠ σ in characterKernels p,
      FixesCohomology p V.toSubgroup (localAut Y σ) → FixesCohomology p W.toSubgroup (localAut Y σ)) :
    ∀ᶠ σ in 𝓝 1, ∀ β, (∀ᶠ τ in 𝓝 1, HasWeightZero Y (β ∘ localAut Y τ)) → HasWeightZero Y (β ∘ localAut Y σ) := by
  have := nonempty_openNormalSubgroup P
  obtain ⟨e₀, b₀, dual₀⟩ := Y.exists_isDualBasis hP.1 V.toOpenSubgroup
  filter_upwards [eventually_hasPeriod_conj cartan (isGerm_galoisHomologyMatrix Y dual₀), eventually_mem_galois Y] with σ hσ mem β hβ
  have zero := hβ.self_of_nhds
  rw [show localAut Y 1 = 1 from Y.aut_one] at zero
  obtain ⟨N, zero, le⟩ := (zero.eventually.and (eventually_le_atBot V)).exists
  obtain ⟨W, sub, characteristic⟩ := hP.exists_characteristic_le N
  have char : IsCharacter W.toSubgroup β := (isCharacter_of_mem zero).mono sub
  have acts (τ) : ActsOn W.toSubgroup (localAut Y τ) := ⟨Y.continuous_aut _, fun y => (characteristic _ (Y.continuous_aut _) y).1⟩
  obtain ⟨e, b, dual⟩ := Y.exists_isDualBasis hP.1 W.toOpenSubgroup
  have ht := isHodgeTateGerm Y dual hP hg tate
  have mul (σ τ : LocalGroup p) (hσ : σ.toRingEquiv ∈ Y.galois) (hτ : τ.toRingEquiv ∈ Y.galois) :
      galoisHomologyMatrix Y e b (σ * τ) = galoisHomologyMatrix Y e b σ * galoisHomologyMatrix Y e b τ :=
    (congrArg _ (Y.aut_mul hσ hτ)).trans (homologyMatrix_mul dual (acts σ) (acts τ))
  simp only [← vecMul_mem_hodgeTateWeightZeroPart_iff Y dual hP hg (acts _) char] at hβ ⊢
  refine ht.vecMul_mem tate (σ := σ) (.of_mul_eq_one (galoisHomologyMatrix Y e b σ⁻¹) ?_) ?_ (fun c hc ker => hσ c hc ?_) hβ
  · rw [← mul σ σ⁻¹ mem (Y.galois.inv_mem mem), mul_inv_cancel, ht.map_one]
  · filter_upwards [eventually_mem_galois Y, (tendsto_conj σ).eventually (eventually_mem_galois Y)] with τ hτ conj
    rw [← mul _ σ conj mem, inv_mul_cancel_right, mul σ τ mem hτ]
  · filter_upwards [h W (sub.trans le), (eventually_actsOn Y V).filter_mono inf_le_left] with τ h acts₀ one
    exact ker τ ((homologyMatrix_eq_one dual (acts τ)).2 (h ((homologyMatrix_eq_one dual₀ acts₀).1 one)))

theorem not_eventually_scalar (tate : AxSenTate 2) (cartan : Cartan 2) (Y : Curve 2 (PadicAlgCl 2) P)
    (hP : IsProSurfaceGroup 2 g P) (hg : 2 ≤ g) :
    ¬ ∀ᶠ V : OpenNormalSubgroup P in atBot, ∀ ψ : Character 2 V.toSubgroup, IsOpen (ψ.ker : Set V.toSubgroup) → ψ ≠ 1 →
      IsScalarAt (Y.restrict V.toOpenSubgroup) ψ ∧ KeepsFiltration (Y.restrict V.toOpenSubgroup) ψ := by
  intro h
  have := nonempty_openNormalSubgroup P
  obtain ⟨V₀, deep⟩ := eventually_atBot.1 h
  refine not_eventually_keeps Y hP hg <| (eventually_hasWeightZero tate cartan Y hP hg (V := V₀)
    (chiefSeries_induction hP.1 (by simp) fun V le W sub index ih => ?_)).mono fun σ hσ β hβ => ?_
  · exact (ih.and (eventually_fixesCohomology Y hP hg tate sub index fun ψ hψ ne => (deep V le ψ hψ ne).1)).mono
      fun _ h => h.2 ∘ h.1
  · have ha : Continuous (localAut Y σ) := Y.continuous_aut _
    exact (hasWeightZero_twist _ ha).2 <| hasWeightZero_of_translates Y _ hP hg (h.mono fun _ h ψ hψ ne => (h ψ hψ ne).2)
      (fun b hb => (hasWeightZero_twist _ ha).1 (hσ b hb)) hβ

end Torelli

theorem someMemberMoves (tate : AxSenTate 2) {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup 2 g P) (Y : Curve 2 (PadicAlgCl 2) P) (cartan : Cartan 2) (hg : 2 ≤ g) :
    SomeMemberMoves Y := fun h =>
  Torelli.not_eventually_scalar (P := .of P) tate cartan Y hP hg
    (h.mono fun _ h ψ hψ ne => by_contra fun moves => h ⟨ψ, hψ, ne, moves⟩)

end MainClauses.AnabelianReciprocity.ProP.Two
