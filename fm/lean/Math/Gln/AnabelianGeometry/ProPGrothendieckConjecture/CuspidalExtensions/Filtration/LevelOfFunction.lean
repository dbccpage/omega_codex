import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Topology

theorem exists_level_of_locallyConstant_pi {ι F R : Type} [Finite ι] [Group F] [TopologicalSpace F] [Pf F] (φ : (ι → F) → R) (hφ : IsLocallyConstant φ) :
    ∃ U : OpenNormalSubgroup F, ∀ t t', (∀ i, (t i)⁻¹ * t' i ∈ U) → φ t' = φ t := by
  have h1 : ∀ᶠ x in 𝓝 (1 : ι → F), ∀ t ∈ Set.univ, φ (t * x) = φ t := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have h := (hφ.comp_continuous (f := fun z : (ι → F) × (ι → F) => z.2 * z.1) (by fun_prop)).prodMk (hφ.comp_continuous continuous_snd)
    filter_upwards [h.eventually_eq (1, t)] with z hz
    simp only [Function.comp, mul_one, Prod.mk.injEq] at hz
    rw [hz.1, hz.2]
  rw [Filter.Eventually, nhds_pi, Filter.mem_pi] at h1
  obtain ⟨I, -, V, hV, hI⟩ := h1
  have h2 : (⋂ i, V i) ∈ 𝓝 (1 : F) := Filter.iInter_mem.2 hV
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 h2)
  refine ⟨U, fun t t' h => ?_⟩
  have := hI (a := t⁻¹ * t') (fun i _ => Set.mem_iInter.1 (interior_subset (hU (h i))) i) t trivial
  simpa using this

theorem levelOfFunction_FY_of_MZ : ScaledMeasureLemma → FilteredGroupLemma1 := by
  intro hMZ p _ B F _ _ _ _ la ac Γ a σ j ha hσ
  induction j with
  | zero => intro _; exact ha
  | succ j ih =>
    intro h
    have h1 := ih (Γ.anti _ h)
    rw [Γ.ker _ a h1]
    refine hMZ p _ (Γ.pr (j + 1) a) (ac σ ∘ ·) (la σ ^ (j + 1)) (Γ.ms _ a h1)
      (continuous_pi fun i => (Γ.ct σ).comp (continuous_apply i)) (fun H => hσ (H.of_pow (by simp))) (fun k φ => ?_) fun k φ ψ hT => ?_
    · obtain ⟨U, hU⟩ := exists_level_of_locallyConstant_pi φ φ.isLocallyConstant
      obtain ⟨r, hr, H⟩ := Γ.per σ U.toOpenSubgroup
      refine ⟨r, hr, fun t => hU _ _ fun i => ?_⟩
      have : ∀ (r : ℕ) (t : Fin (j + 1) → F), (fun t => ac σ ∘ t)^[r] t i = ac (σ ^ r) (t i) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih => intro t; rw [Function.iterate_succ_apply, ih, pow_succ, map_mul]; rfl
      rw [this]; exact H _
    rw [← Γ.cj σ _ a h1 k φ ψ (by simpa using hT)]
    have h2 := (Γ.no (j + 1)).conj_mem a h1 σ
    have h3 := Γ.mul _ k φ _ (Γ.anti _ h) _ h2
    rw [(Γ.ker _ _ (Γ.anti _ h)).1 h, zero_add] at h3
    rw [← h3]
    congr 1
    group
end ProPGrothendieck.CuspidalExtension
