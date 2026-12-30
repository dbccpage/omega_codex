import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial Topology Filter

private theorem eq_zero_of_eventually_zero_off_countable (g : ℂ → ℂ) (hg : Continuous g) (T : Set ℂ) (hT : T.Countable)
    (h : ∀ z ∉ T, g z = 0 → ∀ᶠ w in 𝓝 z, g w = 0) (z : ℂ) (hz : ∀ᶠ w in 𝓝 z, g w = 0) :
    ∀ w, g w = 0 := by
  have hd : Dense Tᶜ := hT.dense_compl ℝ
  have hc : IsPreconnected Tᶜ :=
    (hT.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have hcl : IsClosed {w | g w = 0} := isClosed_eq hg continuous_const
  have hs : Tᶜ ⊆ interior {w | g w = 0} := by
    refine hc.subset_of_closure_inter_subset isOpen_interior ?_ ?_
    · obtain ⟨w, h1, h2⟩ := hd.inter_open_nonempty _ isOpen_interior
        ⟨z, mem_interior_iff_mem_nhds.2 hz⟩
      exact ⟨w, h2, h1⟩
    · rintro w ⟨h1, h2⟩
      exact mem_interior_iff_mem_nhds.2 (h w h2 (closure_minimal interior_subset hcl h1))
  intro w
  exact closure_minimal (hs.trans interior_subset) hcl (hd w)

private theorem exists_chart_of_isLocalHomeomorph {Y : Type} [TopologicalSpace Y] (π : Y → ℂ) (h : IsLocalHomeomorph π)
    (y : Y) : ∃ σ : ℂ → Y, Continuous σ ∧ Set.range σ ∈ 𝓝 y ∧ Function.Injective (π ∘ σ) := by
  obtain ⟨e, hy, rfl⟩ := h y
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hy)
  let u : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall (e y) r
  have us : u.source = Set.univ := OpenPartialHomeomorph.univBall_source _ _
  have ut : u.target = Metric.ball (e y) r := OpenPartialHomeomorph.univBall_target _ hr
  have um : ∀ z, u z ∈ e.target := fun z => hb (ut ▸ u.map_source (us ▸ Set.mem_univ z))
  refine ⟨fun z => e.symm (u z), ?_, ?_, ?_⟩
  · exact e.continuousOn_symm.comp_continuous (OpenPartialHomeomorph.continuous_univBall _ _) um
  · have h1 : e ⁻¹' Metric.ball (e y) r ∈ 𝓝 y :=
      e.continuousAt hy (Metric.ball_mem_nhds _ hr)
    filter_upwards [h1, e.open_source.mem_nhds hy] with w h2 h3
    refine ⟨u.symm (e w), ?_⟩
    have h4 : u (u.symm (e w)) = e w := u.right_inv (ut ▸ h2)
    simp only [h4, e.left_inv h3]
  · intro a b hab
    simp only [Function.comp, e.right_inv (um _)] at hab
    exact u.injOn (us ▸ Set.mem_univ a) (us ▸ Set.mem_univ b) hab

private theorem isClopen_interior_zeroSet {Y : Type} [TopologicalSpace Y] (π : Y → ℂ) (h : IsLocalHomeomorph π)
    (f : Y → ℂ) (hf : Continuous f) (T : Set ℂ) (hT : T.Finite)
    (hl : ∀ y, π y ∉ T → f y = 0 → ∀ᶠ w in 𝓝 y, f w = 0) :
    IsClopen (interior {y | f y = 0}) := by
  refine ⟨closure_subset_iff_isClosed.1 fun y hy => ?_, isOpen_interior⟩
  obtain ⟨σ, hσ, hr, hi⟩ := exists_chart_of_isLocalHomeomorph π h y
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := mem_closure_iff_nhds.1 hy _ hr
  have := eq_zero_of_eventually_zero_off_countable (f ∘ σ) (hf.comp hσ) ((π ∘ σ) ⁻¹' T) (hT.preimage hi.injOn).countable
    (fun w h1 h2 => hσ.continuousAt.eventually (hl _ h1 h2)) z
    (hσ.continuousAt.eventually (mem_interior_iff_mem_nhds.1 hz))
  refine mem_interior_iff_mem_nhds.2 (mem_of_superset hr ?_)
  rintro _ ⟨w, rfl⟩
  exact this w

private theorem root_mem_kk_of_coeff_mem (c : ℂ[X]) (hc : c ≠ 0) (h : ∀ j, c.coeff j ∈ kk) (z : ℂ)
    (hz : c.eval z = 0) : z ∈ kk := by
  let K := algebraicClosure ℚ ℂ
  have hl : c ∈ lifts (algebraMap K ℂ) :=
    (lifts_iff_coeff_lifts c).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨d, rfl⟩ := hl
  have ha : IsAlgebraic K z := by
    refine ⟨d, ?_, ?_⟩
    · rintro rfl
      exact hc (map_zero _)
    · rw [← eval_map_algebraMap]
      exact hz
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  have : IsAlgebraic ℚ z := ha.restrictScalars ℚ
  exact mem_algebraicClosure_iff.2 this

private theorem continuous_evalEval_comp₂ {Y : Type} [TopologicalSpace Y] (a b : Y → ℂ) (ha : Continuous a)
    (hb : Continuous b) (q : ℂ[X][X]) : Continuous fun y => q.evalEval (a y) (b y) := by
  induction q using Polynomial.induction_on with
  | C c => simp only [evalEval_C]; exact c.continuous.comp ha
  | add p q hp hq => simp only [evalEval_add]; exact hp.add hq
  | monomial n c hn =>
    simp only [pow_succ, ← mul_assoc, evalEval_mul, evalEval_X] at hn ⊢; exact hn.mul hb

theorem b1_galoisIdentityImplication : galoisIdentityImplication := by
  intro _ _ _ S Y _ p hS hp f hf r s hr h0 hj
  obtain ⟨q, hm, hc, hq⟩ := hf
  obtain ⟨q1, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hm.ne_zero 0
  generalize rootMultiplicity 0 q = e at h1
  simp only [map_zero, sub_zero, X_dvd_iff] at h1 h2
  have hk : ∀ j, (q1.coeff 0).coeff j ∈ kk := fun j => by
    have := hc (0 + e) j
    rwa [h1, coeff_X_pow_mul] at this
  have hπ : IsLocalHomeomorph fun y => (p y).1 :=
    (hS.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph).comp
      hp.1.isLocalHomeomorph
  have hl : ∀ y, (p y).1 ∉ {z | IsRoot (q1.coeff 0) z} → f y = 0 → ∀ᶠ w in 𝓝 y, f w = 0 := by
    intro y hy hy0
    have hne : q1.evalEval (p y).1 (f y) ≠ 0 := by
      rw [hy0, evalEval, map_zero, ← coeff_zero_eq_eval_zero]
      exact hy
    filter_upwards [(continuous_evalEval_comp₂ _ _ hπ.continuous f.continuous q1).continuousAt.eventually_ne hne]
      with w hw
    have := hq w
    rw [h1, evalEval_mul, evalEval_pow, evalEval_X] at this
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_right hw)
  have hcl := isClopen_interior_zeroSet _ hπ f f.continuous _ (finite_setOfPred_isRoot h2) hl
  have hr' : r ∈ interior {y | f y = 0} :=
    mem_interior_iff_mem_nhds.2 (hl r (fun h => hr (root_mem_kk_of_coeff_mem _ h2 hk _ h)) h0)
  exact interior_subset (s := {y | f y = 0})
    (hcl.connectedComponent_subset hr' (pathComponent_subset_component r hj))

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
