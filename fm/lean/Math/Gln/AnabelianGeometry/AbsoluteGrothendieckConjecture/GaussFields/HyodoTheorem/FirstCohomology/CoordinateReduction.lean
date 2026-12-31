import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Basic

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open Filter Topology Polynomial

universe u

theorem eval_isometricAutFixing_apply {CC : Type*} [NontriviallyNormedField CC] {K : Subfield CC} (σ : isometricAutFixing K)
    (q : Polynomial CC) (hq : ∀ n, q.coeff n ∈ K) (s : CC) :
    q.eval (σ.1 s) = σ.1 (q.eval s) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, isometricAutFixing_fix σ (hq i)]

theorem cocycleSplittingOfOneCoord_holds : cocycleSplittingOfOneCoord.{u} := by
  intro p _ CC _ _ _ _ _ S c hu ε r κ hK I b hb1 hbc0 hcont hcoc
  classical
  have hb1z : ∀ i, b 1 i = 0 := by
    intro i
    have h := hcoc 1 1 i
    rw [one_mul] at h
    have h1 : (1 : isometricAutFixing S.FF).1 (b 1 i) = b 1 i := rfl
    rw [h1] at h
    linear_combination -h
  set t : I → ℝ := fun i => ⨆ σ : isometricAutFixing S.FF, ‖b σ i‖ with ht
  have hbdd : ∀ i, BddAbove (Set.range fun σ : isometricAutFixing S.FF => ‖b σ i‖) :=
    fun i => ⟨1, by rintro _ ⟨σ, rfl⟩; exact hb1 σ i⟩
  have hle_t : ∀ σ i, ‖b σ i‖ ≤ t i := fun σ i => le_ciSup (hbdd i) σ
  have ht1 : ∀ i, t i ≤ 1 := fun i => ciSup_le (fun σ => hb1 σ i)
  have ht0 : ∀ i, 0 ≤ t i := fun i => (norm_nonneg _).trans (hle_t 1 i)
  have hfin : ∀ e : ℝ, 0 < e → {i | e < t i}.Finite := by
    intro e he
    obtain ⟨T, hT, hTc⟩ := hcont 1 e he
    choose q hq0 hqc hqs using hT
    let Φ : isometricAutFixing S.FF → (T → CC) := fun σ s => σ.1 s
    have hΦfin : (Set.range Φ).Finite := by
      refine Set.Finite.subset (Set.Finite.pi (t := fun s : T => ((q s.1 s.2).roots.toFinset : Set CC))
        (fun s => Finset.finite_toSet _)) ?_
      rintro _ ⟨σ, rfl⟩ s _
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [mem_roots (hq0 s.1 s.2), IsRoot, eval_isometricAutFixing_apply σ _ (hqc s.1 s.2), hqs s.1 s.2, map_zero]
    have hsub : {i | e < t i} ⊆ ⋃ (v) (hv : v ∈ Set.range Φ), {i | e < ‖b hv.choose i‖} := by
      intro i hi
      have hi' : e < ⨆ σ : isometricAutFixing S.FF, ‖b σ i‖ := hi
      obtain ⟨σ, hσ⟩ := exists_lt_of_lt_ciSup hi'
      have hv : Φ σ ∈ Set.range Φ := ⟨σ, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨Φ σ, hv, ?_⟩
      set ρ := hv.choose with hρ
      have hρσ : Φ ρ = Φ σ := hv.choose_spec
      set τ := ρ⁻¹ * σ with hτ
      have hτT : ∀ s ∈ T, τ.1 s = (1 : isometricAutFixing S.FF).1 s := by
        intro s hs
        have hs' := congrFun hρσ ⟨s, hs⟩
        change ρ⁻¹.1 (σ.1 s) = s
        change ρ.1 s = σ.1 s at hs'
        rw [← hs']
        change ρ.1.symm (ρ.1 s) = s
        exact RingEquiv.symm_apply_apply _ _
      have hτe : ‖b τ i‖ ≤ e := by
        have := hTc τ hτT i
        rwa [hb1z, sub_zero] at this
      have hσe : b σ i = ρ.1 (b τ i) + b ρ i := by
        have := hcoc ρ τ i
        rwa [hτ, mul_inv_cancel_left] at this
      show e < ‖b ρ i‖
      by_contra hle
      push Not at hle
      have : ‖b σ i‖ ≤ e := by
        rw [hσe]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hle)
        rw [isometricAutFixing_norm]; exact hτe
      linarith
    refine Set.Finite.subset (Set.Finite.biUnion' hΦfin fun v hv => ?_) hsub
    have hev := (hbc0 hv.choose).eventually (Metric.ball_mem_nhds 0 he)
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hi ⊢
    exact hi.le
  have htend : Tendsto t cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    rw [Filter.eventually_cofinite]
    refine (hfin (e / 2) (half_pos he)).subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (ht0 i), not_lt] at hi ⊢
    linarith
  have hper : ∀ i, ∃ (β : Fin S.g → CC) (x' : CC),
      (∀ j, β j ∈ S.FF ∧ ‖β j‖ ≤ (p : ℝ) ^ c * t i) ∧ ‖x'‖ ≤ (p : ℝ) ^ c * t i ∧
        ∀ σ, b σ i = ∑ j, β j * S.zp (κ j σ) + (σ.1 x' - x') := fun i =>
    hu ε r κ hK (fun σ => b σ i) (t i) (ht0 i) (fun σ => hle_t σ i)
      (fun σ e he => by
        obtain ⟨T, hT, hTc⟩ := hcont σ e he
        exact ⟨T, hT, fun τ hτ _ => hTc τ hτ i⟩)
      (fun σ τ => hcoc σ τ i)
  choose β x' hβ hx' hrep using hper
  have hpc : 0 ≤ (p : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have htc : Tendsto (fun i => (p : ℝ) ^ c * t i) cofinite (𝓝 0) := by
    simpa using htend.const_mul ((p : ℝ) ^ c)
  refine ⟨fun j i => β i j, x', fun j i => (hβ i j).1, fun j => ?_, ?_, fun j i => ?_,
    fun i => ?_, fun σ i => hrep i σ⟩
  · exact squeeze_zero_norm (fun i => (hβ i j).2) htc
  · exact squeeze_zero_norm hx' htc
  · exact (hβ i j).2.trans (mul_le_of_le_one_right hpc (ht1 i))
  · exact (hx' i).trans (mul_le_of_le_one_right hpc (ht1 i))

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
