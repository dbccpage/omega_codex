import Gln.ArtinConjecture.GaloisFields.Topology.RelativeChains.BumpFunction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable {X : Setup K N} {o : Fin (Fintype.card X.ι) ≃ X.ι} {ε : ℝ} {T : Set (Fin (Fintype.card X.ι) → X.Z)}
  {σ : Fin (Fintype.card X.ι) → X.Z} {t₀ : Fin (Fintype.card X.ι) → ℝ} {ρ : ℝ}
variable (hT : ArtinGalois.SmallRelativeCycleSubdivision.InvariantTypedFan X o ε T) (hpos : 0 < Fintype.card X.ι) (hσ : σ ∈ T)
include hT hpos hσ

theorem fv_eq_zero_of_short (hS : X.Std) {c : ℝ} (hB : ∀ t ∈ ball t₀ ρ, ¬ X.Short c (Lin X σ t, X.tag σ)) {z : X.Z}
    (hz : X.Short c z) : fv X σ t₀ ρ z = 0 := by
  by_contra hne
  by_cases hw : ∃ t, InTranslatedOpenCone X σ z.1 z.2 t
  · obtain ⟨t, ht⟩ := hw
    have hz' : z = (z.1, z.2) := rfl
    rw [hz', coneBump_eq_coordinateTent hT hpos hσ ht] at hne
    have hb := mem_ball_of_coordinateTent_ne_zero hne
    obtain ⟨g, -, hy, ha⟩ := ht
    apply hB t hb
    have e : X.vertexAction₂ g⁻¹ z = (Lin X σ t, X.tag σ) := by
      rw [← ArtinGaloisProofs.RelativeCycle.vertexAction_one X (Lin X σ t, X.tag σ), ← inv_mul_cancel g, ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂]
      congr 1
      show z = (X.act g (Lin X σ t), iK K N g • X.tag σ)
      rw [← Lin_tr, ← tag_tr hpos, ← hy, ha]
    rw [← e]
    exact short_vertexAction X hS g⁻¹ hz
  · exact hne (coneBump_eq_zero hw)

omit hpos in
theorem wit_of_term_ne_zero (hball : ∀ t ∈ ball t₀ ρ, ∀ i, 0 < t i) (g : GL (Fin N) K) (y : X.H)
    (h : coordinateTent t₀ ρ (co X o (ArtinGalois.SmallTriangulationOrientation.tr X g σ) y) ≠ 0) :
    InTranslatedOpenCone X σ y (X.tag (ArtinGalois.SmallTriangulationOrientation.tr X g σ)) (co X o (ArtinGalois.SmallTriangulationOrientation.tr X g σ) y) :=
  ⟨g, hball _ (mem_ball_of_coordinateTent_ne_zero h), (Lin_co X o _ (hT.nd _ (hT.inv g σ hσ)) y).symm, rfl⟩

theorem continuousOn_coneBump (hball : ∀ t ∈ ball t₀ ρ, ∀ i, 0 < t i) (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ContinuousOn (fun y => fv X σ t₀ ρ (y, a)) X.cone := by
  intro y₀ hy₀
  obtain ⟨V, hV, hfin⟩ := hT.lf (y₀, a) hy₀
  set F' := hfin.toFinset.filter (fun τ => ∃ g, τ = ArtinGalois.SmallTriangulationOrientation.tr X g σ) with hF'
  have hG : Continuous fun y => ∑ τ ∈ F', coordinateTent t₀ ρ (co X o τ y) :=
    continuous_finsetSum _ fun τ _ => (continuous_bet₂ t₀ ρ).comp (co_cont X o τ)
  have htag : ∀ τ ∈ F', X.tag τ = a := by
    intro τ hτ
    obtain ⟨h1, -⟩ := Finset.mem_filter.1 hτ
    obtain ⟨hτT, y', -, hin⟩ := hfin.mem_toFinset.1 h1
    rw [← snd_eq hT hpos hτT ⟨0, hpos⟩]
    exact hin.1 _
  have heq : ∀ y ∈ V, ∑ τ ∈ F', coordinateTent t₀ ρ (co X o τ y) = fv X σ t₀ ρ (y, a) := by
    intro y hyV
    by_cases hw : ∃ t, InTranslatedOpenCone X σ y a t
    · obtain ⟨t, g, ht, hy, ha⟩ := hw
      have hmem : ArtinGalois.SmallTriangulationOrientation.tr X g σ ∈ F' := by
        refine Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨hT.inv g σ hσ, y, hyV, ?_, t, fun i => (ht i).le, hy⟩, g, rfl⟩
        intro i
        rw [snd_eq hT hpos (hT.inv g σ hσ) i, ha]
      rw [coneBump_eq_coordinateTent hT hpos hσ ⟨g, ht, hy, ha⟩, Finset.sum_eq_single (ArtinGalois.SmallTriangulationOrientation.tr X g σ)]
      · rw [hy, co_Lin X o _ (hT.nd _ (hT.inv g σ hσ))]
      · intro τ hτ hne
        by_contra hb
        obtain ⟨g', rfl⟩ := (Finset.mem_filter.1 hτ).2
        obtain ⟨g'', hc, hy', -⟩ := wit_of_term_ne_zero hT hσ hball g' y hb
        have := faceToFace_unique hT hpos (hT.inv g σ hσ) (hT.inv g' σ hσ) (ha.trans (htag _ hτ).symm)
          (fun i => (ht i).le) (hball _ (mem_ball_of_coordinateTent_ne_zero hb)) (hy.symm.trans (Lin_co X o _ (hT.nd _ (hT.inv g' σ hσ)) y).symm)
        exact hne this.2.symm
      · intro h; exact absurd hmem h
    · rw [coneBump_eq_zero hw]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      by_contra hb
      obtain ⟨g', rfl⟩ := (Finset.mem_filter.1 hτ).2
      apply hw
      have := wit_of_term_ne_zero hT hσ hball g' y hb
      rw [htag _ hτ] at this
      exact ⟨_, this⟩
  have hca : ContinuousAt (fun y => fv X σ t₀ ρ (y, a)) y₀ :=
    hG.continuousAt.congr (Filter.eventually_of_mem hV heq)
  exact hca.continuousWithinAt

end ArtinGaloisProofs.v6_bump
