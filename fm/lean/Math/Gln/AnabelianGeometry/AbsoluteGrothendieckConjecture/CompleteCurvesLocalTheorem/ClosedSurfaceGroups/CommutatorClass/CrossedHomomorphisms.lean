import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.CommutatorClass.CharacterPowerSeries

open scoped MvPowerSeries.WithPiTopology

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.I
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.CoefficientRings MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
  [T2Space V] [TotallyDisconnectedSpace V] {g : ℕ} {s : Gen g 0 → V}

theorem mem_ideal_of_additive_mod_of_generators_mem (hP : ProP p V) (hs : Pres p s) {R : Type} [CommRing R] [TopologicalSpace R] (J : Ideal R)
    (hJ : IsClosed (J : Set R)) (η : V → R) (hc : Continuous η) (hη : ∀ v w, η (v * w) - η v - η w ∈ J)
    (h0 : ∀ t, η (s t) ∈ J) (v : V) : η v ∈ J := by
  have h1 : η 1 ∈ J := by
    have := J.neg_mem (hη 1 1)
    rwa [mul_one, sub_self, zero_sub, neg_neg] at this
  let S : Subgroup V :=
    { carrier := η ⁻¹' J
      one_mem' := h1
      mul_mem' := fun {a b} ha hb => by
        have := J.add_mem (J.add_mem (hη a b) hb) ha
        rwa [sub_add_cancel, sub_add_cancel] at this
      inv_mem' := fun {a} ha => by
        have := J.sub_mem (J.sub_mem h1 ha) (hη a a⁻¹)
        rwa [mul_inv_cancel, sub_sub_cancel] at this }
  have hle : Subgroup.closure (Set.range s) ≤ S := (Subgroup.closure_le _).2 (by rintro _ ⟨t, rfl⟩; exact h0 t)
  have hd := (surfaceDuality_generators_dense p V g 0 s hP hs).mono (show _ ⊆ η ⁻¹' J from hle)
  have := hd v
  rwa [(hJ.preimage hc).closure_eq] at this

theorem additive_eq_zero_of_generators_eq_zero₃ (hP : ProP p V) (hs : Pres p s) (η : V → ℤ_[p]) (hc : Continuous η)
    (hη : ∀ v w, η (v * w) = η v + η w) (h0 : ∀ t, η (s t) = 0) (v : V) : η v = 0 :=
  mem_ideal_of_additive_mod_of_generators_mem hP hs ⊥ isClosed_singleton η hc (fun v w => by rw [hη]; simp) h0 v

theorem surfaceRelator_units_eq_one {R : Type} [CommRing R] (u : Gen g 0 → Rˣ) : surfaceRelator₄ u = 1 := by
  simp [surfaceRelator₄, mul_comm]

theorem exists_dual_coordinates_generators (hP : ProP p V) (hs : Pres p s) : ∃ x : Gen g 0 → V → ℤ_[p], ∀ t, Continuous (x t) ∧
    (∀ v w, x t (v * w) = x t v + x t w) ∧ ∀ t', x t (s t') = if t' = t then 1 else 0 := by
  have hL := (cuspGroupConditionsImply_holds p V g 0 s hP hs ℤ_[p] CupNaturality.naturality_lemma1 1 continuous_const).2
  have h0 : ∀ a : Gen g 0 → ℤ_[p], foxRelatorValue ((1 : V →* ℤ_[p]ˣ) ∘ s) a = 0 := fun a => by
    have hc : cb ((1 : V →* ℤ_[p]ˣ) ∘ s) = 0 := by
      funext t
      rcases t with i | i | c
      · simp [cb, bd]
      · simp [cb, bd]
      · exact c.elim0
    rw [(openSubgroupFormulation_holds₃ _ g 0 _ (surfaceRelator_units_eq_one _)).1, ← (compactSupportCohomologyCone_holds _ g 0 _ (surfaceRelator_units_eq_one _)).2.1, hc]
    simp
  choose x hx _ using fun t => hL (Pi.single t 1) (h0 _)
  refine ⟨x, fun t => ⟨(hx t).1.1, fun v w => by simpa using (hx t).1.2 v w, fun t' => ?_⟩⟩
  simpa [Pi.single_apply] using congrFun (hx t).2 t'

theorem mem_ideal_of_forall_hom_eq_zero₂ (hP : ProP p V) (hs : Pres p s) {h : ℕ} (J : Ideal (MvPowerSeries (Fin h) ℤ_[p]))
    (hJ : IsClosed (J : Set (MvPowerSeries (Fin h) ℤ_[p]))) (ξ : V → MvPowerSeries (Fin h) ℤ_[p])
    (hc : Continuous ξ) (hξ : ∀ v w, ξ (v * w) - ξ v - ξ w ∈ J) (y : V)
    (hy : ∀ l : V → ℤ_[p], Continuous l → (∀ v w, l (v * w) = l v + l w) → l y = 0) : ξ y ∈ J := by
  obtain ⟨x, hx⟩ := exists_dual_coordinates_generators hP hs
  have := mem_ideal_of_additive_mod_of_generators_mem hP hs J hJ (fun v => ξ v - ∑ t, x t v • ξ (s t))
    (hc.sub (continuous_finsetSum _ fun t _ => (hx t).1.smul continuous_const))
    (fun v w => by
      convert hξ v w using 1
      simp only [(hx _).2.1, add_smul, Finset.sum_add_distrib]
      ring)
    (fun t => by simp [(hx _).2.2]) y
  simpa [fun t => hy (x t) (hx t).1 (hx t).2.1] using this

theorem pres_of_surfSys₂ {F : Type} [Group F] [TopologicalSpace F] {W : Subgroup F} {a b : Fin g → W}
    (hS : SurfSys p W g a b) : Pres p (Sum.elim a (Sum.elim b Fin.elim0) : Gen g 0 → W) := by
  refine ⟨by simpa [surfaceRelator₄] using hS.2.1, fun P _ _ hP σ hσ => ?_⟩
  obtain ⟨t, ht, hu⟩ := hS.2.2 P hP (fun i => σ (ga i)) (fun i => σ (gb i)) (by simpa [surfaceRelator₄] using hσ)
  refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (ga i), fun i => ht'.2 (gb i)⟩⟩
  rintro (i | i | c)
  · exact ht.2.1 i
  · exact ht.2.2 i
  · exact c.elim0

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.I
