import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part25

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Function Filter Topology
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
theorem isOpen_layer_stabilizer {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} (x : IsGaloisExtensionByGroup j π) (O : OpenSubgroup P)
    (N : Subgroup E) (hN : ∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) : IsOpen (N : Set E) := by
  obtain ⟨k, ks, kc⟩ := k_act x
  obtain ⟨u, v, ou, -, su, sv, s⟩ := generalized_tube_lemma (s := {(1 : E)}) (t := (O : Set P)) isCompact_singleton O.isClosed.isCompact (O.isOpen.preimage kc) (by
    rintro ⟨e, y⟩ ⟨rfl, m⟩
    simpa using m)
  exact N.isOpen_of_mem_nhds (g := 1) (mem_of_superset (ou.mem_nhds (su rfl)) fun e m => (hN e).2 fun y => ⟨⟨_, s (Set.mk_mem_prod m (sv y.2))⟩, ks e y⟩)
theorem unramified_statement_of_unramified_almost_everywhere (ua : CurveUnramifiedAlmostEverywhere) : UnramifiedConsequence := by
  intro q _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b q2 x _ _ m O
  classical
  have := IsAlgClosure.isAlgClosed K (K := κ)
  obtain ⟨N, Δ, nΔ, H, ϖ, η, hN, hΔ, hH, hϖ, hη⟩ := k_dat (p := q) x O
  have mem : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms q (∅ : Set O), l ∈ H := fun l hl => SetLike.mem_coe.1 (hH ▸ ⟨hl.1, hl.2.1, fun y hy => by
    have e : y = 1 := Subtype.ext (by simpa using hy)
    have := hl.2.1 1 1
    rw [e]; simpa using this⟩)
  by_cases hb : H = ⊥
  · refine ⟨∅, ⊤, fun e _ A _ _ l hl y z _ => ?_⟩
    have e : l = 0 := by simpa [hb] using mem l hl
    simp [e]
  obtain ⟨F, _, _, _, r, C, ε, d, T, ⟨σ, α, ρ, h1, h2, -, -, ε0, εr⟩, inj⟩ := m O N Δ H ϖ η hN hΔ hH hϖ hη hb
  obtain _ | d := d
  · exact absurd (LinearMap.range_eq_bot.1 (εr.trans (by simp))) ε0
  have s : ∀ u : H, ∑ i, T i ((Pi.single 0 u : Fin (d + 1) → H) i) = T 0 u := fun u =>
    (Fintype.sum_eq_single 0 fun i hi => by rw [Pi.single_eq_of_ne hi, map_zero]).trans (by rw [Pi.single_eq_same])
  have t0 : Injective (T 0) := fun u v e => Pi.single_injective 0 (inj (a₁ := Pi.single 0 u) (a₂ := Pi.single 0 v) ((s u).trans (e.trans (s v).symm)))
  choose t c hu using fun i => ua q K κ F (C i) q2 (h1 i).1
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in 𝓝 1, σ e i = i ∧ α e i z = z := fun i z m => ((h1 i).2 z m).1.mem_nhds ⟨by simp, by simpa [eq_comm] using ((h1 i).2 z m).2 1 1⟩
  have ev : ∀ᶠ e in 𝓝 (1 : N ⧸ Δ), ∀ i, σ e i = i ∧ ∀ z ∈ t i, α e i z = z :=
    eventually_all.2 fun i => ((o i 0 (zero_mem _)).and ((t i).eventually_all.2 fun z _ => o i z z.2)).mono fun e h => ⟨h.1.1, fun z m => (h.2 z m).2⟩
  have ev1 : ∀ᶠ n : N in 𝓝 1, ∀ i, σ (n : N ⧸ Δ) i = i ∧ ∀ z ∈ t i, α (n : N ⧸ Δ) i z = z := (continuous_quotient_mk'.tendsto' (1 : N) (1 : N ⧸ Δ) rfl).eventually ev
  have ev2 : ∀ᶠ e in 𝓝 (1 : E), ∃ n : N, n.1 = e ∧ ∀ i, σ (n : N ⧸ Δ) i = i ∧ ∀ z ∈ t i, α (n : N ⧸ Δ) i z = z := by
    rw [← show ((1 : N) : E) = 1 from rfl, ← (isOpen_layer_stabilizer x O N hN).isOpenEmbedding_subtypeVal.map_nhds_eq 1, eventually_map]
    exact ev1.mono fun n h => ⟨n, rfl, h⟩
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := interior _) isOpen_interior (mem_interior_iff_mem_nhds.2 ev2)
  refine ⟨Finset.univ.biUnion c, W.toOpenSubgroup, fun e he A hc hi l hl y z k => ?_⟩
  obtain ⟨n, rfl, hn⟩ := interior_subset (w he)
  have r1 : ∀ v, ρ (n : N ⧸ Δ) v = v := fun v => funext fun i => Subtype.ext (funext fun w => by
    have sy := (h2 (n : N ⧸ Δ)).1 i
    rw [(hn i).1] at sy
    let u : Ge (C i) := ⟨.ofRingEquiv (f := ((α n i).trans w.1.toRingEquiv).trans (α n i).symm) fun z => (α n i).symm_apply_eq.2 (w.1.commutes ⟨_, (sy.2.1 _).2 z.2⟩), algEquiv_mem_geometric_group _⟩
    have f : ∀ z, w.1 (α n i z) = α n i (u.1 z) := fun z => ((α n i).apply_symm_apply _).symm
    exact (sy.2.2 v u w f).trans (hu i A (α n i) (π n.1) (fun _ h => hc (by simpa using ⟨i, h⟩)) hi (fun y => (sy.1 y).trans (by rw [hϖ])) (fun z h => (hn i).2 z h) _ (mem_hasTopPowerWeightCofinally_of_mem_span (v i).2) u w f).symm)
  have e : η (n : N ⧸ Δ) ⟨l, mem l hl⟩ = ⟨l, mem l hl⟩ := t0 ((LinearMap.congr_fun ((h2 (n : N ⧸ Δ)).2.2 (T 0) ⟨0, rfl⟩) _).trans (r1 _))
  exact (congrArg (·.1 z) e).symm.trans (hη n ⟨l, mem l hl⟩ y z k)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
