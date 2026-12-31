import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SolutionSubfieldToCurve

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω]

def galoisInclusionHom₂ {L M : IntermediateField K Ω} (hM : M ≤ L) : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[M] Ω) :=
  MonoidHom.mk' (algEquivOverSubfieldOfLe hM) fun _ _ => rfl

theorem exists_mul_inv_inclusion_mem_geometricGroup {L M : IntermediateField K Ω} (hM : M ≤ L)
    (hs : ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, ∃ s : Ω ≃ₐ[L] Ω, ∀ c : algebraicClosure K Ω, s (c : Ω) = (σ c : Ω))
    (u : Ω ≃ₐ[M] Ω) : ∃ s, u * (galoisInclusionHom₂ hM s)⁻¹ ∈ Ge M := by
  obtain ⟨s, hs⟩ := hs ((u.symm.restrictScalars K).algebraicClosure)
  refine ⟨s⁻¹, (mem_geometricGroup_iff_fixes_isAlgebraic _).2 fun y hy => ?_⟩
  have : s y = u.symm y := hs ⟨y, mem_algebraicClosure_iff.2 hy⟩
  show u (s y) = y
  rw [this, u.apply_symm_apply]

variable [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Group Q] [TopologicalSpace Q]

theorem surjective_of_represents_tower {M : IntermediateField K Ω} (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (e : T.KK →ₐ[algebraicClosure K Ω] Ω) (hc : Cv M ∅)
    (he : (fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField M) {i : Ge M →* Q} (hr : Rep M i T e) : Function.Surjective i := fun d => by
  let _ : Algebra T.KK Ω := e.toRingHom.toAlgebra
  have : Algebra.IsIntegral T.KK Ω := ⟨isIntegral_tower_embedding T e hc he⟩
  have : IsAlgClosure T.KK Ω := ⟨inferInstance, inferInstance⟩
  let γ := IsAlgClosure.equivOfEquiv Ω Ω (T.af d)
  have h1 : ∀ z, γ (e z) = e (T.af d z) := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (T.af d)
  have h2 : ∀ y ∈ GeometricFunctionField M, γ y = y := fun y hy => by
    rw [← he] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (h1 z).trans (congrArg e ((tower_mem_fixedField_top_iff _ _).1 hz d))
  let s : Ω ≃ₐ[M] Ω := { γ with commutes' := fun m => h2 _ (subset_adjoin _ _ m.2) }
  have hs : s ∈ Ge M := (mem_geometricGroup_iff_fixes_isAlgebraic s).2 fun y hy => h2 y ((GeometricFunctionField M).algebraMap_mem ⟨y, mem_algebraicClosure_iff.2 hy⟩)
  exact ⟨⟨s, hs⟩, deck_eq_of_embedded_action_eq T e fun z => (hr.2 _ z).trans (h1 z)⟩

theorem exists_complete_curve_of_stable_full_tower [CharZero K] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (hb : CurvesBelowTowersStatements.CurveTowerComparison) (hl : RestrictionToConstantsOpenSurjective) (gk : GenusOverAlgebraicClosure) {g : ℕ} {a b : Fin g → Q} {L : IntermediateField K Ω} {C} (hc : Cv L C) (h2 : p ≠ 2)
    (hS : IsProPSurfaceGroup p a b) (hP : ProP p Q) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) (h : Ge L →* Q) (κ : (Ω ≃ₐ[L] Ω) → MulAut Q)
    (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (ε : T.KK →ₐ[algebraicClosure K Ω] Ω) (hf : T.IsFreeOnPlacesWithGenus g)
    (ea : ∀ s z, ε (T.af (h s) z) = s.1 (ε z)) (eb : ∀ s : Ω ≃ₐ[L] Ω, ∃ τ : T.KK ≃+* T.KK, (∀ z, ε (τ z) = s (ε z)) ∧
      ∀ d z, τ (T.af d z) = T.af (κ s d) (τ z)) :
    ∃ (M : IntermediateField K Ω) (hM : M ≤ L), Cv M ∅ ∧ ∃ i : Ge M →* Q, Function.Surjective i ∧ i.ker = MaxProPUnramifiedKernel M ∅ p ∧
      (∀ (s : Ge L) (t : Ge M), t.1 = galoisInclusionHom₂ hM s.1 → i t = h s) ∧
      ∀ s (x y : Ge M), y.1 = galoisInclusionHom₂ hM s * x.1 * (galoisInclusionHom₂ hM s)⁻¹ → i y = κ s (i x) := by
  obtain ⟨⟨n, hn⟩, -, g3, -⟩ := hb p K Ω L C hc
  obtain ⟨-, -, -, l4, -⟩ := hl K Ω L C hc
  obtain ⟨M, hM, hcM, he⟩ := exists_curve_below_of_stable_subfield hc hn ((fx (algebraicClosure K Ω) T.af ⊤).map ε)
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact (g3 _).2 fun s => (ea s z).symm.trans (congrArg ε ((tower_mem_fixedField_top_iff _ _).1 hz _)))
    (fun hb => by
      obtain ⟨y, hy, ht⟩ := gal_tr hf.1
      have : ε y ∈ (⊥ : IntermediateField (algebraicClosure K Ω) Ω) := hb ▸ ⟨y, hy, rfl⟩
      obtain ⟨c, hc⟩ := mem_bot.1 this
      rw [← ε.commutes] at hc
      exact ht (ε.injective hc ▸ isAlgebraic_algebraMap c))
    (by
      rintro s _ ⟨z, hz, rfl⟩
      obtain ⟨τ, t1, t2⟩ := eb s
      refine ⟨τ z, (tower_mem_fixedField_top_iff _ _).2 fun d => ?_, t1 z⟩
      obtain ⟨d, rfl⟩ := (κ s).surjective d
      rw [← t2, (tower_mem_fixedField_top_iff _ _).1 hz d])
  obtain ⟨i, i1, ir⟩ := exists_continuous_hom_representing_tower T ε hcM he.symm
  have i2 := surjective_of_represents_tower T ε hcM he.symm ir
  have i4 : ∀ (u : Ω ≃ₐ[M] Ω) z, u (ε z) ∈ Set.range ε := fun u z => by
    obtain ⟨s, hs⟩ := exists_mul_inv_inclusion_mem_geometricGroup hM l4 u
    obtain ⟨τ, t1, -⟩ := eb s
    refine ⟨T.af (i ⟨_, hs⟩) (τ z), ?_⟩
    rw [ir.2, t1]
    show u (s.symm (s _)) = _
    rw [s.symm_apply_apply]
  have hQ : IsStableUnramifiedProPQuotient M ∅ p i := ⟨i1, i2, maxProPUnramifiedKernel_le_ker T ε hP hcM he.symm i1 i2 ir hf.2, ker_map_normal_of_Rep T ε ir i4⟩
  refine ⟨M, hM, hcM, i, i2, (gk p K Ω Q M ∅ g a b i h2 hcM hS hQ hι T ε ir).1 hf, fun s t hst => deck_eq_of_embedded_action_eq T ε fun z => ?_,
    fun s x y hy => deck_eq_of_embedded_action_eq T ε fun z => ?_⟩
  · rw [ir.2, ea, hst]; rfl
  · obtain ⟨τ, t1, t2⟩ := eb s
    obtain ⟨z, rfl⟩ := τ.surjective z
    rw [← t2, ir.2, t1, t1, ir.2, hy]
    show s (x.1 (s.symm (s _))) = _
    rw [s.symm_apply_apply]

theorem exists_full_tower_of_complete_curve [CharZero K] [IsTopologicalGroup Q] [T2Space Q] (hp : CurvesBelowTowersStatements.CompleteQuotientIsProP) (hr : CurvesBelowTowersStatements.QuotientHasTower) (gk : GenusOverAlgebraicClosure) {g : ℕ} {a b : Fin g → Q}
    {L M : IntermediateField K Ω} {C} (hc : Cv L C) (h2 : p ≠ 2) (hS : IsProPSurfaceGroup p a b) (hι : Nonempty (algebraicClosure K Ω →+* Qb p))
    (h : Ge L →* Q) (hh : Continuous h) (hM : M ≤ L) (hC : Cv M ∅) (i : Ge M →* Q) (i1 : Function.Surjective i)
    (i2 : i.ker = MaxProPUnramifiedKernel M ∅ p) (i3 : ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s) :
    ∃ (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (ε : T.KK →ₐ[algebraicClosure K Ω] Ω), T.IsFreeOnPlacesWithGenus g ∧
      (∀ s z, ε (T.af (h s) z) = s.1 (ε z)) ∧ (fx _ T.af ⊤).map ε = GeometricFunctionField M := by
  have := hc.2.2.2.1
  have := hC.2.2.2.1
  have hQ : IsStableUnramifiedProPQuotient M ∅ p i := ⟨continuous_geometricGroup_hom_of_compatible hc.1 h i hh i3, i1, i2.ge, i2 ▸ (hp p K Ω M ∅ hC).1⟩
  obtain ⟨⟨T, ε, hR⟩, hT⟩ := hr p K Ω M ∅ hC Q i hQ
  refine ⟨T, ε, (gk p K Ω Q M ∅ g a b i h2 hC hS hQ hι T ε hR).2 i2, fun s z => ?_, (hT T ε hR).1⟩
  obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hM s
  rw [← i3 s t ht, hR.2, ht]
end ProPGrothendieck
