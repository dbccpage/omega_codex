import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricTowerQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.GaloisPlacesAbove

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements

def algEquivOverSubfieldOfLe {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L M : IntermediateField K Ω} (hM : M ≤ L) (s : Ω ≃ₐ[L] Ω) :
    Ω ≃ₐ[M] Ω := { s.toRingEquiv with commutes' := fun m => s.commutes ⟨m.1, hM m.2⟩ }

theorem solution_gives_curve_of_surfaceTowerSolutionUnique (hBRG : CurvesBelowTowersStatements.CurveTowerComparison) (h0 : SurfaceQuotientIsProfinite) (h1 : SurfaceQuotientTowerComparison) (hGK : GenusOverAlgebraicClosure) (hTWI : CurvesBelowTowersStatements.AllSolutionsMoveAlongTwist) (hUNQ : CurvesBelowTowersStatements.AllSurfaceTowerSolutionUnique) : CurvesBelowTowersStatements.B3B := by
  intro p _ K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hc hs hq _ _ hι T e hr ⟨K1, hK⟩
  obtain ⟨_, _, hsg⟩ := h0 p K Ω Q L C g a b h hp hc hs hq
  obtain ⟨-, r2, r3⟩ := h1 p K Ω Q L C g a b h hp hc hs hq
  obtain ⟨⟨n, hn⟩, -, g3, -⟩ := hBRG p K Ω L C hc
  have k1 : ∀ s : Ω ≃ₐ[L] Ω, ∀ z ∈ K1, ∃ w ∈ K1, e w = s (e z) := fun s z hz => by
    obtain ⟨σ, τ, κ, ho, hτ, -⟩ := r3 T e hr s
    obtain ⟨K2, hK2, h2⟩ := (hTWI _ Q T σ τ κ ∅ ho).2 g K1 hK
    rw [← hUNQ p _ Q g _ _ hsg hι T K1 K2 hK hK2] at h2
    exact ⟨τ z, (h2 z).2 hz, hτ z⟩
  obtain ⟨T1, θ, hf, hm, rfl⟩ := hK
  have ea : ∀ s z, (e.comp θ) (T1.af (h s) z) = s.1 ((e.comp θ) z) := fun s z => by
    rw [AlgHom.comp_apply, hm, hr.2]; rfl
  have eb : ∀ (s : Ω ≃ₐ[L] Ω) z, s ((e.comp θ) z) ∈ Set.range (e.comp θ) := fun s z => by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := k1 s (θ z) ⟨z, rfl⟩
    exact ⟨w, hw⟩
  generalize e.comp θ = ε at ea eb
  have ec : ∀ z, z ∈ fx (algebraicClosure K Ω) T1.af ⊤ ↔ ε z ∈ GeometricFunctionField L := fun z => by
    rw [tower_mem_fixedField_top_iff, g3, hq.2.1.forall]
    exact forall_congr' fun s => by rw [← ea]; exact ε.injective.eq_iff.symm
  obtain ⟨M, hM, hcM, he⟩ := exists_curve_below_of_stable_subfield hc hn ((fx (algebraicClosure K Ω) T1.af ⊤).map ε)
    (by rintro _ ⟨z, hz, rfl⟩; exact (ec z).1 hz)
    (fun hb => by
      obtain ⟨y, hy, ht⟩ := gal_tr hf.1
      have : ε y ∈ (⊥ : IntermediateField (algebraicClosure K Ω) Ω) := hb ▸ ⟨y, hy, rfl⟩
      obtain ⟨c, hc⟩ := mem_bot.1 this
      rw [← ε.commutes] at hc
      exact ht (ε.injective hc ▸ isAlgebraic_algebraMap c))
    (by
      rintro s _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw⟩ := eb s z
      exact ⟨w, (ec w).2 (hw ▸ map_mem_constantExtension L s ((ec z).1 hz)), hw⟩)
  obtain ⟨i, i1, ir⟩ := exists_continuous_hom_representing_tower T1 ε hcM he.symm
  have i3 : ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s := fun s t hst =>
    deck_eq_of_embedded_action_eq T1 ε fun z => by rw [ir.2, ea, hst]
  have i2 : Function.Surjective i := fun d => by
    obtain ⟨s, rfl⟩ := hq.2.1 d
    exact ⟨⟨algEquivOverSubfieldOfLe hM s.1, (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic M _).2 ((FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic L _).1 s.2)⟩, i3 _ _ fun _ => rfl⟩
  have i4 : ∀ (u : Ω ≃ₐ[M] Ω) z, u (ε z) ∈ Set.range ε := fun u z => by
    obtain ⟨s, hs⟩ := r2 ((u.restrictScalars K).algebraicClosure)
    have hs' : ∀ y, IsAlgebraic K y → s y = u y := fun y hy => hs ⟨y, mem_algebraicClosure_iff.2 hy⟩
    have ht : (algEquivOverSubfieldOfLe hM s)⁻¹ * u ∈ Ge M := (FinitelyGeneratedFields.mem_geometricGroup_iff_fixes_algebraic M _).2 fun y hy => by
      show s.symm (u y) = y
      rw [← hs' y hy, s.symm_apply_apply]
    have e1 : ε (T1.af (i ⟨_, ht⟩) z) = s.symm (u (ε z)) := ir.2 ⟨_, ht⟩ z
    have := eb s (T1.af (i ⟨_, ht⟩) z)
    rwa [e1, s.apply_symm_apply] at this
  have hQ : IsStableUnramifiedProPQuotient M ∅ p i := ⟨i1, i2, maxProPUnramifiedKernel_le_ker T1 ε hsg.2.1 hcM he.symm i1 i2 ir hf.2, ker_map_normal_of_Rep T1 ε ir i4⟩
  exact ⟨M, hM, hcM.2.1, i, (hGK p K Ω Q M ∅ g a b i hp hcM hs hQ hι T1 ε ir).1 hf, i3⟩
end ProPGrothendieck
