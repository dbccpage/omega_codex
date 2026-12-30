import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.ContinuousAutomorphismTrace

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
theorem _root_.ProPGrothendieck.PowerSeriesLayers.le_of (fe : FourthLayerStatement) : LayerMatrixDataExists := by
  intro p _ Y O c
  obtain ⟨h, x, χ, u⟩ := layer_property_of_as IR.universalStatement_holds _ le_rfl inner_le_homologyTrivialAutomorphisms_top O c.1
  obtain ⟨Φ⟩ := fe p h Y.odd u.2.1.1
  choose α a _ using (fx c u).1
  have A : ∀ (k : HomologyTrivialAutomorphisms p O) (J : Matrix _ _ (SurfacePowerSeriesRing p h)), (∀ i, IsSurfaceFoxVector x χ (rt c k (x i)) (J i)) → ∀ z ∈ ContinuousTwistedCocycles χ, (Φ.π * J.map (ge p h) * Φ.s) *ᵥ pc Φ x z = pc Φ x (z ∘ rt c k) := fun k J f z m =>
    cocycle_class_semilinear_action c u Φ (γ := .id _) (τ := .id _) (fun _ => rfl) f (character_rt_eq c u k) m
  obtain ⟨M, hM⟩ : ∃ M : HomologyTrivialAutomorphisms p O → Matrix _ _ _, ∀ k, ∀ z ∈ ContinuousTwistedCocycles χ, M k *ᵥ pc Φ x z = pc Φ x (z ∘ rt c k⁻¹) := ⟨_, fun k => A k⁻¹ (of fun i => α _) fun _ => a _⟩
  have ex : ∀ {M M' : Matrix (Fin (2 * h - 2)) _ (LayerCoefficientField p h)}, (∀ z ∈ ContinuousTwistedCocycles χ, M *ᵥ pc Φ x z = M' *ᵥ pc Φ x z) → M = M' := fun e => matrix_eq_of_mulVec_pc_eq c u Φ (.refl _) e
  let ρ : HomologyTrivialAutomorphisms p O →* Matrix _ _ (LayerCoefficientField p h) := ⟨⟨M, ex fun z m => by rw [hM _ z m, inv_one, map_one, one_mulVec]; rfl⟩, fun k k' => ex fun z m => by
    rw [← mulVec_mulVec, hM _ z m, hM _ z m, hM _ _ (comp_rt_mem_zc c u _ (ev := .id _) m), _root_.mul_inv_rev, map_mul]; rfl⟩
  refine ⟨⟨h, x, χ, Φ, ρ.toHomUnits, u, fun k y J f => ex fun z m => (hM _ z m).trans ?_⟩⟩
  rw [inv_inv, A k J (fun i => (Subtype.ext (f i).1 : y i = rt c k (x i)) ▸ (f i).2) z m]
theorem _root_.ProPGrothendieck.PowerSeriesLayers.irreducibleOfSpanningImage_of_characteristicOpenBasis (kt : CharacteristicOpenBasis) : IrreducibleOfSpanningImage := by
  intro p _ Y G ⟨E, _, _, _, _, κ, ac, eG⟩ O L c top
  have le := ((kt p Y).2.2 ⊤ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩).2.2.1 O le_top c
  have i1 : In Y.Q ≤ G ⊓ HomologyTrivialAutomorphisms p ⊤ := le_inf (eG ▸ ac.2) inner_le_homologyTrivialAutomorphisms_top
  obtain ⟨a, a1, a2⟩ := (IR.span_top_iff_trace_gram_det_ne_zero (S := toLinAlgEquiv'.toLinearMap '' (Units.val '' (L.im G : Set (GL (Fin (2 * L.h - 2)) (LayerCoefficientField p L.h))))) (Module.finrank_fin_fun _)).1 (by
    rw [← Submodule.map_span, show Submodule.span _ _ = ⊤ from top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 toLinAlgEquiv'.surjective)
  choose k k1 k2 using fun i => show ∃ k : HomologyTrivialAutomorphisms p O, k.1 ∈ G ∧ toLin' (L.ρ k⁻¹).1 = a i from
    let ⟨_, ⟨_, ⟨k, m, e⟩, e'⟩, e''⟩ := a1 i; ⟨k⁻¹, inv_mem (s := G) m, by rw [inv_inv, e, e']; exact e''⟩
  choose J t δ j using fun i j => (layer_property_of_as (IR.foxMatrixStatement_of_foxVector IR.foxVectorStatement_holds) _ inner_le_homologyTrivialAutomorphisms_top le_rfl O _ _ _ c L.uv _ (rt_mem_to c L.uv (k := k i * k j) (le (k i * k j).2))).1
  obtain ⟨ψ, b1, b2, b3⟩ := (layer_property_of_as (IR.gi_of IR.foxVectorStatement_holds (IR.foxMatrixStatement_of_foxVector IR.foxVectorStatement_holds) IR.seriesVanishingAtTorsionPoints_holds) _ i1 inf_le_right O _ _ _ c L.uv).2
    ⟨fun i => rt c (k i), of t, fun i => rt_mem_to c L.uv ⟨k1 i, le (k i).2⟩, fun a b => ⟨_, _, j a b⟩, fun z => a2 (by
      rw [← map_zero (ge p L.h), ← z, RingHom.map_det]
      refine congrArg det (Matrix.ext fun i l => ?_)
      rw [of_apply, ← k2, ← k2, Module.End.mul_eq_comp, ← toLin'_mul, trace_toLin'_eq, ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev]
      exact tr c L _ (j i l))⟩
  exact ⟨ψ, b1, b2, fun W w1 w2 w3 => b3 W w1 w2 fun f ⟨⟨g, ⟨n, m, e⟩, e'⟩, l⟩ => w3 f ⟨⟨g, ⟨n, m.1, e⟩, e'⟩, l⟩⟩
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
