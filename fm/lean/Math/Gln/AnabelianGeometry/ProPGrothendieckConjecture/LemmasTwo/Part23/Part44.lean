import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.CharacteristicLevelsCofinal

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem wp_holds : WeightAverages := by
  intro p _ Q E _ _ _ _ _ _ j κ r ⟨_, _, jc, ji, _, _, _, hj, _⟩ H O f fc
  classical
  obtain ⟨N, le, nn, no, wl⟩ := H O
  have := N.quotient_finite_of_isOpen no
  have := Subgroup.finiteIndex_of_finite_quotient (H := N)
  obtain ⟨ι, _, _, q, σ, hq, -, hσ⟩ := HyperbolicCurves.exists_transversal_perm_action O.toSubgroup N inferInstance
  let T : (Q → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p] := ∑ i, LinearMap.funLeft _ _ fun u : O => (q i)⁻¹ * u.1 ^ N.index * q i
  have hT : ∀ ψ u, T ψ u = ∑ i, ψ ((q i)⁻¹ * u.1 ^ N.index * q i) := fun ψ u => by simp [T]
  let G : Q → ℂ_[p] := fun u => if m : u ∈ O then (f ⟨u, m⟩).toAdd else 0
  have ga : ∀ u ∈ O.toSubgroup, ∀ v ∈ O.toSubgroup, G (u * v) = G u + G v := fun u (m : u ∈ O) v (k : v ∈ O) => by
    simp only [G, dif_pos m, dif_pos k, dif_pos (mul_mem m k)]
    exact congrArg Multiplicative.toAdd (f.map_mul ⟨u, m⟩ ⟨v, k⟩)
  have gc : ContinuousOn G O := continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp fc).congr fun u => (show G u.1 = _ from dif_pos u.2).symm)
  have cl : IsClopen (N : Set Q) := ⟨N.isClosed_of_isOpen no, no⟩
  have k := wl ((N : Set Q).indicator G) ⟨continuous_if (by simp [cl.frontier_eq]) (by simpa [cl.1.closure_eq] using gc.mono le) continuousOn_const, fun u m => Set.indicator_of_notMem m _,
    fun u m v o => by rw [Set.indicator_of_mem m, Set.indicator_of_mem o, Set.indicator_of_mem (mul_mem m o : u * v ∈ N), ga _ (le m) _ (le o)]⟩ fun _ m => m.elim
  have e : T ((N : Set Q).indicator G) = ((Fintype.card ι : ℂ_[p]) * N.index) • fun u => (f u).toAdd := funext fun u => by
    rw [hT, Finset.sum_congr rfl fun i _ => (Set.indicator_of_mem (nn.conj_mem' _ (N.pow_index_mem u.1) (q i)) G).trans ((MarkedSurfaceGroups.additive_map_conj_of_mem ga (pow_mem u.2 _) (hq i)).trans (MarkedSurfaceGroups.additive_map_pow_of_mem ga u.2 _))]
    simp [G, mul_assoc]
  rw [← Submodule.smul_mem_iff _ (show (Fintype.card ι : ℂ_[p]) * N.index ≠ 0 from mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 N.index_ne_zero_of_finite)), ← e, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ k
  rintro ψ ⟨-, m, m1, h, ev⟩
  obtain ⟨c, z, hc⟩ := HyperbolicCurves.exists_cocycle_twisted_transfer (p := p) ⟨⟨N, no⟩, nn⟩ (HyperbolicCurves.d1_zero _) (fun u o => ⟨le o, rfl⟩) hq hσ (l := ψ) ⟨continuousOn_const, h.1.continuousOn, rfl, fun u o v o' => ⟨by simp, by simpa using h.2.2 u o v o'⟩⟩
  have ca : ∀ u ∈ O.toSubgroup, ∀ v ∈ O.toSubgroup, c (u * v) = c u + c v := fun u o v o' => by simpa using (z.2.2.2 u o v o').2
  have tc : ∀ u, T ψ u = N.index * c u := fun u => by rw [hT, ← MarkedSurfaceGroups.additive_map_pow_of_mem ca u.2, hc _ (N.pow_index_mem u.1)]; simp
  have nr : ∀ y, ∀ᶠ e in 𝓝 (1 : E), y⁻¹ * κ e y ∈ N := fun y => by
    have : Continuous fun e => κ e y := (jc.isClosedEmbedding ji).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hj]; fun_prop)
    exact (continuous_const.mul this).continuousAt.preimage_mem_nhds (no.mem_nhds (by simp))
  refine Submodule.subset_span ⟨by rw [funext tc]; exact continuous_const.mul z.2.1.restrict, fun u v => by rw [tc, tc, tc, ← mul_add]; exact congrArg _ (ca _ u.2 _ v.2), m, m1,
    (ev.and (eventually_all.2 fun i => nr (q i))).mono fun e ⟨a, b⟩ _ u v o => ?_⟩
  rw [hT, hT, padicAbsGalois_smul_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ((MarkedSurfaceGroups.additive_map_conj_of_mem h.2.2 (nn.conj_mem' _ (N.pow_index_mem v.1) (q i)) (b i)).symm.trans (congrArg ψ ?_)).trans (a _)
  rw [map_mul, map_mul, map_inv, map_pow, show κ e u = v from o.symm]
  group
end ProPGrothendieck.MotivicMarkedExtensions.W
