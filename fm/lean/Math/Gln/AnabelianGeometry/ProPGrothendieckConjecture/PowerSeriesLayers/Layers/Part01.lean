import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.Part03

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} {G : Subgroup (MulAut Y.Q)}
theorem exists_homologyTrivial_eq_restrict (c : IsOpenCharacteristicSubgroup O) (u : IsUniversalSurfaceCharacter x χ) (g : G ≤ ContinuousMulAut Y) {k} (m : k ∈ HomologyTrivialStabilizer₂ p (cs G) O) : ∃ k' : HomologyTrivialAutomorphisms p O, k'.1 ∈ G ∧ k = rt c k' := by
  obtain ⟨⟨_, ⟨n, m, rfl⟩, e⟩, t⟩ := m
  refine ⟨⟨n, mem_homologyTrivialAutomorphisms_iff.2 ⟨g m, fun l o => funext fun y => ?_⟩⟩, m, funext fun y => Subtype.ext (e y)⟩
  by_cases w : y ∈ O
  · exact (congrArg l (e ⟨y, w⟩).symm).trans ((character_eq_iff_forall_hom_eq c u _ _).2.1 ((character_eq_iff_forall_hom_eq c u _ _).1.2 fun l k => t l k _) l o)
  · rw [o.2.1 y w]; exact (hom_comp_continuousMulAut c ⟨n, g m⟩ o).2.1 y w
theorem ir_inf_tg_top (c : IsOpenCharacteristicSubgroup O) (g : G ≤ ContinuousMulAut Y) (i : ActsIrreduciblyOnLayer p (cs G) O) : ActsIrreduciblyOnLayer p (cs (G ⊓ HomologyTrivialAutomorphisms p ⊤)) O := by
  obtain ⟨h, x, χ, u⟩ := layer_property_of_as IR.universalStatement_holds _ le_rfl inner_le_homologyTrivialAutomorphisms_top O c.1
  refine i.imp fun ψ i => ⟨i.1, i.2.1, fun W a b s => i.2.2 W a b fun k m => ?_⟩
  obtain ⟨k, m', rfl⟩ := exists_homologyTrivial_eq_restrict c u g m
  exact s _ (rt_mem_to c u ⟨m', homologyTrivialAutomorphisms_mono characteristicOpen_top le_top c k.2⟩)
theorem layer_property_of_ac {T} (H : IR.ForallCompactLayerPair T) (g : IsClosedOuterAutomorphismGroup G) (c : IsOpenCharacteristicSubgroup O) {U} (cu : IsOpenCharacteristicSubgroup U) (le : U ≤ O) (u : IsUniversalSurfaceCharacter x χ) (i : ActsIrreduciblyOnLayer p (cs G) O) : T p Y.Q (G ⊓ HomologyTrivialAutomorphisms p ⊤) (G ⊓ HomologyTrivialAutomorphisms p U) O U h x χ := by
  have i1 := le_inf (inner_le_and_le_continuousMulAut g).1 inner_le_homologyTrivialAutomorphisms_top
  obtain ⟨E, _, _, _, _, κ, a, e⟩ := (((characteristicOpenBasis_holds p Y).2.2 ⊤ characteristicOpen_top).2.2.2 G g).2.2
  rw [sup_eq_left.2 i1] at e
  exact layer_property_of_as H _ i1 inf_le_right E κ _ O U h x χ a.1 e c cu le u (fun k => ⟨fun m => ⟨⟨m.1, homologyTrivialAutomorphisms_mono characteristicOpen_top le_top cu m.2⟩, (mem_homologyTrivialAutomorphisms_iff.1 m.2).2⟩, fun m => ⟨m.1.1, mem_homologyTrivialAutomorphisms_iff.2 ⟨(inner_le_and_le_continuousMulAut g).2 m.1.1, m.2⟩⟩⟩) (ir_inf_tg_top c (inner_le_and_le_continuousMulAut g).2 i)
theorem sc_up (c : IsOpenCharacteristicSubgroup O) (u : IsUniversalSurfaceCharacter x χ) {U} (cu : IsOpenCharacteristicSubgroup U) (le : U ≤ O) (k : HomologyTrivialAutomorphisms p O) (s : IsScalarOnTwistedCohomology p U k.1) : IsScalarOnTwistedCohomology p O k.1 := fun ψ cψ => by
  obtain ⟨t, ht⟩ := s (ψ.comp (Subgroup.inclusion le)) (cψ.comp (continuous_inclusion le))
  obtain ⟨e, -, rfl⟩ := (fx c u).2.2.1 ψ cψ
  refine ⟨t, fun z m y y' e1 e2 => ?_⟩
  obtain rfl : y' = rt c k y := Subtype.ext e1
  have pw : ∀ z ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ), ∀ n : ℕ, z (y ^ (n + 1)) = (n + 1) * z y := fun z m n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', (IR.mem_Zc_iff_continuous_cocycle.1 m).2, e2, ih]; push_cast; ring
  obtain ⟨n, n0, w⟩ := power_mem_aux cu.1 y.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
  have : z (rt c k (y ^ (n + 1))) = t * z (y ^ (n + 1)) := ht (z ∘ Subgroup.inclusion le) (IR.mem_Zc_iff_continuous_cocycle.2 ⟨(IR.mem_Zc_iff_continuous_cocycle.1 m).1.comp (continuous_inclusion le), fun a b => (IR.mem_Zc_iff_continuous_cocycle.1 m).2 (Subgroup.inclusion le a) (Subgroup.inclusion le b)⟩)
    ⟨_, w⟩ ⟨_, cu.2 _ (mem_homologyTrivialAutomorphisms_iff.1 k.2).1 _ w⟩ rfl ((map_pow (e.toMonoidHom.comp χ) y (n + 1)).trans (by rw [e2, one_pow]))
  rw [pw z m, show z (rt c k _) = _ from pw _ (comp_rt_mem_zc c u k m) n, mul_left_comm] at this
  exact mul_left_cancel₀ (Nat.cast_add_one_ne_zero n) this
theorem _root_.ProPGrothendieck.PowerSeriesLayers.dn_of (le : LayerMatrixDataExists) (r1 : IR.R1) : NonscalarBelowIrreducibleLayer := by
  intro p _ Y G g O U c cu l i s
  obtain ⟨L⟩ := le p Y O c
  obtain ⟨k, t, k1, k2, n⟩ := (layer_property_of_ac r1 g c cu l L.uv i).1
  choose k k3 e using fun i => exists_homologyTrivial_eq_restrict c L.uv (inf_le_left.trans (inner_le_and_le_continuousMulAut g).2) (k1 i)
  choose a ha using fun i => squareMatrixCondition_of_isScalarOnTwistedCohomology c L _ (sc_up c L.uv cu l (k i) (s _ (k3 i)))
  have : Nontrivial (Fin ((2 * L.h - 2) ^ 2)) := Fin.nontrivial_iff_two_le.2 (by have := L.Φ.int.2.2.1; nlinarith)
  refine n (gi ?_)
  rw [RingHom.map_det, map_zero, ← det_vecMulVec a fun j => a j * (1 : Matrix (Fin (2 * L.h - 2)) _ _).trace]
  refine congrArg det (Matrix.ext fun i j => ?_)
  obtain ⟨J, δ, w⟩ := k2 i j
  rw [e, e] at w
  refine (tr c L (k i * k j) w).symm.trans ?_
  rw [_root_.mul_inv_rev, map_mul, Units.val_mul, ha, ha, mul_smul_comm, mul_one, trace_smul, trace_smul]
  rfl
theorem exists_not_squareMatrixCondition_of_span_eq_top {K : Type} [Field K] {r : ℕ} (l : 2 ≤ r) {N : Subgroup (GL (Fin r) K)} (t : sp N = ⊤) : ∃ n ∈ N, ¬ SquareMatrixCondition n.1 := by
  by_contra o
  push Not at o
  obtain ⟨s, e⟩ := Submodule.mem_span_singleton.1 ((Submodule.span_le (p := .span K {1})).2 (by rintro _ ⟨n, m, rfl⟩; exact Submodule.mem_span_singleton.2 ((o n m).imp fun _ => Eq.symm))
    (Submodule.eq_top_iff'.1 t (single ⟨0, by omega⟩ ⟨1, l⟩ 1)))
  simpa [one_apply, Fin.ext_iff] using congrFun₂ e ⟨0, by omega⟩ ⟨1, l⟩
theorem exists_not_squareMatrixCondition_iff (c : IsOpenCharacteristicSubgroup O) (L : LayerMatrixData p O) : (∃ n ∈ L.im G, ¬ SquareMatrixCondition n.1) ↔ ¬ HomologyTrivialActsByScalars p G O := by
  refine ⟨?_, fun n => ?_⟩
  · rintro ⟨_, ⟨k, m, rfl⟩, n⟩ s
    exact n ((layerMatrixScalarCriterion_holds p Y O L c k).2.1.2 (s _ ⟨m, k.2⟩))
  · obtain ⟨k, m, n⟩ : ∃ k ∈ G ⊓ HomologyTrivialAutomorphisms p O, ¬ IsScalarOnTwistedCohomology p O k := by simpa only [HomologyTrivialActsByScalars, not_forall, exists_prop] using n
    exact ⟨_, ⟨⟨k, m.2⟩, m.1, rfl⟩, mt (layerMatrixScalarCriterion_holds p Y O L c _).2.1.1 n⟩
theorem small_sub_one_of_mem_image (c : IsOpenCharacteristicSubgroup O) (L : LayerMatrixData p O) : ∀ n ∈ L.im G, MatrixEntryCondition L.Φ.R (n.1 - 1) := by rintro _ ⟨k, -, rfl⟩; exact small_layer_rep_sub_one c L k
theorem _root_.ProPGrothendieck.PowerSeriesLayers.d1_of (pw : FirstLayerStatement) (ds : LayerDescentStatement) (si : IrreducibleOfSpanningImage) : D1 := by
  intro p _ Y G g O c ⟨L, s⟩
  have f := L.Φ.int.2.2
  have t := (ds _ _ _ _ f _ ⊥ s).1
  have k : ∀ N, (∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) → HomologyTrivialActsByScalars p N O ∨ HasBigLayerImage p N O := fun N h => or_iff_not_imp_left.2 fun n => ⟨L, (ds _ _ _ _ f _ _ s).2 (small_sub_one_of_mem_image c L) ((exists_not_squareMatrixCondition_iff c L).2 n) (by
    rintro _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩
    exact ⟨a * b * a⁻¹, h _ u _ v, by simp only [map_mul, map_inv]⟩)⟩
  refine ⟨si p Y G g O L c t, fun U cu => (k (G ⊓ InnerModuloSubgroup U) fun a u b v => ⟨G.mul_mem (G.mul_mem u v.1) (G.inv_mem u), conj_mem_autNhd cu ((inner_le_and_le_continuousMulAut g).2 u) v.2⟩).resolve_left ((exists_not_squareMatrixCondition_iff c L).1 ?_), k⟩
  obtain ⟨_, ⟨a, m, rfl⟩, n⟩ := exists_not_squareMatrixCondition_of_span_eq_top f.1 t
  obtain ⟨j, j0, -, w⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (((characteristicOpenBasis_holds p Y).2.2 U cu).2.2.2 G g).2.1 (show a.1 ∈ G from m)
  exact ⟨_, ⟨a ^ j, w.1, rfl⟩, fun z => n (pw _ _ _ _ f _ j j0.ne' (small_layer_rep_sub_one c L a) (by rwa [map_pow, Units.val_pow_eq_pow_val] at z))⟩
theorem compact_range_of_continuousActionWithInner {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Y.Q} (a : IsContinuousActionWithInner κ) : IsClosedOuterAutomorphismGroup κ.range := ⟨E, _, _, ‹_›, ‹_›, κ, a, rfl⟩
theorem _root_.ProPGrothendieck.PowerSeriesLayers.b1_of (ba : BaseCaseMatrixStatement) (pj : ProjectorStatement) (le : LayerMatrixDataExists) (sl : SL) (nd : LayerSpanOfComplements) : B1 := by
  intro p _ Y E _ _ _ _ _ _ κ a ⟨⟨e, w⟩, se, _⟩ O c
  obtain ⟨L⟩ := le p Y O c
  have g := (inner_le_and_le_continuousMulAut (compact_range_of_continuousActionWithInner a)).2
  obtain ⟨m, γ, γ', J, J', S, s1, s2, s3, s4⟩ := sl p Y O L (κ e) c (g ⟨e, rfl⟩) w
  have me : κ e ^ m ∈ κ.range := κ.range.zpow_mem ⟨e, rfl⟩ m
  refine or_iff_not_imp_left.2 fun n => ⟨L, ba _ _ _ _ L.Φ.int.2.2 _ γ' S ?_ ((exists_not_squareMatrixCondition_iff c L).2 n) (nd p Y _ (compact_range_of_continuousActionWithInner a) O L c fun U cu => κ.range_eq_map ▸ se ⊤ U cu) (pj p _ Y.odd L.uv.2.1.1 L.Φ γ γ' J J' S s1 s2 s3)⟩
  rintro _ ⟨k, u, rfl⟩
  exact ⟨small_layer_rep_sub_one c L k, _, ⟨⟨_, conj_mem_homologyTrivialAutomorphisms c (g me) k.2⟩, mul_mem (s := κ.range) (mul_mem me u) (inv_mem me), rfl⟩, s4 k _ rfl⟩
theorem big_of (dn : NonscalarBelowIrreducibleLayer) (d1 : D1) (g : IsClosedOuterAutomorphismGroup G) {U} (H : ∀ O ≤ U, IsOpenCharacteristicSubgroup O → HomologyTrivialActsByScalars p G O ∨ HasBigLayerImage p G O) (n : ¬ ∀ O ≤ U, IsOpenCharacteristicSubgroup O → HomologyTrivialActsByScalars p G O) : Big p G := by
  push Not at n
  obtain ⟨O, l, c, n⟩ := n
  exact ⟨O, c, fun O' l' c' => (H O' (l'.trans l) c').resolve_left (dn p Y G g O O' c c' l' (d1 p Y G g O c ((H O l c).resolve_left n)).1)⟩
theorem _root_.ProPGrothendieck.PowerSeriesLayers.bigImage_of_layer_hypotheses (b1 : B1) (dn : NonscalarBelowIrreducibleLayer) (sc : FiniteOrderScalarsAreInner) (fo : HomologyTrivialOnAbelianLayer) (ce : HomologyTrivialNotInner) (d1 : D1) : GB := fun p _ Y E _ _ _ _ _ _ κ a x =>
  big_of dn d1 (compact_range_of_continuousActionWithInner a) (U := ⊤) (fun O _ => b1 p Y E κ a x O) fun s => ce p Y E κ a x ⊤ characteristicOpen_top (sc p Y _ (compact_range_of_continuousActionWithInner a) ⊤ characteristicOpen_top fun O l c =>
    ⟨s O l c, fun k m O' l' c' w => fo p Y E κ a x.1 x.2.2.1 O O' c c' l' w k m (s O l c k m)⟩)
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
