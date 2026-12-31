import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.SameImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Limits

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
theorem cpt_pt (st : ST) (p : ℕ) [Fact p.Prime] {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C] [IsAlgClosed C]
    (hp : ‖(p : C)‖ = (p : ℝ)⁻¹) (F : Filter C) [F.NeBot] : ∃ (E : Type) (_ : NormedField E) (_ : NormedAlgebra C E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
    (_ : IsAlgClosed E) (ξ : (C → C) → E), ∀ Z ∈ F, IsUltrafilterLimitPoint Z ξ := by
  have le := Ultrafilter.of_le (F ×ˢ (atTop : Filter ℕ))
  obtain ⟨E, _, _, _, _, _, l, c, -⟩ := st p C hp (C × ℕ) (Ultrafilter.of (F ×ˢ atTop)) ⟨Prod.snd, tendsto_snd.mono_left le⟩
  exact ⟨E, _, ‹_›, ‹_›, ‹_›, ‹_›, fun f => l (f ∘ Prod.fst), fun Z m => ⟨_, _, Prod.fst, l, c, (tendsto_fst.mono_left le) m, fun _ => rfl⟩⟩
theorem cpt_same (sm : EquidistantAmalgamEq) (st : ST) : DiscCoverCompactness := by
  intro p _ C _ _ _ _ _ hp S Y 𝒢 d hY H
  by_contra nc
  have hw := ac_small p hp
  have n0 : (generate (compl '' {W | IsClosedDiscsLessOpenDiscs W ∧ W ⊆ Y ∧ ∃ G ∈ 𝒢, W ∩ S ⊆ G}) ⊓ 𝓟 (Y ∩ S)).NeBot := inf_principal_neBot_iff.2 fun V m => by
    obtain ⟨T, l, fi, s⟩ := mem_generate_iff.1 m
    obtain ⟨R, r, fr, rfl⟩ := fi.exists_subset_finite_image_eq l
    by_contra o
    refine nc ⟨fr.toFinset, fun W m => r (fr.mem_toFinset.1 m), fun t m => ?_⟩
    have cl : IsClosed (⋃ W ∈ R, W) := fr.isClosed_biUnion fun W m => (isClopen_of_isClosedDiscsLessOpenDiscs (r m).1).1
    have : Y ∩ S ⊆ ⋃ W ∈ R, W := fun u m => by
      by_contra q
      refine o ⟨u, s ?_, m⟩
      rintro _ ⟨W, w, rfl⟩ v
      exact q (Set.mem_biUnion w v)
    obtain ⟨W, w, v⟩ := Set.mem_iUnion₂.1 (closure_minimal this cl (d.open_subset_closure_inter (isClopen_of_isClosedDiscsLessOpenDiscs hY).2 m))
    exact ⟨W, fr.mem_toFinset.2 w, v⟩
  obtain ⟨U, le⟩ := Ultrafilter.exists_le (generate (compl '' {W | IsClosedDiscsLessOpenDiscs W ∧ W ⊆ Y ∧ ∃ G ∈ 𝒢, W ∩ S ⊆ G}) ⊓ 𝓟 (Y ∩ S))
  have ys : Y ∩ S ∈ U := le (mem_inf_of_right (mem_principal_self _))
  have yU : Y ∈ U := mem_of_superset ys Set.inter_subset_left
  obtain ⟨E, _, _, _, _, _, ξ, hξ⟩ := cpt_pt st p hp (U : Filter C)
  obtain ⟨G, g, hG⟩ := H E ξ (hξ _ ys)
  have n1 : (generate {W | IsClosedDiscsLessOpenDiscs W ∧ W ∈ U} ⊓ 𝓟 ((Y ∩ S) \ G)).NeBot := inf_principal_neBot_iff.2 fun V m => by
    obtain ⟨T, l, fi, s⟩ := mem_generate_iff.1 m
    have c : IsClosedDiscsLessOpenDiscs (Y ∩ ⋂₀ T) ∧ Y ∩ ⋂₀ T ∈ U := by
      clear s
      induction T, fi using Set.Finite.induction_on with
      | empty => simpa using ⟨hY, yU⟩
      | @insert a s _ _ ih =>
        have := ih ((Set.subset_insert _ _).trans l)
        have a' := l (Set.mem_insert a s)
        rw [Set.sInter_insert, Set.inter_left_comm]
        exact ⟨isClosedDiscsLessOpenDiscs_inter a'.1 this.1, inter_mem a'.2 this.2⟩
    by_contra o
    refine (U.compl_mem_iff_notMem).1 (le (mem_inf_of_left (mem_generate_of_mem ⟨_, ⟨c.1, Set.inter_subset_left, G, g, fun t m => ?_⟩, rfl⟩))) c.2
    by_contra q
    exact o ⟨t, s m.1.2, ⟨m.1.1, m.2⟩, q⟩
  obtain ⟨E', _, _, _, _, _, ξ', hξ'⟩ := cpt_pt st p hp (generate {W | IsClosedDiscsLessOpenDiscs W ∧ W ∈ U} ⊓ 𝓟 ((Y ∩ S) \ G))
  have k : ∀ W, IsClosedDiscsLessOpenDiscs W → W ∈ U → IsUltrafilterLimitPoint W ξ' := fun W c m => hξ' W (mem_inf_of_left (mem_generate_of_mem ⟨c, m⟩))
  have bi : IsNormBoundedOn (id : C → C) Y := exists_norm_le_of_isClosedDiscsLessOpenDiscs hY
  have bs : ∀ a : C, IsNormBoundedOn (fun t => id t - a) Y := fun a => isNormBoundedOn_sub bi (isNormBoundedOn_const a Y)
  have nm : ∀ a : C, ‖ξ id - algebraMap C E a‖ = ‖ξ' id - algebraMap C E' a‖ := fun a => by
    rw [← pt_const (hξ Y yU), ← pt_const (k Y hY yU), ← pt_sub (hξ Y yU) bi (isNormBoundedOn_const a Y), ← pt_sub (k Y hY yU) bi (isNormBoundedOn_const a Y)]
    refine le_antisymm (not_lt.1 fun o => ?_) (not_lt.1 fun o => ?_)
    · obtain ⟨c, c1, c2⟩ := norm_between hw (norm_nonneg _) o
      rcases U.mem_or_compl_mem (ball a ‖c‖) with m | m
      · exact c2.not_ge (pt_norm_le (hξ _ m) fun t u => (mem_ball_iff_norm.1 u).le)
      · exact c1.not_ge (pt_le_norm (k _ (isClosedDiscsLessOpenDiscs_diff_ball hY a c) (inter_mem yU m)) (isNormBoundedOn_mono (bs a) Set.sdiff_subset) fun t u => not_lt.1 fun v => u.2 (mem_ball_iff_norm.2 v))
    · obtain ⟨c, c1, c2⟩ := norm_between hw (norm_nonneg _) o
      rcases U.mem_or_compl_mem (closedBall a ‖c‖) with m | m
      · exact c2.not_ge (pt_norm_le (k _ (isClosedDiscsLessOpenDiscs_closedBall a (norm_pos_iff.1 ((norm_nonneg _).trans_lt c1))) m) fun t u => mem_closedBall_iff_norm.1 u)
      · exact c1.not_ge (pt_le_norm (hξ _ (inter_mem yU m)) (isNormBoundedOn_mono (bs a) Set.inter_subset_left) fun t u => (not_le.1 fun v => u.2 (mem_closedBall_iff_norm.2 v)).le)
  obtain ⟨w, w0, w1⟩ := hw
  obtain ⟨F, _, _, _, _, e, f, he, hf, c, q⟩ := sm C E E' _ _ w _ _ w0 w1 (algebraMap_isometry C E) (algebraMap_isometry C E') nm
  letI : NormedAlgebra C F := normedAlgebraOfIsometry₂ (e.comp (algebraMap C E)) (he.comp (algebraMap_isometry C E))
  exact hG F { e with commutes' := fun _ => rfl } (fun u => f (ξ' u)) he
    (pt_map (hξ' _ (mem_inf_of_right (mem_principal_self _))) f hf fun x => (RingHom.congr_fun c x).symm) q.symm
theorem cpt_holds (am : UltrametricFieldAmalgamation) (st : ST) : DiscCoverCompactness := cpt_same (same_of am) st
end ProPGrothendieck.SurfaceActionLimitTower.A
