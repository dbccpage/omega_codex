import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FibreSums.InertiaKilled
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Localisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.Main

noncomputable section
namespace ProPGrothendieck.FibreSums
open IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Topology
theorem h2CharacterPointIndependent_of_fibre_sums (et : SurfaceActionWeightCriterion.SecondHomologyCharacter) (o5 : O5) : H2CharacterPointIndependent := by
  rintro p _ Y Z W V hV V' hV' ⟨U, hU⟩
  obtain ⟨l, ⟨fi, ad, co⟩, h1, U', h2⟩ := et p Y Z W
  have v := ((W.plc V).1.1 hV).1
  have v' := ((W.plc V').1.1 hV').1
  have m : ∀ e, W.π e ∈ W.X.PointwiseFixingSubgroup W.S := fun e => W.rng.1 ▸ ⟨e, rfl⟩
  have o0 := lo_O0 p W.X Y.odd W.S l fi W.fin.2.2 ad co
  have z : ∀ᶠ σ in 𝓝 1, la W.S l V' σ = 0 := by
    filter_upwards [o5 p W.X Y.odd W.S l fi W.fin.2.2 ad co V' V v' v, eventually_exists_stabilising_lift v fi]
    rintro σ a ⟨s, s1, s2, rfl⟩
    rw [a, (o0 V v).1 s s1 s2]
    rw [← W.rng.1] at s1
    obtain ⟨e, rfl⟩ := s1
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := U.toSubgroup)) e
    have := h1 _ (hU _ (pow_mem (show e ∈ W.De V from s2) n) hn)
    rw [map_pow, additive_character_pow ad (m e)] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n0.ne')
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 z
  refine ⟨U' ⊓ OpenSubgroup.comap Z.pr Z.con.2.2 ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩, fun e he k => h2 e trivial k.1 ?_⟩
  have : la W.S l V' (Z.pr e) = 0 := hE k.2
  rwa [W.rng.2.2, MonoidHom.comp_apply, (o0 V' v').1 _ (m e) he] at this
theorem fibre_sum_tower_statement_of_weight_criteria (n0 : SurfaceActionWeightCriterion.N0) (n1 : SurfaceActionWeightCriterion.N1) (lo : SurfaceActionWeightCriterion.DecompositionLocalConj) (cw : SurfaceActionWeightCriterion.CurveFibreWeights) (we : SurfaceActionWeightCriterion.WeightsSpreadOverPlaces) (ho : H2CharacterPointIndependent) (kw : SurfaceActionWeightCriterion.SurfaceActionCore) : SurfaceActionLimitTower.OneFibreCurveCriterion :=
  n0 (fun _ _ _ _ _ _ _ _ _ o _ _ _ _ c _ => o → c) fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g ⟨V, hV, o⟩ =>
    have H := SurfaceActionWeightCriterion.we_ns_h2_de_of_n1_lo_cw n1 lo cw p Y Z W K F D π a b c d e f g V hV o
    kw p Y Z W K F D π a b c d e f g (fun V' hV' => ⟨we p Y Z W V hV V' hV' H.1, ho p Y Z W V hV V' hV' (SurfaceActionWeightCriterion.nr_of_forall_mem H.2.2)⟩) ((n1 p Y Z W K F D π a b c d e f g).2.2.1.2 (SurfaceActionWeightCriterion.ns_top_of_ns H.2.1))
theorem weight_criterion_of_h2CharacterPointIndependent (ho : H2CharacterPointIndependent) : SurfaceActionWeightCriterion.CyclotomicHomologyOfDense := fun p _ Y Z W h V' hV' => by
  obtain ⟨t, ht, tt⟩ := SurfaceActionWeightCriterion.exists_mem_transcendental_se W
  obtain ⟨V, hV, o, -⟩ := h t (subset_adjoin _ _ ht) tt 1 one_pos
  exact ho p Y Z W V hV V' hV' (SurfaceActionWeightCriterion.nr_of_forall_mem o)
theorem fibre_sum_tower_consequence (fu : SurfaceActionLimitTower.OneFibreCurveCriterion) : SurfaceActionLimitTower.OneFibreCriterion := by
  intro p _ K Ω Q E _ _ _ _ _ _ F D _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ o
  exact fu p K Ω Q E F D g a b j π h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 o
end ProPGrothendieck.FibreSums
