import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CompactAutomorphismGroup

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
theorem Na_of_Tg {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {A : HyperbolicCurves.Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) : A.CurveMapAuxCondition := by
  obtain ⟨h, x, sx⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  obtain ⟨a, -, b⟩ := characterDiscOfFreeGroup_holds p Y S ⊤ h x sx fun _ _ _ => Iff.rfl
  have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 (sx.2.elim fun _ z => z.2.1)
  obtain ⟨i, k, n⟩ := exists_pair_ne (Fin h)
  obtain ⟨ψ, e⟩ := (a (Sum.elim (fun _ => 1 + p) 1)).1 (by rintro (j | j) <;> simp [padicComplex_norm_prime₄, inv_lt_one_iff₀, hp.out.one_lt])
  obtain ⟨c, z, f, -⟩ := (b ψ.1 (Pi.single (.inl k) 1) ψ.2.1).2 (by simp [e, sy])
  obtain ⟨s, s1, s2⟩ := (galoisActionAndLayers_holds p X Y.odd _ A tg).1 (x (.inl i))
  obtain ⟨t, t1, t2⟩ := (galoisActionAndLayers_holds p X Y.odd _ A tg).1 (x (.inl k))
  refine ⟨s, s1, t, t1, fun o => ?_⟩
  have := congrArg c o
  rw [s2, t2, (z.2.2.2 _ trivial _ trivial).2, (z.2.2.2 _ trivial _ trivial).2, show c (x _) = _ from congrFun f (.inl i), show c (x _) = _ from congrFun f (.inl k), show ψ.1 (x _) = _ from congrFun e (.inl i)] at this
  simp [n, hp.out.ne_zero] at this
theorem bigLayersCofinal_holds : BigLayersCofinal := by
  intro p _ X Y S A tg nc n B T U sn io fT
  have hp := Y.odd
  have na := Na_of_Tg S tg
  have ga := galoisActionAndLayers_holds p X hp _ A tg
  have sy := fun O : OpenSubgroup Y.Q => (systemsCocyclesSecondHomology_holds p Y O).1 O.isOpen
  obtain ⟨_, x₀, sx₀⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  have c₀ : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := fun _ _ _ => Iff.rfl
  obtain ⟨⟨_, _, _, l⟩, -⟩ := exists_dualBasis_and_character_sub_one_bound characterDiscOfFreeGroup_holds Y S sx₀ c₀
  obtain ⟨V, hV⟩ := exists_openSubgroup_trivialOnFrattini l isOpen_univ c₀
  obtain ⟨R, r1, r2⟩ := subnormal_comap_res_comp X n B sn
  obtain ⟨T', E, _, _, _, _, _, ι, κ, fT', rg, h, c, c', ev⟩ := ge_ex tg (nearOne_inter (nearOne_inter r1 (ga.2.2.1 V).1) (R' := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, fT, fun _ => id⟩)
  have nr : ∀ P : E → Prop, (∀ᶠ g in 𝓝 1, P g) → HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∃ g, ι g = s ∧ P g := fun P a => nearOne_mono (nearOne_inter ((ev P).1 a) (R' := (· ∈ X.PointwiseFixingSubgroup T')) ⟨T', fT', fun _ => id⟩)
    fun s b => (rg.ge b.2).imp fun g e => ⟨e, b.1 g e⟩
  have ea : IsContinuousPairAction A A κ κ := ⟨c, c, fun g => (h g).1.1.2.elim fun μ a => ga.2.1 _ _ _ a.1 (h g).2 ▸ hV μ a.1.1 a.2,
    fun W => nearOne_mono (nr _ (W.isOpen.mem_nhds W.one_mem)) (by rintro _ ⟨g, rfl, a⟩; exact ⟨g, a, (h g).2, (h g).2⟩)⟩
  have sb := r2 E ι c' fun g => (h g).1.1.1
  generalize hN : B.comap (X.res.comp ι) = N at sb
  have inf : MulAut.conj.range.relIndex (N.map κ) = 0 := by
    by_contra o
    rw [← Subgroup.relIndex_comap] at o
    have : ((MulAut.conj.range.comap κ).subgroupOf N).FiniteIndex := ⟨o⟩
    have cl : IsClosed (MulAut.conj.range.comap κ : Set E) := by
      convert isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun u => isClosed_eq (f := fun z : E × Y.Q => z.2 * u * z.2⁻¹) (by fun_prop) (c.comp (continuous_fst.prodMk (continuous_const (y := u))))) using 1
      ext g
      simp [MulEquiv.ext_iff]
    obtain ⟨W, w, e⟩ := isOpen_induced_iff.1 (((MulAut.conj.range.comap κ).subgroupOf N).isOpen_of_isClosed_of_finiteIndex (cl.preimage continuous_subtype_val))
    obtain ⟨Z, z, a⟩ := nr (· ∈ W) (w.mem_nhds ((Set.ext_iff.1 e 1).2 (one_mem _)))
    obtain ⟨μ, ⟨s, b, d, f⟩, k⟩ := io Z z
    obtain ⟨g, rfl, m⟩ := a s b
    exact k (ga.2.1 _ _ _ (h g).2 f ▸ (Set.ext_iff.1 e ⟨g, hN.le d⟩).1 m)
  obtain ⟨K, gz⟩ := fourZerosIndependent_holds p X Y S A tg nc
  have ky : ∀ O : OpenSubgroup Y.Q, O ≤ K → SubgroupLayerCondition O.toSubgroup → CurveLayerCondition A O.toSubgroup := fun O le ch =>
    let ⟨h, x, sx⟩ := sy O
    formInjectivity_statement_holds p X hp _ A ⟨O, ⟨fun u m g => (ch (MulAut.conj g) ((continuous_const.mul continuous_id).mul continuous_const) u).2 m⟩⟩ tg (gz O le h x sx ch)
  by_cases H : ∀ U : OpenSubgroup Y.Q, ∃ O : OpenSubgroup Y.Q, O ≤ U ∧ SubgroupLayerCondition O.toSubgroup ∧
      ∀ n ∈ N, ∀ A' : HyperbolicCurves.Cu X Y.Q, A'.IsComposedWith A (κ n) → HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O.toSubgroup => A.HaveEqualCocycleKernels O.toSubgroup A' ζ.1
  · refine (automorphismSubgroupStatement_holds p X hp _ A tg na _ ?_ inf).elim
    rintro _ ⟨n, hn, rfl⟩
    have ct := (ea.2.2.1 n).1
    refine ⟨ct, fun A' c => mapOfPreservedKernels_holds p X hp _ A _ A A' (κ n).toMonoidHom tg tg c ct ?_ (exists_deeper_layer_rank_one_kernel_le S characterDiscOfFreeGroup_holds qc_holds kernelValuesFinrank_holds proSigmaSurfaceGroups_holds₂ tg na nc fun U => ?_)⟩
    · obtain ⟨s, hs, s', hs', ne⟩ := na
      refine ⟨s, c.2.2.1 ▸ hs, s', c.2.2.1 ▸ hs', fun e => ne ((κ n).injective ?_)⟩
      rw [c.2.2.2] at e
      rw [map_mul, map_mul]
      exact e
    · obtain ⟨O, le, ch, u⟩ := H U
      exact ⟨O, le, ch, u n hn A' c⟩
  obtain ⟨U₀, H⟩ := not_forall.1 H
  obtain ⟨O, le, ch, b⟩ := j_eq4 j_p4 p X Y S A tg nc (U ⊓ U₀ ⊓ K)
  refine ⟨O, fun u hu => (le hu).1.1, ch, fun d x r i e sx en => by_contra fun o => (qc_holds p Y S O d x sx ch).2.1 (holdsOffThinTorsionSet_mono ((hasBigImageAt_or_preserves_kernels bigImageOnGoodLayers_holds (bigImageClosedSubgroup_of_bigImageGeneric normalSubgroupsOfBigGroup_holds bigImageGeneric_holds) (HyperbolicCurves.pairActionStatement_of_intertwiners normalSubgroupsOfBigGroup_holds (pl_of normalSubgroupsOfBigGroup_holds))
    p Y S O d x sx ch X A tg nc _ E A κ κ N tg ea sb (ky O (fun u hu => (le hu).2) ch) b r i e en).resolve_right fun h => H ⟨O, fun u hu => (le hu).1.2, ch, h⟩) fun ζ t z => o ⟨ζ, t, z.1, hasMaximalConjugationSpan_of_subset (Set.image_mono ?_) z.2⟩)⟩
  rintro _ ⟨⟨g, m, rfl⟩, v⟩
  exact ⟨⟨ι g, (h g).1.2, hN.ge m, (h g).2⟩, v⟩
end ProPGrothendieck.CurvesOverTowers
