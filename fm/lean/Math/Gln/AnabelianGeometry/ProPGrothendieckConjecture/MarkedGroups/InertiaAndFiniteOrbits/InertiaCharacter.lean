import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.InertiaCharacterFrame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.ClassModulo

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceActionLimitTower.M AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.NodalSurfaceGroup
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem hi_z (Z : Ac Y) : ∃ χ : Z.E →* ℤ_[p]ˣ, Continuous χ ∧ ∀ e (u : ℤ_[p]ˣ), ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (Z.κ e) u ↔ χ e = u := by
  have hS := isProPSurfaceGroup_surfaceSystem_top Y.sf
  choose z hz using fun e => CharacterOnH2FromWeights.SecondHomologyWeight.wt_by p hS (Z.κ e)
  have hm (l) (hl : IsHom p ⊤ l) (e) : IsHom p ⊤ fun q => l (Z.κ e q) :=
    ⟨((continuousOn_univ.1 hl.1).comp (continuous_kappa₂ e)).continuousOn, fun x _ y _ => by beta_reduce; rw [map_mul]; exact hl.2 _ trivial _ trivial⟩
  have z1 : z 1 = 1 := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hz 1) fun l l' _ _ => by simp
  have zm (e f) : z (e * f) = z e * z f := CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hz _) fun l l' a b => by
    have := hz f _ _ (hm l a e) (hm l' b e)
    rw [hz e l l' a b] at this
    simp only [map_mul, MulAut.mul_apply]
    rw [this]; ring
  have kc (q) : Continuous fun e => Z.κ e q := by
    rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isEmbedding.continuous_iff]
    have : (Z.j ∘ fun e => Z.κ e q) = fun e => e * Z.j q * e⁻¹ := funext fun e => (Z.inn e q).1
    rw [this]; fun_prop
  have zc : Continuous z := by
    obtain ⟨l, m, a, b, o⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
    have : z = fun e => SecondMomentModules.om p (tp Y.a) (tp Y.b) (fun q => l (Z.κ e q)) fun q => m (Z.κ e q) := funext fun e => by rw [hz e l m a b, o, mul_one]
    rw [this]
    have a1 (q) := (continuousOn_univ.1 a.1).comp (kc q)
    have b1 (q) := (continuousOn_univ.1 b.1).comp (kc q)
    exact continuous_finsetSum _ fun i _ => ((a1 _).mul (b1 _)).sub ((a1 _).mul (b1 _))
  exact ⟨MonoidHom.toHomUnits ⟨⟨z, z1⟩, zm⟩, Units.continuous_iff.2 ⟨zc, by simp only [← map_inv]; exact zc.comp continuous_inv⟩, fun e u =>
    ⟨fun h => Units.ext (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hS (hz e) h), fun h => h ▸ hz e⟩⟩
variable {Z : Ac Y} (W : HigherBaseExtension Z)
theorem noFiniteOrbit_and_weights_decomposition (oq : Z.HasOpenImage₂) {x} (hx : Z.HoldsNearOne (W.De x) fun e => Z.pr e ∈ padicInertiaSubgroup p → Z.H2 e) : SurfaceActionLimitTower.HasNoFiniteCyclicOrbit Z.j ∧ Z.HasWeightsZeroOne₂ (W.De x) := by
  obtain ⟨r, hr, P⟩ := basePointGroupData_of_lineField pts_holds₂ decompositionGroupConj_holds (lineField_of_rationalPointProperties pts_holds₂) (m_lineChainsDenseConjugates pts_holds₂ spr_holds₂) p Y Z W (one_le_dimension W oq) x
  obtain ⟨χ, cχ, hχ⟩ := hi_z Z
  obtain ⟨V, hV⟩ := hx
  have lo := (decompositionGroupConj_holds p Y Z W x).1.2.1
  replace hr : ∀ e, r (W.π e) = Z.pr e := DFunLike.congr_fun hr
  obtain ⟨N, hN⟩ := oq
  obtain ⟨cj, ij, -⟩ := Z.con
  obtain ⟨cπ, sπ, kπ⟩ := W.con
  have i1 := fun e q => (Z.inn e q).1
  have ck : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, i1]; fun_prop)
  have hP : ProP p Y.Q := fun U o _ => Y.pro ⟨U, o⟩
  have i2 := kappa_j_eq_conj Z
  have o := isOpen_trivialModPSubgroup hP Y.sf ck
  have : CompactSpace (trivialModPSubgroup p Z.κ) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  have pd : (p : ℤ_[p]) ∣ p ^ (N + 1) := dvd_pow_self _ N.succ_ne_zero
  obtain ⟨A1, A2⟩ := weights_and_no_finite_orbit_of_inertia (E := trivialModPSubgroup p Z.κ) (j := Z.j.codRestrict _ fun q l _ y => by simp [i2]) (κ := Z.κ.comp (Subgroup.subtype _)) (π := W.π.comp (Subgroup.subtype _))
    layerCohomology_holds (senEigenvectors_of_senTheoryOnInertia SurfaceGroupOuterActions.se_holds₂) SurfaceGroupOuterActions.se_holds₂ SurfaceGroupOuterActions.metabelian_and_weightsZeroOne_and_noFixedCyclicClass.2.1 SurfaceGroupOuterActions.metabelian_and_weightsZeroOne_and_noFixedCyclicClass.2.2 Y.odd hP Y.sf (isBasePointData_inf_open P (V.toSubgroup.map W.π) (isOpenMap_of_surjective_continuous sπ cπ _ V.isOpen)) (cj.subtype_mk _) (ck.comp (continuous_subtype_val.prodMap continuous_id)) (cπ.comp continuous_subtype_val)
    ((isOpenMap_of_surjective_continuous sπ cπ).comp o.isOpenMap_subtype_val) (fun e q => Subtype.ext (i1 e q)) i2 (fun q => kπ.ge ⟨q, rfl⟩) (by
      rintro e ⟨y, u⟩
      have v : Z.pr e.1 = 1 := AlgEquiv.ext fun c => by simpa using u (algebraMap _ _ c) (algebraMap _ _ (Z.pr e.1 c)) (W.pr e.1 c).symm
      obtain ⟨q, z⟩ := W.unr y e.1 ((W.de y e.1).2 (by rw [v]; exact u)) v
      exact ⟨q, z.trans (i2 q).symm⟩) (χ.comp (Subgroup.subtype _)) (cχ.comp continuous_subtype_val)
    (fun e h => (hχ e.1 1).1 (by rw [show Z.κ e.1 = 1 from h]; exact fun l l' _ _ => by simp)) (fun q => (hχ (Z.j q) 1).1 (by
      have := h2_j_mul q (1 : Z.E) (fun l l' _ _ => by simp)
      simpa [Ac.H2, (Z.inn 1 q).2] using this)) (by
      rintro ⟨e, he⟩ ⟨⟨d, m, u⟩, f, n, v⟩ h
      change W.π _ = W.π e at u v
      change r (W.π e) ∈ _ at h
      obtain ⟨q, z⟩ := kπ.le (show e * f⁻¹ ∈ W.π.ker by simp [v])
      have : f ∈ W.De x := by simpa using mul_mem (lo (kπ.le (show f * d⁻¹ ∈ W.π.ker by simp [u, v]))) m
      have := h2_j_mul q f (hV f this n (by rwa [← hr, v]))
      rw [z, inv_mul_cancel_right] at this
      exact ((hχ e _).1 this).trans (by rw [← hr]; rfl)) (fun e => (h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 ((hχ e.1 _).2 rfl)) (fun e => e.2) (N + 1) fun u v x y => by
      obtain ⟨e, e1, e3⟩ := hN u v (fun l m => x _ _ l.2 m.2) fun l i => (y _ l.2 i).imp (pow_dvd_pow _ N.le_succ).trans (pow_dvd_pow _ N.le_succ).trans
      refine ⟨⟨e, mem_trivialModPSubgroup_of_generators hP Y.sf ck fun l k i => ?_⟩, ⟨(hr e).trans e1, (hχ e 1).1 ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).2 fun l m c d => by
        rw [← x l m c d]; simp [om, (e3 ⟨l, c⟩ _).1, (e3 ⟨l, c⟩ _).2, (e3 ⟨m, d⟩ _).1, (e3 ⟨m, d⟩ _).2])⟩, fun l k => e3 ⟨l, k⟩⟩
      rcases i with i | i
      · rw [Sum.elim_inl, map_div, (e3 ⟨l, k⟩ i).1, ← map_div]; exact pd.trans (y l k i).1
      · rw [Sum.elim_inr, map_div, (e3 ⟨l, k⟩ i).2, ← map_div]; exact pd.trans (y l k i).2
  refine ⟨fun x n U => ?_, we_of_cyclotomic_weights_le_one _ fun O f cf => Submodule.span_mono ?_ (A1 O f cf)⟩
  · obtain ⟨e, m, u⟩ := A2 x n (U.comap (Subgroup.subtype _) continuous_subtype_val)
    exact ⟨e, m, fun q ⟨y, k, l⟩ => u q (ij (l.trans (i1 _ _).symm) ▸ k)⟩
  · rintro ψ ⟨u, v, m, w, z⟩
    obtain ⟨S, s1, s2, s3⟩ := mem_nhds_iff.1 (o.isOpenMap_subtype_val.image_mem_nhds z)
    obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s2 s3
    refine ⟨u, v, m, w, U.toOpenSubgroup ⊓ V, fun e h l x y h3 => ?_⟩
    obtain ⟨e, t, rfl⟩ := s1 (k l.1)
    rw [← hr]
    exact t ⟨⟨_, h, rfl⟩, _, l.2, rfl⟩ x y h3
theorem hi_gc : SurfaceActionLimitTower.IsCompleteCurveGroup₂ p W.π → ∀ e, Z.H2 e := by
  rintro ⟨Ω, _, _, _, M, θ, i, hC, ic, is, ik, ie⟩ e
  obtain ⟨η⟩ := m_emb W
  have := charZero_ambient_field W
  have := hC.2.2.2.1
  have : CharZero W.F := (algebraMap W.F W.Ω).charZero
  obtain ⟨h, hh, h1, h2, h3⟩ := exists_geometric_surjective_hom Z.con.1 Z.con.2.1 W.con.2.2 ic is ik ie
  obtain ⟨ι, hι⟩ := exists_algEquiv_algebraicClosure_eq_algHom θ
  obtain ⟨T, ε, t1, t2, t3, t4⟩ := exists_tower_embedding_compatible_with_automorphisms Y η ι.toRingEquiv hC ⟨h1, h2, h3.ge, h3 ▸ normal_map_Nu M ∅ p⟩ h3
  replace t2 : ∀ c, ε (algebraMap _ _ c) = θ c := fun c => (t2 c).trans (hι c)
  obtain ⟨ζ, hζ⟩ := CurveSurfaceGroup.exists_compatible_primitiveRoots p W.Ω
  obtain ⟨s, rfl⟩ := is e
  obtain ⟨τ, hτ⟩ := t4 s
  have := SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ⟨η⟩ T t1 hζ (σ := (W.π (i s)).toRingEquiv) (τ := τ) (κ := Z.κ (i s)) ⟨fun c => ε.injective (by rw [hτ, t2, t2]; exact (ie s c).symm), fun d z => ε.injective (by
    obtain ⟨v, rfl⟩ := h2 d
    have : Z.κ (i s) (h v) = h ⟨s * v.1 * s⁻¹, (Ge_normal₃ M).conj_mem _ v.2 s⟩ := Z.con.2.1 (by simp [Z.inn, hh])
    rw [hτ, t3, this, t3, hτ]
    simp), by simp⟩
  rwa [CurvesBelowTowersStatements.chi_eq p (algebraMap (Qb p) W.Ω) (Z.pr (i s)).toRingEquiv _ fun c => (W.pr _ c).symm] at this
theorem hi_of (h1 : H1) : CyclotomicOfOpenImageAndInertia := by
  rintro p _ Y Z W oq ⟨x, hx⟩
  obtain ⟨n, w⟩ := noFiniteOrbit_and_weights_decomposition W oq hx
  exact hi_gc W (higherDimensionalBase_kd_holds p Y Z W (fun y => weightsSpreadOverPoints_holds p Y Z W x y ⟨w, (h1 p Y Z _ (decompositionGroupConj_holds p Y Z W x).1 w).2 hx⟩) n)
end ProPGrothendieck.MarkedSurfaceGroups
