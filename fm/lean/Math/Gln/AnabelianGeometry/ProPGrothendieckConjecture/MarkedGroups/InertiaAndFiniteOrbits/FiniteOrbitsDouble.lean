import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OpenSubgroupSimpleExtension.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part03.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOfDouble.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.PowersAndConjugators.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.HodgeTateWeights.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GeometricInertiaDescent.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.DeepLevelGenus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
variable {p : ℕ} [Fact p.Prime]
theorem sa_core (s0 : S0) {Y₀ Y : ClosedProPSurfaceGroup p} {Z₀ : Ac Y₀} (W : HigherBaseExtension Z₀) (Z : Ac Y) (π : Z.E →* (W.Ω ≃ₐ[W.F] W.Ω)) (r : (W.Ω ≃ₐ[W.F] W.Ω) →* padicAbsGaloisGroup p) (hr : ∀ e, r (W.π e) = Z₀.pr e)
    (hz : ∀ e, Z.pr e = r (π e)) (πc : Continuous π) (πo : IsOpen (π.range : Set (W.Ω ≃ₐ[W.F] W.Ω))) (πk : π.ker = Z.j.range)
    (un : ∀ x, ∀ e ∈ BxS W π x, Z.pr e = 1 → ∃ q, Z.κ e = MulAut.conj q) : (∀ x, Z.Lo (BxS W π x)) ∧ ∀ x, Z.HasWeightsZeroOne₂ (BxS W π x) → Z.HoldsNearOne (BxS W π x) Z.H2 →
      (∀ x, Z.HasWeightsZeroOne₂ (BxS W π x) ∧ Z.HoldsNearOne (BxS W π x) Z.H2) ∧ HoldsOffSmallSet fun x => ∀ z, MaxCyc z → NodalFibres.PreservesCyclicConjugacyNearOne Z (BxS W π x) z → NodalFibres.PreservesCyclicConjugacyNearOne Z ⊤ z := by
  obtain ⟨N, S, hs, gen⟩ := openSubgroup_eq_group_of_simple_extension W _ πo
  let π' : Z.E →* (W.Ω ≃ₐ[N] W.Ω) := .mk' (fun e => .ofRingEquiv (f := (π e).toRingEquiv) fun x => (hs _).1 ⟨e, rfl⟩ x x.2) fun a b => AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 (map_mul π a b) x
  have su : Function.Surjective π' := fun s => by
    obtain ⟨e, he⟩ := (hs (s.restrictScalars W.F)).2 fun x u => s.commutes ⟨x, u⟩
    exact ⟨e, AlgEquiv.ext fun x => AlgEquiv.ext_iff.1 he x⟩
  have ct : Continuous π' := by
    refine continuous_of_continuousAt_one _ fun U hU => ?_
    rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨B, hB⟩ := hU
    have : {t : W.Ω ≃ₐ[W.F] W.Ω | ∀ x ∈ B, t x = x} ∈ nhds (π 1) := by rw [map_one, mem_nhds_one_galois_iff_exists_finset]; exact ⟨B, fun _ h => h⟩
    exact Filter.mem_of_superset (πc.continuousAt this) fun e h => hB _ h
  have kr : π'.ker = Z.j.range := πk ▸ SetLike.ext fun e => AlgEquiv.ext_iff.trans (AlgEquiv.ext_iff (f := π e) (g := 1)).symm
  have rs : ∀ s c, s (algebraMap (Qb p) W.Ω c) = algebraMap _ _ (r s c) := W.con.2.1.forall.2 fun e c => hr e ▸ W.pr e c
  have de : ∀ y e, e ∈ BxS W π y ↔ MovesPointTo₃ (π e) (Z.pr e) y y := fun y e => by
    obtain ⟨f, hf⟩ := W.con.2.1 (π e)
    rw [hz]
    refine ⟨fun ⟨g, a, b⟩ => ?_, fun h => ⟨f, (W.de y f).2 (by rwa [← hr, hf]), hf⟩⟩
    rw [← b, hr]
    exact (W.de y g).1 a
  let V : HigherBaseExtension Z :=
    { Ω := W.Ω, F := N, d := W.d, t := W.t, S := S, π := π', De := BxS W π, tb := W.tb, con := ⟨ct, su, kr⟩, gen := gen
      pr := fun e => hz e ▸ rs (π e), de := de, unr := un }
  exact ⟨fun x => (decompositionGroupConj_holds p _ Z V x).1, fun x a b => ⟨fun y => weightsSpreadOverPoints_holds p _ Z V x y ⟨a, b⟩, s0 p _ Z V fun y => weightsSpreadOverPoints_holds p _ Z V x y ⟨a, b⟩⟩⟩
theorem weights_iff_closed_weights {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (A : Subgroup Z.E) : HasWeightsZeroOneAlong p (Z.κ ·) Z.pr A ↔ Z.HasWeightsZeroOne₂ A := by
  refine ⟨fun H => we_of_cyclotomic_weights_le_one A fun O f c => Submodule.span_mono ?_ (H O f c), fun H O f cf => ?_⟩
  · rintro ψ ⟨a, b, k, c, d⟩
    obtain ⟨V, s, o, m⟩ := mem_nhds_iff.1 d
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
    exact ⟨a, b, k, c, U.toOpenSubgroup, fun e h g => s (hU g) h⟩
  obtain ⟨l, zl, el⟩ := wd_ext (.id _) continuous_id O.toSubgroup (fun u => (f u).toAdd) cf fun u v => by simp
  have := H O l zl
  rw [Ac.WeightHomSpan₂, Ac.WeightHomSpan₂, ← Submodule.span_union] at this
  replace := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] fun u : O => u.1) this
  rw [show (fun u => (f u).toAdd) = LinearMap.funLeft ℂ_[p] ℂ_[p] (fun u : O => u.1) l from funext fun u => (el _ u rfl).symm]
  refine Submodule.span_mono ?_ this
  rintro _ ⟨ψ, hψ, rfl⟩
  obtain ⟨k, hk, z, U, hU⟩ : ∃ k ≤ 1, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 ψ ∧ Z.HoldsNearOne A fun e => ∀ u ∈ O.toSubgroup, Z.κ e u ∈ O.toSubgroup ∧
      ψ (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k * Z.pr e • ψ u := hψ.elim (fun q => ⟨0, zero_le_one, q⟩) fun q => ⟨1, le_rfl, q⟩
  rw [cocycle_one_iff_continuousOn_and_additive] at z
  refine ⟨z.1.comp_continuous continuous_subtype_val fun u => u.2, fun u v => z.2 _ u.2 _ v.2, k, hk, ?_⟩
  filter_upwards [U.mem_nhds_one] with e he hA u v uv
  exact (congrArg ψ uv).trans (hU _ hA he _ u.2).2
theorem finiteOrbit_iff_finiteOrbit_double {M : MarkedGroupWithDouble p} {Z : Ac M.Y} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {j κ χ} {m : E →* Z.E} (ov : M.IsDoubleOfExtension j κ χ Z.j Z.κ m)
    (A : Subgroup Z.E) (l2 : Z.j.range ≤ A) (y : M.Q) : HasFiniteOrbitUnder κ (m ⁻¹' A) y ↔ NodalFibres.PreservesCyclicConjugacyNearOne Z A (M.i y) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := ov
  obtain ⟨-, -, ci, -, cr, ri, -⟩ := id M.dbl
  have mj : ∀ q, m (j q) = Z.j (M.i q) := fun q => DFunLike.congr_fun o5 q
  have ki : ∀ e z, Z.κ (m e) (M.i z) = M.i (κ e z) := fun e z => by
    obtain ⟨-, _, _, -, -, h, -⟩ := o6 e
    exact (h z).1
  have cj := Z.con.1
  refine ⟨fun ⟨U, hU⟩ => ?_, fun ⟨T, hT⟩ => ⟨T.comap m o3, fun e he hA => ?_⟩⟩
  · have op : IsOpen {e : E | ∃ q, (j q)⁻¹ * e ∈ U} := by
      rw [Set.ofPred_exists]
      exact isOpen_iUnion fun q => U.isOpen.preimage (by fun_prop)
    have cK : IsCompact ((fun w : M.Y.Q × E => Z.j w.1 * m w.2) '' (Set.univ ×ˢ {e : E | ∃ q, (j q)⁻¹ * e ∈ U}ᶜ)) :=
      (isCompact_univ.prod op.isClosed_compl.isCompact).image (by fun_prop)
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cK.isClosed.isOpen_compl (by
      rintro ⟨⟨d, e⟩, ⟨-, he⟩, h : Z.j d * m e = 1⟩
      obtain ⟨q, hq⟩ : e ∈ j.range := o8 ▸ ⟨d⁻¹, by rw [map_inv]; exact inv_eq_of_mul_eq_one_right h⟩
      exact he ⟨q, by rw [hq, inv_mul_cancel]; exact one_mem _⟩)
    refine ⟨V.toOpenSubgroup, fun z hz zV => ?_⟩
    obtain ⟨d, e, rfl⟩ := o7 z
    obtain ⟨q, hq⟩ : ∃ q, (j q)⁻¹ * e ∈ U := by_contra fun h => hV zV ⟨(d, e), ⟨trivial, h⟩, rfl⟩
    obtain ⟨u, rfl⟩ : ∃ u, e = j q * u := ⟨(j q)⁻¹ * e, by simp⟩
    rw [inv_mul_cancel_left] at hq
    rw [map_mul m, mj, ← mul_assoc, ← map_mul] at hz ⊢
    obtain ⟨s, hs⟩ := hU _ hq ((A.mul_mem_cancel_left (l2 ⟨_, rfl⟩)).1 hz)
    have := map_mem_procyclic_map₄ ((MulAut.conj (d * M.i q)).toMonoidHom.comp M.i) (show Continuous fun z => d * M.i q * M.i z * (d * M.i q)⁻¹ by fun_prop) hs
    refine ⟨d * M.i q * M.i s, ?_⟩
    rw [map_mul Z.κ, MulAut.mul_apply, ki, action_inclusion_eq_conj₃]
    simpa [mul_assoc] using this
  · obtain ⟨d, hd⟩ := hT (m e) hA he
    have := map_mem_procyclic_map₄ M.r cr hd
    rw [ki, ri, map_mul, map_mul, map_inv, ri] at this
    exact ⟨_, this⟩
theorem sa_of (h1 : H1) (s0 : S0) : UnramifiedProPWeightStatement := by
  rintro p _ Y₀ Z₀ W Q E _ _ _ _ _ _ _ _ _ _ _ j π κ ρ u g n a b y ⟨pp, ty⟩ mp ⟨x₀, w₀, v₀⟩
  have := localConverse_totallyDisconnectedSpace u
  have hr : ∀ e, ρ (W.π e) = Z₀.pr e := DFunLike.congr_fun u.1
  have cr := continuous_constants_restriction u
  have un := exists_action_eq_conj_of_restrict_eq_one u
  obtain ⟨-, hj, hi, hπ, πo, hk, hκ, -⟩ := id u
  rcases ty with ⟨-, sf⟩ | ms
  · let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := Y₀.odd, pro := TowerLevels₃.exists_index_eq_pow_of_proP pp, sf := sf }
    let Z : Ac Y := { E := E, j := j, κ := κ, pr := ρ.comp π, con := ⟨hj, hi, cr.comp hπ⟩, inn := fun e q => ⟨hκ e q, (congrArg ρ (proj_comp_incl_eq_one u q)).trans (map_one ρ)⟩ }
    obtain ⟨lo, H⟩ := sa_core s0 W Z π ρ hr (fun _ => rfl) hπ πo hk un
    have we := (weights_iff_closed_weights Z (BxS W π x₀)).1 w₀
    obtain ⟨c, d⟩ := H x₀ we ((h1 p Y Z _ (lo x₀) we).1.1 v₀)
    refine ⟨fun x => ⟨(weights_iff_closed_weights Z (BxS W π x)).2 (c x).1, fun _ => (h1 p Y Z _ (lo x) (c x).1).1.2 (c x).2⟩, smallSet_mono _ _ _ (Set.image_mono fun x => mt fun h z hz ⟨U, f⟩ => ?_) d⟩
    obtain ⟨T, k⟩ := h z hz ⟨U, fun e s t => f e t s⟩
    exact ⟨T, fun e s _ => k e trivial s⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := ms.1; omega⟩
  obtain ⟨Y, i, i', r, τ, o, hd, k1⟩ := doubleExists_holds p Q g n a b y Y₀.odd pp ms
  choose w v cv v1 _ using fun c => MarkedGraphOfGroups.exists_padicPower pp (y c) 1
  let M : MarkedGroupWithDouble p :=
    { Q := Q, g := g, n := n, a := a, b := b, x := y, u := v, Y := Y, i := i, i' := i', r := r, t := τ, o := o, pro := pp, mk' := ms
      lop := fun c => ⟨cv c, v1 c⟩, dbl := hd, one := k1 }
  have by' : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (padicCyclotomicChar (ρ (π e))) τ := fun e => by
    choose t w h k using mp e
    exact ⟨t, (wd_orb j κ hj hi hκ).comp (.prodMk_right _), fun c => (k c).trans (by rw [MarkedGraphOfGroups.padicPower_unique (h c) ⟨v c, cv c, v1 c, rfl⟩]; rfl)⟩
  obtain ⟨E', _, _, _, _, _, _, j', κ', π', m, ov, c1, c2, c3, c4, rfl, c6⟩ := doubleOfExtension_of_proTwoSections proTwoSectionsEllipticCurve_holds₄ p M E _ j κ π _ hj hi hπ hk hκ by'
  have hq : ∀ q, π' (j' q) = 1 := fun q => c4.ge ⟨q, rfl⟩
  let Z : Ac Y := { E := E', j := j', κ := κ', pr := ρ.comp π', con := ⟨c1, c2, cr.comp c3⟩, inn := fun e q => ⟨c6 e q, (congrArg ρ (hq q)).trans (map_one ρ)⟩ }
  obtain ⟨h2, hw⟩ := wd_of proTwoSectionsEllipticCurve_holds₄ (ht_of p0_holds) (doubleActsTriviallyOnLevelGraph_of_input proTwoSectionsEllipticCurve_holds₄) p M Z E j κ m ov
  obtain ⟨lo, H⟩ := sa_core s0 W Z π' ρ hr (fun _ => rfl) c3 (Subgroup.isOpen_mono (by rintro _ ⟨e, rfl⟩; exact ⟨m e, rfl⟩) πo) c4 fun x z he h0 => by
    obtain ⟨d, e, rfl⟩ := ov.2.2.2.2.2.2.1 z
    have e1 : π' (j' d * m e) = π' (m e) := by rw [map_mul, hq, one_mul]
    have e2 : ρ ((π'.comp m) e) = 1 := (congrArg ρ e1).symm.trans h0
    obtain ⟨q, h2⟩ := un x e (show π' (m e) ∈ (W.De x).map W.π from e1 ▸ he) e2
    have h3 := ov.2.2.2.2.2.1 e
    obtain ⟨τ', h4⟩ := by' e
    simp only [e2, h2, map_one] at h3 h4
    have h5 := (((proTwoSectionsEllipticCurve_holds₄ p M).2 _ _).1 τ' h4).1.unique h3 ((proTwoSectionsEllipticCurve_holds₄ p M).1 q)
    exact ⟨d * i q, (map_mul κ' _ _).trans ((congrArg₂ (· * ·) (action_inclusion_eq_conj₃ Z d) h5).trans (map_mul _ _ _).symm)⟩
  obtain ⟨c, d⟩ := H x₀ ((hw _ (lo x₀)).1 w₀) ⟨⊤, fun e _ _ => h2 e⟩
  refine ⟨fun x => ⟨(hw _ (lo x)).2 (c x).1, fun h => by omega⟩, smallSet_mono _ _ _ (Set.image_mono fun x => mt fun h z hz f => ?_) d⟩
  exact (finiteOrbit_iff_finiteOrbit_double (M := M) (Z := Z) ov ⊤ le_top z).2 (h _ ((CuspedSurfaceGroupWeights.CuspGroups₂.grp_main p _ _ _ _ _ _ pp ms _ _ _ _ _ _ _ _ _ hd).1 z hz) ((finiteOrbit_iff_finiteOrbit_double (M := M) (Z := Z) ov _ (lo x).2.1 z).1 f))
end ProPGrothendieck.MarkedSurfaceGroups
