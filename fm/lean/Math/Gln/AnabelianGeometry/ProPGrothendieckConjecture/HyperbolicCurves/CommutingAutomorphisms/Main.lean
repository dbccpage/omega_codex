import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DecompositionGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M L : IntermediateField (Qb p) X.Ω} {Y : ClosedProPSurfaceGroup p} {k : ProPGrothendieck.Ge M →* Y.Q}
theorem Qt_rangeRestrict_finite_covering (G : IsCompleteCurveProPGroup p k) (j : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge M) (jc : Continuous j) (hj : ∀ t x, (j t).1 x = t.1 x) :
    IsStableUnramifiedProPQuotient L ∅ p (k.comp j).rangeRestrict := by
  have := G.1.2.2.2.1
  have c : Continuous (k.comp j) := G.2.1.comp jc
  refine ⟨c.subtype_mk _, MonoidHom.rangeRestrict_surjective _, fun a ha => ?_, Subgroup.Normal.map inferInstance _ fun s => ⟨geometricGroupEquiv₂ L s, rfl⟩⟩
  rw [MonoidHom.ker_rangeRestrict]
  change j a ∈ k.ker
  rw [G.2.2.2]
  refine Subgroup.mem_sInf.2 fun N ⟨n, o, ⟨i, hi⟩, u⟩ => Subgroup.mem_sInf.1 ha (N.comap j) ⟨inferInstance, o.preimage jc, ?_, fun W v _ s hs => ?_⟩
  · rw [Subgroup.index_comap]
    exact exists_eq_pow_of_dvd_prime_pow Fact.out (hi ▸ Subgroup.relIndex_dvd_index_of_normal _ _)
  · exact u W v (Set.notMem_empty _) (j s) fun x m => by rw [hj]; exact hs x m
theorem key_exists_tower_hom_of_closure_map [CharZero (algebraicClosure (Qb p) X.Ω)] [IsAlgClosed (algebraicClosure (Qb p) X.Ω)] {D : Type} [Group D] [TopologicalSpace D]
    {h : ProPGrothendieck.Ge L →* D} (hs : Function.Surjective h) (r : D →* Y.Q) {T1 e1 T e} (R1 : Rep M k T1 e1) (R : Rep L h T e) (η : X.Ω ≃ₐ[Qb p] X.Ω)
    (H : ∀ v : ProPGrothendieck.Ge L, ∃ w : ProPGrothendieck.Ge M, (∀ x, v.1 (η x) = η (w.1 x)) ∧ k w = r (h v)) :
    ∃ ψ : T1.KK →ₐ[algebraicClosure (Qb p) X.Ω] T.KK, (∀ y, e (ψ y) = η (e1 y)) ∧ ∀ d y, ψ (T1.af (r d) y) = T.af d (ψ y) := by
  have a : ∀ (v : ProPGrothendieck.Ge L) y, v.1 (η (e1 y)) = η (e1 (T1.af (r (h v)) y)) := fun v y => by
    obtain ⟨w, w1, w2⟩ := H v
    rw [← w2, R1.2, ← w1]
  obtain ⟨η', hη⟩ : ∃ η' : X.Ω →ₐ[algebraicClosure (Qb p) X.Ω] X.Ω, ∀ x, η' x = η x := ⟨⟨η.toRingEquiv.toRingHom, fun c => by
    obtain ⟨b, e⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (mem_algebraicClosure_iff.1 c.2)
    change η c.1 = c.1
    rw [← e]; exact η.commutes b⟩, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_algHom_lift_of_forall_mem_range e (η'.comp e1) fun y => (R.1 _).2 fun v m => by
    rw [AlgHom.comp_apply, hη, a, MonoidHom.mem_ker.1 m, map_one, map_one]
    rfl
  replace hψ : ∀ y, e (ψ y) = η (e1 y) := fun y => (hψ y).trans (hη _)
  have ie : Function.Injective e := e.toRingHom.injective
  refine ⟨ψ, hψ, fun d y => ie ?_⟩
  obtain ⟨v, rfl⟩ := hs d
  rw [R.2, hψ, hψ, a]
theorem commuting_automorphism_fixes_tower (G : IsCompleteCurveProPGroup p k) (φ : X.Ω ≃ₐ[Qb p] X.Ω) (U : Subgroup (ProPGrothendieck.Ge M)) (o : IsOpen (U : Set (ProPGrothendieck.Ge M)))
    (H : ∀ u ∈ U, ∃ w : ProPGrothendieck.Ge M, (∀ x, u.1 (φ x) = φ (w.1 x)) ∧ k w = k u) (z : X.Ω) (hz : ∀ u ∈ k.ker, u.1 z = z) : φ z = z := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  have hι : Nonempty (algebraicClosure (Qb p) X.Ω →+* Qb p) := ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩
  obtain ⟨L, l, c, hL⟩ := exists_curve_field_of_open_subgroup G.1 U o
  have := c.2.2.2.1
  obtain ⟨j, jc, hj, js⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup l
  have q := Qt_rangeRestrict_finite_covering G j jc hj
  have q1 := qt_of_gh (C := ∅) G
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt L q
  obtain ⟨T1, e1, R1⟩ := (rep_holds_curveGroupHom p _ _ M ∅ G.1 _ k q1).1
  obtain ⟨T, e, R⟩ := (rep_holds_curveGroupHom p _ _ L ∅ c _ _ q).1
  have f := (genusOverAlgebraicClosure_holds p _ _ Y.Q M ∅ Y.g _ _ k Y.odd G.1 Y.sf q1 hι T1 e1 R1).2 G.2.2.2
  have ju : ∀ v, j v ∈ U := fun v => (hL _).2 fun x m => (hj v x).trans (v.1.commutes ⟨x, m⟩)
  obtain ⟨ψ, a1, a2⟩ := key_exists_tower_hom_of_closure_map q.2.1 (Subgroup.subtype _) R1 R φ fun v => (H _ (ju v)).imp fun w h => ⟨fun x => (hj v _).symm.trans (h.1 x), h.2⟩
  obtain ⟨ψ', b1, b2⟩ := key_exists_tower_hom_of_closure_map q.2.1 (Subgroup.subtype _) R1 R .refl fun v => ⟨j v, fun x => (hj v x).symm, rfl⟩
  have E := allEquivariantEmbeddingUnique_holds inQ p (algebraicClosure (Qb p) X.Ω) Y.Q (tp Y.a) (tp Y.b) (k.comp j).range ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩ hι T1 T ⊤
    ((k.comp j).range.subtype.comp (Subgroup.subtype ⊤)) ψ ψ' f isOpen_univ
    (Subgroup.isOpen_mono (H₁ := U.map k) (fun _ ⟨u, m, h⟩ => by
      obtain ⟨v, rfl⟩ := js u ((hL u).1 m)
      exact ⟨⟨⟨_, v, rfl⟩, trivial⟩, h⟩) (k.isOpenMap_of_sigmaCompact G.2.2.1 G.2.1 _ o)) fun v y => ⟨a2 _ y, b2 _ y⟩
  obtain ⟨y, rfl⟩ := (R1.1 z).2 hz
  rw [← a1, E, b1]
  rfl
theorem inducingIsomorphismUnique_holds : InducingIsomorphismUnique := by
  intro p _ Y X' M k G X J π θ θ' ⟨S, fS, hS⟩ I I' z hz
  have := G.1.2.2.2.1
  let U : Subgroup (ProPGrothendieck.Ge M) := ⨅ x ∈ S, (MulAction.stabilizer _ (θ.symm x)).comap (ProPGrothendieck.Ge M).subtype
  have o : IsOpen (U : Set (ProPGrothendieck.Ge M)) := by
    simp only [U, Subgroup.coe_iInf]
    exact fS.isOpen_biInter fun x _ => (isOpen_stabilizer_algEquiv M _).preimage continuous_subtype_val
  refine ((θ.symm_apply_eq.1 (commuting_automorphism_fixes_tower G (θ'.trans θ.symm) U o (fun u m => ?_) z hz))).symm
  let s : X.Au := ((θ.symm.trans (u.1.restrictScalars (Qb p))).trans θ).restrictScalars ℚ_[p]
  have e : ∀ x, s x = θ (u.1 (θ.symm x)) := fun _ => rfl
  have hs : s ∈ J := hS s (mem_Fx_iff_forall_apply_eq.2 fun x hx => by
    rcases hx with hx | ⟨a, rfl⟩
    · rw [e, show u.1 (θ.symm x) = θ.symm x from Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 m x) hx, θ.apply_symm_apply]
    · exact ((θ.symm.trans (u.1.restrictScalars (Qb p))).trans θ).commutes a)
  obtain ⟨v, v1, v2⟩ := I s hs
  obtain ⟨w, w1, w2⟩ := I' s hs
  obtain rfl : u = v := Subtype.ext (AlgEquiv.ext fun x => θ.injective (by rw [← v1, e, θ.symm_apply_apply]))
  refine ⟨w, fun x => θ.injective ?_, w2.trans v2.symm⟩
  change θ (u.1 (θ.symm (θ' x))) = θ (θ.symm (θ' (w.1 x)))
  rw [← e, w1, θ.apply_symm_apply]
end ProPGrothendieck.HyperbolicCurves
