import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteCurveProPGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.QuadraticTwistReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.HyperellipticGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.BilinearCommutator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceGroupOuterActions
theorem exists_aut_trivial_mod_not_inner {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → Q} (hP : ProP p Q) (h : IsProPSurfaceGroup p a b) (N : OpenNormalSubgroup Q) :
    ∃ κ : Q →* Q, Continuous κ ∧ Function.Bijective κ ∧ (∀ q, (κ q)⁻¹ * q ∈ N.toSubgroup) ∧ ∀ w, ¬ ∀ q, κ q = w * q * w⁻¹ := by
  obtain ⟨n, hn⟩ := hP N.toSubgroup N.isOpen inferInstance
  obtain ⟨κ, c, e⟩ := A.exists_continuous_hom_of_relation_eq_one hP h (Sum.elim (fun i => a i * b i ^ p ^ n) b) (by
    rw [← h.2.1]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    show a i * b i ^ p ^ n * b i * (a i * b i ^ p ^ n)⁻¹ * (b i)⁻¹ = _
    group)
  have ea : ∀ i, κ (a i) = a i * b i ^ p ^ n := fun i => e (.inl i)
  have eb : ∀ i, κ (b i) = b i := fun i => e (.inr i)
  have s : Function.Surjective κ := M.mk_dense hP h κ.range (isCompact_range c).isClosed (by
    rintro (i | i)
    · exact ⟨a i * (b i ^ p ^ n)⁻¹, by rw [map_mul, map_inv, map_pow, ea, eb, mul_inv_cancel_right]; rfl⟩
    · exact ⟨_, eb i⟩)
  refine ⟨κ, c, ⟨A.injective_of_continuous_surjective_hopfian hP h c s, s⟩, fun q => ?_, fun w hw => ?_⟩
  · have := QuotientGroup.discreteTopology (N := N.toSubgroup) N.isOpen
    have := A.monoidHom_ext_surface_generators hP h ((QuotientGroup.mk' N.toSubgroup).comp κ) (QuotientGroup.mk' N.toSubgroup) (QuotientGroup.continuous_mk.comp c)
      QuotientGroup.continuous_mk (by
        rintro (i | i)
        · show QuotientGroup.mk' _ (κ (a i)) = QuotientGroup.mk' _ (a i)
          rw [ea, map_mul, map_pow, ← hn, Subgroup.index, pow_card_eq_one', mul_one]
        · exact congrArg (QuotientGroup.mk' _) (eb i))
    exact QuotientGroup.eq.1 (DFunLike.congr_fun this q)
  · let i : Fin g := ⟨0, by have := h.1; omega⟩
    obtain ⟨l, -, m, v⟩ := A.exists_coordinate_hom_dual_to_generators hP h (.inr i)
    let f : Q →* Multiplicative ℤ_[p] := .mk' (fun x => .ofAdd (l x)) fun x y => by rw [m, ofAdd_add]
    have k := congrArg f ((ea i).symm.trans (hw _))
    rw [map_mul, map_mul, map_mul, map_inv, mul_inv_cancel_comm, mul_eq_left, map_pow] at k
    have k1 : l (b i) = 1 := (v (.inr i)).trans (if_pos rfl)
    have k2 := congrArg Multiplicative.toAdd k
    rw [toAdd_pow] at k2
    change _ • l (b i) = 0 at k2
    rw [k1, nsmul_one, Nat.cast_eq_zero] at k2
    exact pow_ne_zero n (Fact.out : p.Prime).ne_zero k2
section
variable {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω)
theorem algEquiv_apply_eq_self_of_isAlgebraic (s : Ω ≃ₐ[K] Ω) (x : Ω) (hx : IsAlgebraic K x) : s x = x := by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx.isIntegral))
  exact s.commutes c
theorem exists_geometric_eq_of_fixes_subfield (s : Ω ≃ₐ[K] Ω) (hs : ∀ x ∈ M, s x = x) : ∃ v : ProPGrothendieck.Ge M, ∀ x, v.1 x = s x :=
  ⟨⟨{ s.toRingEquiv with commutes' := fun z => hs z.1 z.2 }, (mem_Ge_iff_fixes_algebraic M _).2 (algEquiv_apply_eq_self_of_isAlgebraic s)⟩, fun _ => rfl⟩
theorem exists_geometric_conj_of_stable_subfield (s : Ω ≃ₐ[K] Ω) (hs : ∀ x, s x ∈ M ↔ x ∈ M) (u : ProPGrothendieck.Ge M) : ∃ v : ProPGrothendieck.Ge M, ∀ x, u.1 (s x) = s (v.1 x) := by
  obtain ⟨v, hv⟩ := exists_geometric_eq_of_fixes_subfield M (s⁻¹ * u.1.restrictScalars K * s) fun x hx => s.symm_apply_eq.2 (u.1.commutes ⟨_, (hs x).2 hx⟩)
  exact ⟨v, fun x => by rw [hv]; exact (s.apply_symm_apply _).symm⟩
variable {M} {Q : Type} [Group Q] [TopologicalSpace Q] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  {h : ProPGrothendieck.Ge M →* Q} {T : BranchedGaloisCover (algebraicClosure K Ω) Q} {e : T.KK →ₐ[algebraicClosure K Ω] Ω} (hT : Rep M h T e) (h2 : Function.Surjective h)
  {N : Subgroup Q} (s : Ω ≃ₐ[K] Ω) (hs : ∀ x, s x ∈ M ↔ x ∈ M) (H : ∀ u v : ProPGrothendieck.Ge M, (∀ x, u.1 (s x) = s (v.1 x)) → (h u)⁻¹ * h v ∈ N)
include hT h2 hs H
theorem exists_fixedField_image_eq_apply (z : fx (algebraicClosure K Ω) T.af N) : ∃ y : fx (algebraicClosure K Ω) T.af N, e y = s (e z) := by
  have k : ∀ u, h u ∈ N → u.1 (s (e z)) = s (e z) := fun u hu => by
    obtain ⟨v, hv⟩ := exists_geometric_conj_of_stable_subfield M s hs u
    rw [hv, ← hT.2, (tower_mem_fixedField_iff T N z).1 z.2 _ ((N.mul_mem_cancel_left (inv_mem hu)).1 (H u v hv))]
  obtain ⟨y, hy⟩ := (hT.1 _).2 fun u (hu : h u = 1) => k u (hu ▸ N.one_mem)
  refine ⟨⟨y, (tower_mem_fixedField_iff T N y).2 fun d hd => ?_⟩, hy⟩
  obtain ⟨u, rfl⟩ := h2 d
  exact e.toRingHom.injective ((hT.2 u y).trans (by rw [hy, k u hd]; exact hy.symm))
theorem exists_lv_id_compatible : ∃ θ, C.IsSemilinearLevelMap T N id id θ ∧ ∀ z, e (θ z).1 = s (e z.1) := by
  have hs' : ∀ x, s.symm x ∈ M ↔ x ∈ M := fun x => by rw [← hs, s.apply_symm_apply]
  have sw : ∀ u v : ProPGrothendieck.Ge M, (∀ x, u.1 (s.symm x) = s.symm (v.1 x)) → ∀ x, v.1 (s x) = s (u.1 x) := fun u v k x => by
    rw [← s.symm_apply_eq, ← k, s.symm_apply_apply]
  choose f hf using exists_fixedField_image_eq_apply hT h2 s hs H
  choose f' hf' using exists_fixedField_image_eq_apply hT h2 (N := N) s.symm hs' fun u v k => by simpa using inv_mem (H v u (sw u v k))
  have j : ∀ y z : fx (algebraicClosure K Ω) T.af N, e y = e z → y = z := fun y z k => Subtype.ext (e.toRingHom.injective k)
  refine ⟨⟨⟨f, f', fun z => j _ _ (by rw [hf', hf, s.symm_apply_apply]), fun z => j _ _ (by rw [hf, hf', s.apply_symm_apply])⟩,
    fun x y => j _ _ (by simp [hf]), fun x y => j _ _ (by simp [hf])⟩, ⟨fun c => j _ _ ?_, fun q y z k => ?_⟩, hf⟩
  · refine (hf _).trans (algEquiv_apply_eq_self_of_isAlgebraic s _ ?_)
    exact (e.commutes c).symm ▸ mem_algebraicClosure_iff.1 c.2
  · obtain ⟨v, rfl⟩ := h2 q
    obtain ⟨u, hu⟩ := exists_geometric_conj_of_stable_subfield M s.symm hs' v
    have k1 := (tower_mem_fixedField_iff T N _).1 (f y).2 _ (H u v (sw _ _ hu))
    show (f z).1 = T.af (h v) (f y).1
    rw [← mul_inv_cancel_left (h u) (h v), map_mul]
    show _ = T.af (h u) (T.af _ _)
    rw [k1]
    apply e.toRingHom.injective
    show e _ = e _
    rw [hf, hT.2, hf, k, hT.2, sw _ _ hu]
end
theorem mt_holds₂ : ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismExamples := by
  intro p g hq hp hg
  have : Fact p.Prime := ⟨hq⟩
  obtain ⟨Ω, _, _, _, -, M, -, -, -, cv, hG⟩ := SurfaceActionWeightCriterion.curveWithInvolutionExists_holds (PadicAlgCl p) g
  have : IsAlgClosed (algebraicClosure (PadicAlgCl p) Ω) := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have : CharZero (algebraicClosure (PadicAlgCl p) Ω) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have ι : Nonempty (algebraicClosure (PadicAlgCl p) Ω →+* PadicAlgCl p) := ⟨(IsAlgClosed.lift (R := PadicAlgCl p)).toRingHom⟩
  obtain ⟨Y, h, rfl, h1, h2, h3⟩ := SurfaceActionWeightCriterion.exists_su_surjective_ker_eq_nu M p hp hg ι cv hG
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
  have G : IsCompleteCurveProPGroup p h := ⟨cv, h1, h2, h3⟩
  refine ⟨fun H => H p Ω Y.Q _ Y.a Y.b M M h h hp Y.sf G G rfl rfl ⟨1, fun _ => Iff.rfl, fun u v k => congrArg h (Subtype.ext (AlgEquiv.ext k))⟩, fun H => ?_⟩
  have hQ : IsStableUnramifiedProPQuotient M ∅ p h := ⟨h1, h2, h3.ge, by rw [h3]; exact normal_map_Nu M ∅ p⟩
  obtain ⟨-, -, sg⟩ := surfaceQuotientIsProfinite_holds p _ Ω Y.Q M ∅ _ Y.a Y.b h hp cv Y.sf hQ
  obtain ⟨⟨T, e, hT⟩, -⟩ := rep_holds_curvesBelowTowers p _ Ω M ∅ cv Y.Q h hQ
  obtain ⟨N', hN⟩ := C.allTowerLevelOne_holds p _ Y.Q _ _ sg ι T ((gk_holds p _ Ω Y.Q M ∅ _ Y.a Y.b h hp cv Y.sf hQ ι T e hT).2 h3) ⊤
  obtain ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one N'.isOpen N'.one_mem
  obtain ⟨κ, c, bi, kn, ki⟩ := exists_aut_trivial_mod_not_inner sg.2.1 Y.sf N
  obtain ⟨s, hs, R⟩ := H p Ω Y.Q _ Y.a Y.b M M h (κ.comp h) hp Y.sf G ⟨cv, c.comp h1, bi.2.comp h2, by
    rw [← h3, MonoidHom.ker_comp_of_injective _ _ bi.1]⟩ rfl rfl
  obtain ⟨θ, lv, hθ⟩ := exists_lv_id_compatible hT h2 (N := N.toSubgroup) s hs fun u v k => R u v k ▸ kn (h v)
  obtain ⟨w, hw⟩ := exists_geometric_eq_of_fixes_subfield M s fun x hx => by
    obtain ⟨z, rfl⟩ := (hT.1 x).2 fun t _ => t.1.commutes ⟨x, hx⟩
    have k : ∀ d, T.af d z = z := fun d => by
      obtain ⟨u, rfl⟩ := h2 d
      exact e.toRingHom.injective ((hT.2 u z).trans (u.1.commutes ⟨_, hx⟩))
    have := hθ ⟨z, (tower_mem_fixedField_iff T _ z).2 fun d _ => k d⟩
    rw [hN N le θ lv _ ((tower_mem_fixedField_iff T _ z).2 fun d _ => k d)] at this
    exact this.symm
  refine ki (h w) fun q => ?_
  obtain ⟨v, rfl⟩ := h2 q
  rw [← map_inv, ← map_mul, ← map_mul]
  refine (R _ v fun x => ?_).symm
  rw [← hw, ← hw]
  exact congrArg (fun y => w.1 (v.1 y)) (w.1.symm_apply_apply x)
end ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
