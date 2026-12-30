import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Filter Topology Function ProPGrothendieck.CurveTowers IntermediateField
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel st_le center_eq_bot_and_topologically_fg st_lq)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Ω P : Type} [Field Ω] [Algebra (Qb p) Ω] [Group P] [TopologicalSpace P]
theorem fixes_adjoin_of_fixes_generators {M : IntermediateField (Qb p) Ω} {T : Set Ω} (s : Ge M) (a : ∀ z ∈ T, s.1 z = z) : ∀ z ∈ adjoin (Qb p) T, s.1 z = z :=
  (adjoin_le_iff (T := (RingHom.eqLocusField s.1.toRingEquiv.toRingHom (RingHom.id Ω)).toIntermediateField (K := Qb p) fun c : Qb p => (mem_Ge_iff_fixes_algebraic _ _).1 s.2 _ (isAlgebraic_algebraMap c))).2 a
theorem exists_conj_hom_ge {M : IntermediateField (Qb p) Ω} {T : Set Ω} (hT : adjoin (Qb p) T = M) (γ : RingAut Ω) (a : ∀ z ∈ T, γ z = z) {g : RingAut (Qb p)} (b : ∀ c, γ (algebraMap _ Ω c) = algebraMap _ Ω (g c)) :
    ∃ c : Ge M →* Ge M, ∀ u z, (c u).1 (γ z) = γ (u.1 z) := by
  have k : ∀ z ∈ M, γ.symm z ∈ M := hT.ge.trans ((adjoin_le_iff (T := (M.toSubfield.comap (γ.symm : Ω →+* Ω)).toIntermediateField fun c => show γ.symm _ ∈ M by
    rw [← g.apply_symm_apply c, ← b, γ.symm_apply_apply]; exact M.algebraMap_mem _)).2 fun z o => show γ.symm z ∈ M by
    rw [γ.symm_apply_eq.2 (a z o).symm]; exact hT.le (subset_adjoin _ _ o))
  refine ⟨.mk' (fun u => ⟨.ofRingEquiv (f := (γ * u.1.toRingEquiv * γ⁻¹ : RingAut Ω)) fun c => (congrArg γ (u.1.commutes ⟨_, k c c.2⟩)).trans (γ.apply_symm_apply _), AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩) fun u v =>
    Subtype.ext (AlgEquiv.ext fun z => congrArg γ (congrArg u.1 (γ.symm_apply_apply _).symm)), fun u z => congrArg γ (congrArg u.1 (γ.symm_apply_apply z))⟩
theorem exists_commutator_not_mem_p_quotient [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (hp : p ≠ 2) {g} {a b : Fin g → P} (sf : IsProPSurfaceGroup p a b) :
    ∃ (x y : P) (U : Subgroup P), (U.Normal ∧ IsOpen (U : Set P) ∧ ∃ e, U.index = p ^ e) ∧ x * y * x⁻¹ * y⁻¹ ∉ U := by
  obtain ⟨Y, r, -, -, rs, rk, -⟩ := proPQuotientCocyclesPass_holds p P _ a b hp sf
  by_contra! c
  have k : ∀ x : Y.Q, x = 1 := rs.forall.2 fun x => (center_eq_bot_and_topologically_fg Y).1.le (Subgroup.mem_center_iff.2 (rs.forall.2 fun y => by
    have : r (y * x * y⁻¹ * x⁻¹) = 1 := rk.ge (Subgroup.mem_sInf.2 (c y x))
    simpa [mul_inv_eq_iff_eq_mul] using this))
  obtain ⟨t, ⟨-, e, -⟩, -⟩ := Y.sf.2.2 (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp)) (fun _ => .ofAdd 1) (fun _ => .ofAdd 1) (by simp [rel])
  have := congrFun e ⟨0, by have := Y.sf.1; omega⟩
  rw [comp_apply, k (Y.a _), map_one] at this
  exact zero_ne_one (α := ZMod p) this
variable [IsAlgClosed Ω] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P] {M : IntermediateField (Qb p) Ω} {h : Ge M →* P} {g : ℕ}
  (hp : p ≠ 2) (gn : IsFunctionFieldOfGenus (Qb p) M g) (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h)
include hp gn mc
theorem exists_curve_of_layer_genus (O : OpenSubgroup P) : ∃ (L : IntermediateField (Qb p) Ω) (f : Ge L →* O.toSubgroup) (r : Ge L →* Ge M), M ≤ L ∧ (∀ s, h s ∈ O ↔ ∀ z ∈ L, s.1 z = z) ∧
    (∀ z, (∀ s, h s ∈ O → s.1 z = z) → z ∈ L) ∧ (∀ t x, (r t).1 x = t.1 x) ∧ (∀ t, (f t).1 = h (r t)) ∧ (∀ s, h s ∈ O → s ∈ r.range) ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} L ∅ f ∧
    IsFunctionFieldOfGenus (Qb p) L (O.toSubgroup.index * (g - 1) + 1) ∧ relfinrank M L = O.toSubgroup.index := by
  obtain ⟨a, b, sf⟩ := (t1e_sq_holds p g Ω P M h hp gn mc).2 O p Fact.out
  obtain ⟨cv, hc, hs, hk, -, hI⟩ := mc
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  have := compactSpace_Ge M
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  let h0 : (Ω ≃ₐ[M] Ω) →* P := h.comp ((MonoidHom.id _).codRestrict _ AbsoluteGenusZero.algEquiv_mem_geometricGroup)
  have o0 : IsOpen (SetLike.coe (O.toSubgroup.comap h0)) := O.isOpen.preimage (hc.comp (continuous_id.subtype_mk _))
  have fN := InfiniteGalois.fixingSubgroup_fixedField ⟨O.toSubgroup.comap h0, Subgroup.isClosed_of_isOpen _ o0⟩
  have mN : ∀ z, (∀ s, h s ∈ O → s.1 z = z) → z ∈ fixedField (O.toSubgroup.comap h0) := fun z a s => a ⟨s.1, AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩ s.2
  dsimp only at fN
  generalize fixedField (O.toSubgroup.comap h0) = N at fN mN
  have fd : FiniteDimensional M N := (InfiniteGalois.isOpen_iff_finite N).1 (fN ▸ o0)
  obtain ⟨m, gm⟩ := exists_genus_of_finite_extension (L := N) gn
  have rk : Module.finrank M N = O.toSubgroup.index := by
    rw [finrank_eq_fixingSubgroup_index, fN]
    exact Subgroup.index_comap_of_surjective _ fun x => let ⟨s, e⟩ := hs x; ⟨s.1, e⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = N.restrictScalars (Qb p) := ⟨_, rfl⟩
  have le : M ≤ Y := fun z m => hY.ge (N.algebraMap_mem ⟨z, m⟩)
  replace gm : IsFunctionFieldOfGenus (Qb p) Y m := hY ▸ gm
  replace rk : relfinrank M Y = O.toSubgroup.index := by
    rw [relfinrank_eq_finrank_of_le le, show extendScalars le = N from IntermediateField.ext fun z => SetLike.ext_iff.1 hY z, rk]
  have hy : ∀ s, h s ∈ O ↔ ∀ z ∈ Y, s.1 z = z := fun s => hY ▸ (SetLike.ext_iff.1 fN s.1).symm.trans (mem_fixingSubgroup_iff _ _)
  have oj : IsOpen (SetLike.coe (O.toSubgroup.comap h)) := O.isOpen.preimage hc
  have cy : Cv Y ∅ := AbsoluteGenusZero.cv_of_isOpen_fixing cv le (by convert oj using 1; exact Set.ext fun s => (hy s).symm)
  have := cy.2.2.2.1
  have := AbsoluteGenusZero.compactSpace_geometricGroup₂ (M := Y)
  obtain ⟨j, jc, je, jr⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup le
  have ji : Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have rg : j.range = O.toSubgroup.comap h := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => jr s ((hy s).1 m)
  have jo : IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by convert oj using 1; exact congrArg SetLike.coe rg⟩
  let f : Ge Y →* O.toSubgroup := (h.comp j).codRestrict _ fun s => rg.le ⟨s, rfl⟩
  have fs : Surjective f := fun x => by
    obtain ⟨s, e⟩ := hs x
    obtain ⟨t, rfl⟩ := rg.ge (show h s ∈ O.toSubgroup from e ▸ x.2)
    exact ⟨t, Subtype.ext e⟩
  have fc : Continuous f := (hc.comp jc).subtype_mk _
  have iz : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ s, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → h s = 1 := fun V v s w => hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v (Set.notMem_empty _) s w)
  have iz' : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ s, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → f s = 1 := fun V v s w => Subtype.ext (iz V v _ fun x m => by rw [je]; exact w x m)
  have mc' : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} Y ∅ f := by
    refine ⟨cy, fc, fs, le_antisymm (fun t e => Subgroup.mem_sInf.2 fun U u => ?_) fun t e => Subtype.ext (hk.ge (Subgroup.mem_sInf.2 fun U u => Subgroup.mem_sInf.1 e (U.comap j)
      ⟨u.1.comap _, u.2.1.preimage jc, fun _ _ _ => trivial, fun V v n s w => u.2.2.2 V v (Set.notMem_empty _) _ fun x m => by rw [je]; exact w x m⟩)), ?_, ?_⟩
    · obtain ⟨_, a, _, c⟩ := u
      let H := U.map j
      have ho : IsOpen (SetLike.coe H) := jo.isOpenMap _ a
      have := H.quotient_finite_of_isOpen ho
      have := Subgroup.finiteIndex_of_finite_quotient (H := H)
      refine (Subgroup.mem_map_iff_mem ji).1 (H.normalCore_le (Subgroup.mem_sInf.1 (hk.le (show h (j t) = 1 from congrArg Subtype.val e)) _ ⟨inferInstance,
        Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)), fun _ _ _ => trivial, fun V w o s n g => ?_⟩))
      obtain ⟨V', w', i'⟩ := exists_place_inertia_conj w n g
      obtain ⟨t, ht⟩ := rg.ge (show h (g * s * g⁻¹) ∈ O.toSubgroup from iz V' w' _ i' ▸ one_mem _)
      exact ⟨t, c V' w' (Set.notMem_empty _) t fun x m => by rw [← je, ht]; exact i' x m, ht⟩
    · obtain ⟨x, y, U, ⟨u1, u2, e, u3⟩, n⟩ := exists_commutator_not_mem_p_quotient hp sf
      obtain ⟨x, rfl⟩ := fs x
      obtain ⟨y, rfl⟩ := fs y
      refine ⟨x, y, fun m => n ?_⟩
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
      refine Subgroup.mem_sInf.1 m (U.comap f) ⟨u1.comap _, u2.preimage fc, fun q q1 q2 => ?_, fun V v _ s w => show f s ∈ U from iz' V v s w ▸ one_mem U⟩
      rw [U.index_comap_of_surjective fs, u3] at q2
      exact (Nat.prime_dvd_prime_iff_eq q1 Fact.out).1 (q1.dvd_of_dvd_pow q2)
    · have k : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → f '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} = {1} := fun V v => Set.eq_singleton_iff_unique_mem.2
        ⟨⟨1, fun x _ => by simp, map_one f⟩, by rintro _ ⟨s, w, rfl⟩; exact iz' V v s w⟩
      obtain ⟨V, v, -⟩ := hI.le (Set.mem_singleton _)
      symm
      exact Set.eq_singleton_iff_unique_mem.2 ⟨⟨V, v, (k V v).symm⟩, fun H ⟨W, w, e⟩ => e.trans (k W w)⟩
  obtain ⟨a', b', sf'⟩ := (t1e_sq_holds p m Ω O.toSubgroup Y f hp gm mc').2 ⊤ p Fact.out
  have k1 := st_le sf' sf (Subgroup.subtype _) continuous_subtype_val fun z => ⟨⟨z, trivial⟩, rfl⟩
  have k2 := st_le sf sf' ((MonoidHom.id _).codRestrict _ fun _ => trivial) (continuous_id.subtype_mk _) fun z => ⟨z.1, rfl⟩
  have k3 := sf'.1
  rw [OpenSubgroup.toSubgroup_top, Subgroup.index_top] at k1 k2 k3
  exact ⟨Y, f, j, le, hy, fun z a => hY.ge (mN z a), je, fun _ => rfl, rg.ge, mc', (by omega : m = O.toSubgroup.index * (g - 1) + 1) ▸ gm, rk⟩
theorem exists_finset_acts_trivially_mod_openSubgroup (N : OpenSubgroup P) : ∃ S : Finset Ω, ∀ γ : RingAut Ω, (∀ z ∈ S, γ z = z) → ∀ u v : Ge M, (∀ z, v.1 (γ z) = γ (u.1 z)) → (h u)⁻¹ * h v ∈ N := by
  obtain ⟨L, f, -, -, hy, -, -, -, -, ⟨⟨⟨T, rfl⟩, -⟩, -⟩, -⟩ := exists_curve_of_layer_genus hp gn mc N
  have := mc.1.2.2.2.1
  have := compactSpace_Ge M
  have fi := T.finite_toSet.biUnion fun z _ => ((e1_gal z).comp_continuous (continuous_subtype_val (p := (· ∈ Ge M)))).range_finite
  refine ⟨fi.toFinset, fun γ a u v e => ?_⟩
  replace a : ∀ z ∈ T, ∀ u : Ge M, γ (u.1 z) = u.1 z := fun z m u => a _ (fi.mem_toFinset.2 (Set.mem_biUnion m ⟨u, rfl⟩))
  rw [← map_inv, ← map_mul]
  refine (hy _).2 (fixes_adjoin_of_fixes_generators _ fun z m => u.1.symm_apply_eq.2 ?_)
  rw [← a z m u, ← e]
  exact congrArg v.1 (a z m 1).symm
omit [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P] [IsTopologicalGroup P] in
theorem gv_of_tame_normal_layer (ug : CurvesPositiveChar.UnramifiedCoveringsAreGood) (u0 : CurvesPositiveChar.U0) (g2 : 1 ≤ g) {O : Subgroup P} [n : O.Normal] (np : ¬ p ∣ O.index) {L : IntermediateField (Qb p) Ω} (le : M ≤ L) (hy : ∀ s, h s ∈ O ↔ ∀ z ∈ L, s.1 z = z)
    (mL : ∀ z, (∀ s, h s ∈ O → s.1 z = z) → z ∈ L) (gl : IsFunctionFieldOfGenus (Qb p) L (O.index * (g - 1) + 1)) (rk : relfinrank M L = O.index) {v} (gv : HasGoodReductionAt₂ M v) : HasGoodReductionAt₂ L v := by
  obtain ⟨na, nv, D, x, dx, gd⟩ := gv
  have := mc.1.2.2.2.1
  have st : ∀ σ : Ω ≃ₐ[M] Ω, ∀ a ∈ L, σ a ∈ L := fun σ a m => mL _ fun s o => by
    let t : Ge M := ⟨σ, AbsoluteGenusZero.algEquiv_mem_geometricGroup σ⟩
    have := (hy (t⁻¹ * s * t)).1 (by rw [map_mul, map_mul, map_inv]; exact n.conj_mem' _ o _) a m
    exact σ.symm_apply_eq.1 this
  refine ⟨na, nv, D, x, dx, (ug p Ω v D M hp na nv g x gn (isGalois_of_isAlgClosed_of_charZero M) dx gd L _ le gl (by rw [rk]; push_cast [g2]; ring) fun σ => ⟨st σ, fun i => ?_⟩).1⟩
  exact u0 p Ω v D M hp na nv g x gn (isGalois_of_isAlgClosed_of_charZero M) dx gd σ L.toSubfield _ le np fun a m => ⟨st σ a m, (hy (⟨σ, AbsoluteGenusZero.algEquiv_mem_geometricGroup σ⟩ ^ O.index)).1 (by rw [map_pow]; exact O.pow_index_mem _) a m, i a m⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
