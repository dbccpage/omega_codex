import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.PuncturedCurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ClosureOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.IntegerPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.SurfaceWithAddedCusp

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Ω F Q : Type} [Field Ω] [Algebra (Qb p) Ω] [Field F] [Algebra (Qb p) F] [Group Q] [TopologicalSpace Q] {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)}
  {h : Ge M →* Q} {V : ValuationSubring Ω}
theorem place_of_algebraMap_mem_of_ne_top (a : ∀ c, algebraMap (Qb p) Ω c ∈ V) (b : V ≠ ⊤) : IsPlaceTrivialOnConstants (Qb p) V := ⟨b, fun _ o => let ⟨c, e⟩ := exists_algebraMap_eq_of_algebraic_constant o; e ▸ a c⟩
theorem Nu_le_comap_of_Iv_subset [Pf Q] (pro : CuspidalExtension.IsProPGroup₃ p Q) (hc : Continuous h) (hs : Function.Surjective h) (H : Subgroup Q) [H.Normal] (c : IsClosed (H : Set Q))
    (i : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → V.comap (algebraMap M Ω) ∉ C → AbsoluteGenusZero.InertiaImage h V ⊆ H) : MaxProPUnramifiedKernel M C p ≤ H.comap h := fun s m => by_contra fun n => by
  obtain ⟨N, hN⟩ := CuspidalExtension.exists_openNormalSubgroup_coset_subset_nhds (c.isOpen_compl.mem_nhds (x := h s) n)
  have := N.isNormal'
  have o := Subgroup.isOpen_mono (le_sup_right (a := H)) N.isOpen
  obtain ⟨a, a1, b, b1, e⟩ := (Subgroup.mul_normal H N.toSubgroup).le (Subgroup.mem_sInf.1 m ((H ⊔ N.toSubgroup).comap h) ⟨inferInstance, o.preimage hc, by
    rw [Subgroup.index_comap_of_surjective _ hs]; exact pro ⟨_, o⟩, fun V v k t l => Subgroup.mem_sup_left (i V v k ⟨t, l, rfl⟩)⟩)
  exact hN a (by rw [← e, map_mul, show QuotientGroup.mk' N.toSubgroup b = 1 from (QuotientGroup.eq_one_iff _).2 b1, mul_one]) a1
variable [IsAlgClosed Ω]
theorem place_comap_and_exists_conj [Algebra.IsAlgebraic M Ω] (H : Subgroup (Ge M)) (c : IsClosed (H : Set (Ge M))) (ε : F →ₐ[Qb p] Ω) (f : ∀ z, (∀ s ∈ H, s.1 z = z) ↔ ∃ w, ε w = z) :
    (∀ W, IsPlaceTrivialOnConstants (Qb p) W → ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ ∀ a, ε a ∈ V ↔ a ∈ W) ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) (V.comap ε.toRingHom) ∧ ∀ V', IsPlaceTrivialOnConstants (Qb p) V' → (∀ a, ε a ∈ V ↔ ε a ∈ V') → ∃ s ∈ H, ∀ z, s.1 z ∈ V' ↔ z ∈ V := by
  have := compactSpace_geometricGroup₂ (M := M)
  have : CompactSpace H := isCompact_iff_compactSpace.1 c.isCompact
  obtain ⟨a, b, d⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (Qb p) F H Ω ((MulSemiringAction.toRingAut _ Ω).comp ((Ge M).subtype.comp H.subtype)) ε
    ⟨fun s => geometricGroup_apply_algebraMap s.1, fun z => (isOpen_stabilizer_algEquiv M z).preimage (continuous_subtype_val.comp continuous_subtype_val)⟩ fun z => Subtype.forall.trans (f z)
  refine ⟨fun W w => ?_, fun V v => ⟨?_, fun V' v' e => ?_⟩⟩
  · obtain ⟨O, o⟩ := a ⟨W, SurfaceActionLimitTower.A.place_algebraMap_mem w, w.1⟩
    exact ⟨O.1, place_of_algebraMap_mem_of_ne_top O.2.1 O.2.2, SetLike.ext_iff.1 o⟩
  · obtain ⟨O, o⟩ := b ⟨V, SurfaceActionLimitTower.A.place_algebraMap_mem v, v.1⟩
    exact (congrArg (IsPlaceTrivialOnConstants (Qb p)) o).mpr (place_of_algebraMap_mem_of_ne_top O.2.1 O.2.2)
  · obtain ⟨s, o⟩ := (d ⟨V, SurfaceActionLimitTower.A.place_algebraMap_mem v, v.1⟩ ⟨V', SurfaceActionLimitTower.A.place_algebraMap_mem v', v'.1⟩).1 (SetLike.ext e)
    exact ⟨s.1, s.2, fun z => (o z).symm⟩
theorem forall_top_fixed_iff_mem_range_val [Algebra.IsAlgebraic M Ω] (z : Ω) : (∀ s ∈ (⊤ : Subgroup (Ge M)), s.1 z = z) ↔ ∃ w, M.val w = z :=
  have := isGalois_of_isAlgebraic₂ (M := M)
  ⟨fun o => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) z).2 fun s => o ⟨s, algEquiv_mem_geometricGroup s⟩ trivial, fun ⟨w, e⟩ s _ => e ▸ s.1.commutes w⟩
omit [TopologicalSpace Q] in
theorem mem_Iv_iff_exists_stabilizer (cv : Cv M C) (v : IsPlaceTrivialOnConstants (Qb p) V) (q : Q) : q ∈ AbsoluteGenusZero.InertiaImage h V ↔ ∃ s : Ge M, (∀ z, s.1 z ∈ V ↔ z ∈ V) ∧ h s = q :=
  exists_congr fun s => and_congr_left' (MarkedLine.stabilizes_iff_inertia (trdeg_eq_one_of_isCurve cv) v s).symm
omit [IsAlgClosed Ω] in
theorem exists_genus_of_Cv (cv : Cv M C) : ∃ n, ProPGrothendieck.IsFunctionFieldOfGenus (Qb p) M n := by
  have := cv.2.2.2.1
  obtain ⟨x, m, t, a⟩ := exists_transcendental_over_algebraicClosure M cv.2.1
  obtain ⟨s, hs⟩ := cv.1
  have : Algebra.IsAlgebraic (Qb p)⟮x⟯ Ω := isAlgebraic_intermediateField_of_algebraMap_mem (A := (algebraicClosure (Qb p) Ω)⟮x⟯) _ fun a => (adjoin_simple_le_iff (F := algebraicClosure (Qb p) Ω) (K := (Qb p)⟮x⟯.toSubfield.toIntermediateField fun c =>
    let ⟨d, e⟩ := exists_algebraMap_eq_of_algebraic_constant (mem_algebraicClosure_iff.1 c.2); show c.1 ∈ _ from e ▸ (Qb p)⟮x⟯.algebraMap_mem d)).2 (mem_adjoin_simple_self _ x) a.2
  exact exists_genus_of_adjoin_finset x (fun o => t (o.tower_top _)) s M hs m
theorem exists_finset_places_surfaceGroup (G : HyperbolicCurves.IsProPCurveGroup p C h) : ∃ S : Finset (Place (Qb p) M), (∀ V, V ∈ S ↔ V.1 ∈ C) ∧ CurveSurfaceGroup.Grp p S (h.comp ((MonoidHom.id _).codRestrict _ algEquiv_mem_geometricGroup)) := by
  obtain ⟨cv, hc, hs, hk⟩ := G
  have := cv.2.2.2.1
  have f := cv.2.2.2.2.preimage (f := fun V : Place (Qb p) M => V.1) Subtype.val_injective.injOn
  have c : Continuous ((MonoidHom.id _).codRestrict (Ge M) algEquiv_mem_geometricGroup) := continuous_id.subtype_mk algEquiv_mem_geometricGroup
  refine ⟨f.toFinset, fun V => f.mem_toFinset, hc.comp c, hs.comp fun s => ⟨s.1, rfl⟩, fun γ => ⟨fun o N n1 n2 n3 n4 => ?_, fun o => hk.ge (Subgroup.mem_sInf.2 fun U ⟨n1, n2, n3, n4⟩ => ?_)⟩⟩
  · refine Subgroup.mem_sInf.1 (hk.le o) (N.comap (Ge M).subtype) ⟨inferInstance, n2.preimage continuous_subtype_val, ?_, fun V v k s l => ?_⟩
    · rwa [Subgroup.index_comap_of_surjective _ fun s => ⟨⟨s, algEquiv_mem_geometricGroup s⟩, rfl⟩]
    · have w := ((place_comap_and_exists_conj ⊤ isClosed_univ M.val forall_top_fixed_iff_mem_range_val).2 V v).1
      exact n4 ⟨_, SurfaceActionLimitTower.A.place_algebraMap_mem w, w.1⟩ V _ (fun m => k (f.mem_toFinset.1 m)) ⟨rfl, fun z => ((MarkedLine.stabilizes_iff_inertia (trdeg_eq_one_of_isCurve cv) v s).2 l z).symm⟩
  · refine o (U.comap _) inferInstance (n2.preimage c) (by rwa [Subgroup.index_comap_of_surjective _ fun s => ⟨s.1, rfl⟩]) fun V O δ k ⟨e, l⟩ => ?_
    have v : IsPlaceTrivialOnConstants (Qb p) O := place_of_algebraMap_mem_of_ne_top (fun c => e.ge (V.2.1 c)) fun t => V.2.2 (by rw [← e, t]; rfl)
    exact n4 O v (fun m => k (f.mem_toFinset.2 (show V.1 ∈ C from e ▸ m))) _ ((MarkedLine.stabilizes_iff_inertia (trdeg_eq_one_of_isCurve cv) v ⟨δ, algEquiv_mem_geometricGroup δ⟩).1 fun z => (l z).symm)
variable (h) in
def brM {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q) (V : Fin n → ValuationSubring Ω) : Prop := (∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ AbsoluteGenusZero.InertiaImage h (V i) = Set.range (S.c i) ∧ ∀ j, (∀ z ∈ M, z ∈ V i ↔ z ∈ V j) → j = i) ∧
  ∀ U, IsPlaceTrivialOnConstants (Qb p) U → AbsoluteGenusZero.InertiaImage h U = {1} ∨ ∃ (i : _) (s : Ge M), ∀ z, s.1 z ∈ U ↔ z ∈ V i
variable (h) in
def brT (T : BranchedGaloisCover (Qb p) Q) (ε : T.KK →ₐ[Qb p] Ω) : Prop := (∀ s z, ε (T.af (h s) z) = s.1 (ε z)) ∧ ∀ z, (∀ s ∈ h.ker, s.1 z = z) ↔ ∃ w, ε w = z
variable [Pf Q]
theorem exists_surface_tower_genus (p2 : p ≠ 2) (G : HyperbolicCurves.IsProPCurveGroup p C h) : ∃ (g n : ℕ) (S : CuspidalExtension.ProPSurfaceGroup p g n Q) (V : _) (T : _) (ε : _), brM h S V ∧ brT h T ε ∧ ProPGrothendieck.IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) g := by
  classical
  obtain ⟨S, mS, gr⟩ := exists_finset_places_surfaceGroup G
  obtain ⟨cv, hc, hs, hk⟩ := G
  obtain ⟨g, gn⟩ := exists_genus_of_Cv cv
  obtain ⟨_, _, _, rfl⟩ := id gn
  have := cv.2.2.2.1
  have := isGalois_of_isAlgebraic₂ (M := M)
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  let D : CuspidalExtension.FunctionFieldGaloisData := { k := Qb p, M := M, Ω := Ω, L := M, kp := fun γ c => ⟨c, γ.commutes _⟩ }
  obtain ⟨e⟩ := MarkedSurfaceGroups.nonempty_algebraicClosure_algEquiv M Ω
  obtain ⟨T, ι, μ, t1, t2, -⟩ := MarkedSurfaceGroups.exists_tower_isRamifiedOnlyAtMarks (maxProPQuotient_comp_autCongr e gr)
  let b : Fin S.card → Place (Qb p) M := fun c => S.equivFin.symm c
  have bi : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have bs : ∀ V, V ∈ S ↔ ∃ c, b c = V := fun V => ⟨fun o => ⟨S.equivFin ⟨V, o⟩, by simp [b]⟩, fun ⟨c, o⟩ => o ▸ (S.equivFin.symm c).2⟩
  obtain ⟨⟨ε, hε⟩, -, gx⟩ := CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M Ω S
  choose O hO using fun c => (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) M Ω ε (b c) hε).1
  choose ν hν using fun c => (gx Q _ gr).2 ε hε _ _ (hO c)
  obtain ⟨pro, α, α', y, cj, pre, -⟩ := CurveSurfaceGroup.curveGroupMarkedType_holds p p2 M Ω Q _ S ε _ b _ gr hε ⟨bi, bs, fun c => ⟨_, ⟨_, hν c⟩, .refl _⟩⟩
  choose c hy using fun i => ((CuspidalExtension.padicPowersInProPGroups_holds p).2.2 Q (CuspidalExtension.Pp_of_proP pro) (y i)).exists
  obtain rfl : (fun i => c i (ofAdd 1)) = y := funext hy
  have : ∀ i, ∃ U : ValuationSubring Ω, U.comap (algebraMap M Ω) = (b i).1 ∧ IsPlaceTrivialOnConstants (Qb p) U ∧ AbsoluteGenusZero.InertiaImage h U = Set.range (c i) := fun i => by
    obtain ⟨w, hw⟩ := isConj_iff.1 (cj i)
    obtain ⟨w, rfl⟩ := gr.2.1 w
    obtain ⟨U, u⟩ := exists_nuO_conj (C := D) (hν i) w
    have v : IsPlaceTrivialOnConstants (Qb p) (Ω := Ω) U := place_of_algebraMap_mem_of_ne_top (fun c => u.1.1.ge ((b i).2.1 c)) fun t => (b i).2.2 (u.1.1.symm.trans (by rw [t]; rfl))
    refine ⟨U, u.1.1, v, .trans (Set.ext fun q => (mem_Iv_iff_exists_stabilizer cv v q).trans ?_) (image_inertia_eq_range_oneParameter (C := D) (CuspidalExtension.Pp_of_proP pro) gr.1 hε u (c i).toMonoidHom (c i).continuous
      (hw.symm.trans (by rw [← map_inv, ← map_mul, ← map_mul])))⟩
    exact ⟨fun o => o.elim fun s a => ⟨s.1, ⟨u.1.1, fun z => (a.1 z).symm⟩, a.2⟩, fun o => o.elim fun s a => ⟨⟨s, algEquiv_mem_geometricGroup s⟩, fun z => (a.1.2 z).symm, a.2⟩⟩
  choose U u1 u2 u3 using this
  have ob := (place_comap_and_exists_conj ⊤ isClosed_univ M.val forall_top_fixed_iff_mem_range_val).2
  have sj : ∀ s : Ge M, ∃ γ, (MonoidHom.id _).codRestrict (Ge M) algEquiv_mem_geometricGroup (e.autCongr γ) = s := fun s => ⟨e.autCongr.symm s.1, Subtype.ext (e.autCongr.apply_symm_apply _)⟩
  refine ⟨_, _, ⟨α, α', c, CuspidalExtension.Pp_of_proP pro, pre.1, pre.2⟩, U, T, (e.restrictScalars (Qb p)).toAlgHom.comp ι, ⟨fun i => ⟨u2 i, u3 i, fun j o => bi (Subtype.ext ?_)⟩, fun W w => ?_⟩, ⟨fun s z => ?_, fun z => ?_⟩,
    ((genusBasicProperties_holds (Qb p) M _ _ gn).1 (.refl _) μ.toRingEquiv μ.commutes _).2 rfl⟩
  · rw [← u1, ← u1]
    exact SetLike.ext fun z : M => (o z z.2).symm
  · by_cases m : W.comap (algebraMap M Ω) ∈ C
    · obtain ⟨i, o⟩ := (bs _).1 ((mS ⟨_, SurfaceActionLimitTower.A.place_algebraMap_mem (ob W w).1, (ob W w).1.1⟩).2 m)
      obtain ⟨s, -, l⟩ := (ob _ (u2 i)).2 W w (SetLike.ext_iff.1 ((u1 i).trans (congrArg Subtype.val o)))
      exact .inr ⟨i, s, l⟩
    · refine .inl (Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, fun x _ => by simp, map_one h⟩, ?_⟩)
      rintro _ ⟨s, l, rfl⟩
      exact hk.ge (Subgroup.mem_sInf.2 fun X o => o.2.2.2 W w m s l)
  · obtain ⟨γ, rfl⟩ := sj s
    exact congrArg e ((t1 γ z).trans (congrArg γ (e.symm_apply_apply _).symm))
  · obtain ⟨z, rfl⟩ := e.surjective z
    refine .trans ⟨fun o γ k => e.injective (.trans ?_ (o _ k)), fun o s k => ?_⟩ ((t2 z).symm.trans (exists_congr fun w => e.injective.eq_iff.symm))
    · exact congrArg (fun y => e (γ y)) (e.symm_apply_apply z).symm
    · obtain ⟨γ, rfl⟩ := sj s
      exact congrArg e ((congrArg γ (e.symm_apply_apply z)).trans (o γ k))
theorem genus_eq_one_and_cusps_ne_zero {g n : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p g n Q} {V} (G : HyperbolicCurves.IsProPCurveGroup p C h) {x y : Q} (ne : x * y ≠ y * x) (m : brM h S V) (g1 : G1 M) : g = 1 ∧ n ≠ 0 := by
  obtain ⟨cv, hc, hs, hk⟩ := G
  have := cv.2.2.2.1
  have := compactSpace_geometricGroup₂ (M := M)
  have : g = 1 := by
    rcases g with _ | _ | g
    · refine (g1.1 (eq_top_iff.2 fun s _ => Subgroup.mem_sInf.2 fun U ⟨u1, u2, u3, u4⟩ => ?_)).elim
      rw [← Subgroup.comap_map_eq_self (f := h) (H := U) (hk.trans_le (sInf_le ⟨u1, u2, u3, fun W w _ => u4 W w id⟩))]
      refine CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ S (U.map h) ((U.isClosed_of_isOpen u2).isCompact.image hc).isClosed (·.elim0) (·.elim0) (fun i => ?_) _
      obtain ⟨t, l, e⟩ := (m.1 i).2.1.ge ⟨ofAdd 1, rfl⟩
      exact ⟨t, u4 _ (m.1 i).1 id t l, e⟩
    · rfl
    obtain ⟨t, t1, -, t2⟩ := (CuspidalExtension.surfaceUniversalProperty_holds p _ n Q S Q S.pro (Fin.cons x fun _ => y) (fun _ => 1) (fun _ => 1) (by simp [CuspidalExtension.rel])).exists
    have t3 : ∀ i a, t (S.c i a) = 1 := fun i => DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (t.toMonoidHom.comp (S.c i).toMonoidHom) 1 (t.continuous.comp (S.c i).continuous) continuous_const (t2 i))
    obtain ⟨u, e⟩ := hs (S.a 0)
    obtain ⟨v, f⟩ := hs (S.a 1)
    have : t (h ⁅u, v⁆) = 1 := Nu_le_comap_of_Iv_subset S.pro hc hs t.toMonoidHom.ker (isClosed_eq t.continuous continuous_const) (fun W w _ q l => show t q = 1 by
      obtain o | ⟨i, s, o⟩ := m.2 W w
      · rw [o.le l, map_one]
      · rw [iv_eq_conj_image s o, (m.1 i).2.1] at l
        obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := l
        simp [t3]) (g1.2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)))
    rw [map_commutatorElement, map_commutatorElement, e, f, t1, t1, commutatorElement_eq_one_iff_mul_comm] at this
    exact (ne this).elim
  have k := MarkedSurfaceGroups.three_le_two_mul_genus_add_of_noncomm S (u := x) (v := y) fun o => ne (commutatorElement_eq_one_iff_mul_comm.1 o)
  omega
end ProPGrothendieck.CurveTowers.A.P
