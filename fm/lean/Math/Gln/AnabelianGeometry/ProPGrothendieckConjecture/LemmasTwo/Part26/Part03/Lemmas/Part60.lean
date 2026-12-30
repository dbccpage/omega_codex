import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part58
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part59

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Filter Topology Function ProPGrothendieck.CurveTowers IntermediateField
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_openSubgroup_inducing_on_inner {P E : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (zc : Subgroup.center P = ⊥)
    (k : E →* MulAut P) (kc : Continuous fun z : E × P => k z.1 z.2) {O : Subgroup P} (o : IsOpen (O : Set P)) : ∃ (R : OpenSubgroup E) (N : OpenSubgroup P),
    (∀ e, (∀ y, y⁻¹ * k e y ∈ N) → e ∈ R) ∧ ∀ e x, (∀ y, k e y = x * y * x⁻¹) → (e ∈ R ↔ x ∈ O) := by
  obtain ⟨N, hN⟩ := exists_openNormal_centre_le zc o
  have := N.isNormal'
  let q := QuotientGroup.mk' N.toSubgroup
  let R : Subgroup E :=
    { carrier := {e | ∃ o ∈ O, ∀ y, q (k e y) = q o * q y * (q o)⁻¹}
      one_mem' := ⟨1, one_mem _, fun y => by simp⟩
      mul_mem' := fun {a b} ⟨s, s1, s2⟩ ⟨t, t1, t2⟩ => ⟨s * t, mul_mem s1 t1, fun y => by rw [map_mul, MulAut.mul_apply, s2, t2, map_mul]; group⟩
      inv_mem' := fun {a} ⟨s, s1, s2⟩ => ⟨s⁻¹, inv_mem s1, fun y => by
        have := s2 (k a⁻¹ y)
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
        rw [this, map_inv q]; group⟩ }
  have nr : ∀ e, (∀ y, y⁻¹ * k e y ∈ N.toOpenSubgroup) → e ∈ R := fun e a => ⟨1, one_mem _, fun y => by
    rw [map_one, one_mul, inv_one, mul_one]; exact (QuotientGroup.eq.2 (a y)).symm⟩
  refine ⟨⟨R, Subgroup.isOpen_of_mem_nhds R (g := 1) ((isCompact_univ.eventually_forall_of_forall_eventually (P := fun e y => y⁻¹ * k e y ∈ N.toOpenSubgroup) fun y _ =>
      (N.isOpen.preimage (continuous_snd.inv.mul kc)).mem_nhds (by simp)).mono fun e a => nr e fun y => a y trivial)⟩, N.toOpenSubgroup, nr, fun e x a => ⟨fun m => ?_, fun m => ⟨x, m, fun y => by simp [a]⟩⟩⟩
  obtain ⟨s, s1, s2⟩ := m
  refine (Subgroup.mul_mem_cancel_left O (inv_mem s1)).1 (hN _ fun y => QuotientGroup.eq.1 (show q y = q _ from ?_))
  have := s2 y
  rw [a] at this
  rw [show s⁻¹ * x * y * (s⁻¹ * x)⁻¹ = s⁻¹ * (x * y * x⁻¹) * s by group, map_mul, map_mul, this, map_inv]
  group
theorem exists_field_of_openSubgroup {K κ E : Type} [Field K] [Field κ] [Algebra K κ] [IsGalois K κ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {π : E →* (κ ≃ₐ[K] κ)} (pc : Continuous π) (ps : Surjective π)
    (R : OpenSubgroup E) : ∃ (T : Finset κ) (π' : R.toSubgroup →* (κ ≃ₐ[adjoin K (T : Set κ)] κ)), Continuous π' ∧ Surjective π' ∧ (∀ e y, π' e y = π e y) ∧ ∀ e, (∀ z ∈ T, π e z = z) → ∃ e₀ ∈ R, π e₀ = π e := by
  have := krullTopology_t2 (K := K) (L := κ)
  have o : IsOpen (SetLike.coe (R.toSubgroup.map π)) := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (pc.isClosedMap.isQuotientMap pc ps)).isOpenMap _ R.isOpen
  obtain ⟨L, hL⟩ : ∃ L : IntermediateField K κ, L.fixingSubgroup = R.toSubgroup.map π := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ o⟩⟩
  have : FiniteDimensional K L := (InfiniteGalois.isOpen_iff_finite L).1 (hL ▸ o)
  obtain ⟨T, rfl⟩ := (essFiniteType_iff (K := L)).1 inferInstance
  refine ⟨T, (fixingSubgroupEquiv _).toMonoidHom.comp ((π.comp R.toSubgroup.subtype).codRestrict _ fun e => hL.ge ⟨e, e.2, rfl⟩), e1_cont _ fun t z =>
    ((e1_gal z).comp_continuous (pc.comp continuous_subtype_val)).eventually_eq t, fun s => ?_, fun _ _ => rfl, fun e a => hL.le ((mem_fixingSubgroup_iff _ _).2 ?_)⟩
  · obtain ⟨e, m, a⟩ := hL.le ((fixingSubgroupEquiv _).symm s).2
    exact ⟨⟨e, m⟩, AlgEquiv.ext fun x => AlgEquiv.congr_fun a x⟩
  · exact (adjoin_le_iff.2 a : _ ≤ (RingHom.eqLocusField (π e).toRingEquiv.toRingHom (.id κ)).toIntermediateField (π e).commutes)
theorem primeToPLayers_of_hypotheses (ug : CurvesPositiveChar.UnramifiedCoveringsAreGood) (u0 : CurvesPositiveChar.U0) (lf : LF) : PrimeToPLayers := by
  intro p _ g Ω P _ _ _ _ _ _ _ _ _ M h hp gn mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji pc ps pk lo ng gv mt O cr np
  obtain ⟨S₀, lo⟩ := lo
  obtain ⟨v, gv⟩ := gv
  classical
  obtain ⟨zc, sq⟩ := t1e_sq_holds p g Ω P M h hp gn mc
  have : j.range.Normal := pk ▸ inferInstance
  obtain ⟨k, kc, ke⟩ := e1_kap jc ji
  have kc' : ∀ e, Continuous (k e) := fun e => kc.comp (Continuous.prodMk_right e)
  have kj : ∀ x y, k (j x) y = x * y * x⁻¹ := fun x y => ji (by rw [ke, map_mul, map_mul, map_inv])
  have nO : O.Normal := ⟨fun y m x => kj x y ▸ cr.2 _ (kc' _) y m⟩
  obtain ⟨R, N, nr, jR⟩ := exists_openSubgroup_inducing_on_inner zc k kc cr.1
  replace jR := fun x => jR _ x (kj x)
  have : CharZero κ := ι.charZero
  have : CharZero K := (algebraMap K κ).charZero
  have : IsGalois K κ := {}
  obtain ⟨T, π', pc', ps', pe, pt⟩ := exists_field_of_openSubgroup pc ps R
  have : IsAlgClosure (adjoin K (T : Set κ)) κ := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) _⟩
  obtain ⟨L, f, r, le, hy, mL, re, fe, rr, mc', gl, rk⟩ := exists_curve_of_layer_genus hp gn mc ⟨O, cr.1⟩
  obtain ⟨S₁, near⟩ := exists_finset_acts_trivially_mod_openSubgroup hp gn mc N
  obtain ⟨B, hB⟩ := mc.1.1
  obtain ⟨B', hB'⟩ := mc'.1.1
  obtain ⟨nK, st⟩ := mem_proPKernel_of_commutator_mem hp sq ⟨O, cr.1⟩
  dsimp only at f fe mc' gl rk nK st
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  have : CompactSpace R.toSubgroup := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  let j' : O →* R.toSubgroup := (j.comp O.subtype).codRestrict _ fun x => (jR x).2 x.2
  have ex : ∀ (γ : RingAut Ω) (v v' : Ge M) (t : Ω → Ω), (∀ z, v.1 (γ z) = t z) → (∀ z, v'.1 (γ z) = t z) → v = v' := fun γ v v' t a b =>
    Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => (a z).trans (b z).symm))
  obtain ⟨S₂, lk⟩ := lf p _ Ω O L f hp gl mc' _ κ R.toSubgroup ι j' π' ((jc.comp continuous_subtype_val).subtype_mk _) (fun x y e => Subtype.ext (ji (congrArg Subtype.val e))) pc' ps'
    (Subgroup.ext fun e => ⟨fun m => by
      obtain ⟨x, a⟩ := pk.le (show π e = 1 from AlgEquiv.ext fun y => (pe e y).symm.trans (DFunLike.congr_fun (show π' e = 1 from m) y))
      exact ⟨⟨x, (jR x).1 (a ▸ e.2)⟩, Subtype.ext a⟩, by
      rintro ⟨x, rfl⟩
      exact AlgEquiv.ext fun y => (pe _ y).trans (DFunLike.congr_fun (show π (j x) = 1 from pk.ge ⟨x, rfl⟩) y)⟩)
    ⟨S₀ ∪ S₁ ∪ B', fun γ a b => by
      obtain ⟨e, ⟨g₀, g1, g2⟩, x⟩ := lo γ (fun z m => a z (by simp [m])) b
      obtain ⟨c, hc⟩ := exists_conj_hom_ge hB' γ (fun z m => a z (Finset.mem_union_right _ m)) g1
      refine ⟨⟨e, nr e (mc.2.2.1.forall.2 fun u => ?_)⟩, ⟨g₀, g1, fun y => (congrArg ι (pe _ y)).trans (g2 y)⟩, fun t => ⟨c t, hc t, Subtype.ext ?_⟩⟩
      · obtain ⟨w, w1, w2⟩ := x u
        rw [← ji (w2.trans (ke _ _).symm)]
        exact near γ (fun z m => a z (by simp [m])) u w w1
      · obtain ⟨w, w1, w2⟩ := x (r t)
        show j (f (c t)) = e * j (f t) * e⁻¹
        rw [fe, fe, ex γ (r (c t)) w _ (fun z => by rw [re, re, hc]) w1, w2]⟩
    (by rw [Nat.add_sub_cancel, (Fact.out : p.Prime).dvd_mul]; exact not_or.2 ⟨np, ng⟩)
    ⟨v, gv_of_tame_normal_layer hp gn mc ug u0 (Nat.pos_of_ne_zero fun e => ng (by simp [e])) np le hy mL gl rk gv⟩ (mt_of_layer ji k kc' ke cr.1 (fun _ => rfl) pe mt)
  refine ⟨S₂ ∪ B ∪ T.image fun z => algebraMap _ Ω (ι z), fun γ a e pa => ?_⟩
  obtain ⟨g₀, g1, g2⟩ := pa
  obtain ⟨e₀, m₀, p₀⟩ := pt e fun z m => ι.injective ((algebraMap _ Ω).injective (by rw [g2, ← g1]; exact a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))))
  obtain ⟨s, hs⟩ := pk.le (show π (e * e₀⁻¹) = 1 by rw [map_mul, map_inv, p₀, mul_inv_cancel])
  obtain ⟨q, x⟩ := lk γ (fun z m => a z (by simp [m])) ⟨e₀, m₀⟩ ⟨g₀, g1, fun y => by rw [pe, p₀, g2]⟩
  obtain ⟨c, hc⟩ := exists_conj_hom_ge hB γ (fun z m => a z (by simp [show z ∈ B from m])) g1
  have two := inv_mul_mem_of_commutator_criterion ((MulAut.conj q.1).toMonoidHom.comp (h.comp c)) ((k e₀).toMonoidHom.comp h) (ProPQuotientKernel p O) O (O.comap h) (fun u m => by
    obtain ⟨t, rfl⟩ := rr u m
    obtain ⟨w, w1, w2⟩ := x t
    have := coe_mem_kn (w2 ⟨_, cr.2 _ (kc' e₀) _ m⟩ (Subtype.ext ((ke _ _).trans (by rw [← fe]; rfl))))
    show (q * h (c (r t)) * q.1⁻¹)⁻¹ * k e₀ (h (r t)) ∈ _
    rwa [ex γ (c (r t)) (r w) _ (hc _) (fun z => by rw [re, re, w1]), ← fe w]) (fun y m => by
    obtain ⟨u, a⟩ := mc.2.2.1 (k e₀⁻¹ y)
    exact ⟨u, show h u ∈ O from a ▸ cr.2 _ (kc' _) y m, show k e₀ (h u) = y by rw [a, map_inv]; simp⟩) st
  refine ⟨s * q, fun u => ⟨c u, hc u, fun w e1 => ?_⟩⟩
  rw [ji (e1.trans (ke _ _).symm), ← inv_mul_cancel_right e e₀, ← hs, map_mul, MulAut.mul_apply, kj]
  convert nK.conj_mem _ (two u) s using 1
  show _ = s * ((q * h (c u) * q.1⁻¹)⁻¹ * k e₀ (h u)) * s⁻¹
  group
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
