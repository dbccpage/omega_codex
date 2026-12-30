import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FrobeniusSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.TransferAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open Module Filter Topology ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {r : ℕ} {C : Fin r → IntermediateField Ω F}
variable (p C) in
def cg (i : Fin r) : CurveHomProduct p C →+ Germ (NearIdentityFilter₃ Ω F) ℂ_[p] := .mk' (fun l => ↑((l i).1 ∘ geT (C i))) fun _ _ => rfl
variable (p) in
def cc : ConstantPreservingAutomorphisms Ω F →* AddMonoid.End (Germ (NearIdentityFilter₃ Ω F) ℂ_[p]) where
  toFun a := AddMonoidHom.mk' (·.compTendsto _ (tendsto_conj_nhds_constantPreserving a)) fun x y => x.inductionOn₂ y fun _ _ => rfl
  map_one' := AddMonoidHom.ext fun x => x.inductionOn fun f => congrArg Germ.ofFun (funext fun u => congrArg f (by simp))
  map_mul' _ _ := AddMonoidHom.ext fun x => x.inductionOn fun f => congrArg Germ.ofFun (funext fun u => congrArg f (by simp [mul_assoc]))
theorem cc_mul (a b : ConstantPreservingAutomorphisms Ω F) (x) : cc p (a * b) x = cc p a (cc p b x) := by rw [map_mul]; rfl
def ActsOnGermsBySumsOver (g : RingAut Ω) (E : End ℂ_[p] (CurveHomProduct p C)) : Prop := ∃ (I : Type) (_ : Fintype I) (q : I → Fin r → ℕ) (i : I → Fin r) (b : I → ConstantPreservingAutomorphisms Ω F), (∀ t, (b t).1.2 = g) ∧ ∀ l k, cg p C k (E l) = ∑ t, q t k • cc p (b t) (cg p C (i t) l)
theorem ActsOnGermsBySumsOver.mul {g g'} {E E' : End ℂ_[p] (CurveHomProduct p C)} : ActsOnGermsBySumsOver g E → ActsOnGermsBySumsOver g' E' → ActsOnGermsBySumsOver (g * g') (E * E') := fun ⟨I, _, q, i, b, u, v⟩ ⟨I', _, q', i', b', u', v'⟩ => ⟨I × I', inferInstance, fun t k => q t.1 k * q' t.2 (i t.1), (i' ·.2), fun t => b t.1 * b' t.2,
  fun t => by simp [u, u'], fun l k => by simp only [End.mul_apply, v, v', map_sum, map_nsmul, Finset.smul_sum, Fintype.sum_prod_type, mul_smul, cc_mul]⟩
variable [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed F] (cv : ∀ i, Cv (C i) ∅)
include cv
theorem eventually_exists_mem_nhds_one_agree (i) {N : Set (Ge (C i))} (h : N ∈ 𝓝 1) : ∀ᶠ u in NearIdentityFilter₃ Ω F, ∃ v ∈ N, ∀ z, u.1.1 z = v.1 z := by
  obtain ⟨s, hs, e⟩ := (mem_nhds_subtype _ _ _).1 h
  obtain ⟨J, hJ⟩ := exists_finset_fixing_subset_of_mem_nhds hs
  filter_upwards [ge_ev (cv i).1, (J.eventually_all (l := NearIdentityFilter₃ Ω F) (p := fun z u => u.1.1 z = z)).2 fun z _ => mem_inf_of_left (mem_iInf_of_mem z fun _ h => h)] with u ⟨v, a⟩ b
  exact ⟨v, e (hJ _ fun z m => (a z).symm.trans (b z m)), a⟩
omit cv in
theorem additive_map_pow₂ {G : Type} [Group G] {m : G → ℂ_[p]} (h : ∀ x y, m (x * y) = m x + m y) (v) (n : ℕ) : m (v ^ n) = n * m v := n.rec (by simpa using h 1 1) fun n i => by rw [pow_succ, h, i]; push_cast; ring
theorem curve_classes_ext {l l' : CurveHomProduct p C} (h : ∀ k, cg p C k l = cg p C k l') : l = l' := funext fun k => Subtype.ext (funext fun v => by
  have := (cv k).2.2.2.1
  obtain ⟨n, e⟩ := ((ge_lim v).eventually (Germ.coe_eq.1 (h k))).exists
  simp only [Function.comp, groupElement_eq_of_apply_eq (u := geS _) fun _ => rfl, additive_map_pow₂ (mem_hc_of_mem_span _).2.1] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) e)
theorem cc_cg_congr_of_eqOn {i} {a a' : ConstantPreservingAutomorphisms Ω F} (h : ∀ z ∈ C i, a.1.1 z = a'.1.1 z) (l : CurveHomProduct p C) : cc p a (cg p C i l) = cc p a' (cg p C i l) := by
  obtain ⟨w, e⟩ := ge_fix (C := C i) (a'⁻¹ * a).1.1 fun z m => a'.1.1.symm_apply_eq.2 (h z m)
  rw [← mul_inv_cancel_left a' a, cc_mul]
  refine congrArg (cc p a') (Germ.coe_eq.2 ((ge_ev (cv i).1).mono fun u ⟨v, o⟩ => ?_))
  exact (congrArg (l i).1 (groupElement_eq_of_apply_eq (v := w⁻¹ * v * w⁻¹⁻¹) fun z => (a'⁻¹ * a).1.1.symm_apply_eq.2 ((o _).trans ((congrArg v.1 (e z)).trans ((w.1.apply_symm_apply _).symm.trans (e _).symm))))).trans ((hc_apply_conj (mem_hc_of_mem_span _) ..).trans (congrArg _ (groupElement_eq_of_apply_eq o).symm))
theorem cg_apply_eq_cc_cg_of_sy {g σ a} {ρ : End ℂ_[p] (CurveHomProduct p C)} (h : IsCurvePermutingAction C g σ a ρ) (i) {b : ConstantPreservingAutomorphisms Ω F} (e : b.1.1 = a i) (l) : cg p C (σ i) (ρ l) = cc p b (cg p C i l) := Germ.coe_eq.2 ((ge_ev (cv (σ i)).1).mono fun u ⟨v, o⟩ => by
  obtain ⟨w, q⟩ := MotivicMarkedExtensions.exists_intertwining_geometric_element h i v
  exact (congrArg _ (groupElement_eq_of_apply_eq o)).trans (((h i).2.2 l w v q).trans (congrArg _ (groupElement_eq_of_apply_eq fun z => b.1.1.symm_apply_eq.2 ((o _).trans (e ▸ q z))).symm)))
theorem cg_eq_of_transfer_formula {i j} {a : F ≃ₐ[Ω] F} {N : OpenNormalSubgroup (Ge (C j))} [Fintype (_ ⧸ N.toSubgroup)] {f : N → Ge (C i)} (h : ∀ u z, (f u).1 (a z) = a (u.1.1 z)) {b : ConstantPreservingAutomorphisms Ω F} (e : b⁻¹.1.1 = a) {l w : CurveHomProduct p C}
    (k : ∀ u : N, (w j).1 u = ∑ᶠ t : Ge (C j) ⧸ N.toSubgroup, (l i).1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u))) : cg p C j w = ∑ t : _ ⧸ N.toSubgroup, cc p ((geS t.out)⁻¹ * b) (cg p C i l) := by
  refine (Germ.coe_eq.2 ?_).trans (map_sum (Germ.coeAddHom _) (fun (t : _ ⧸ N.toSubgroup) u => (l i).1 (geT _ (((geS t.out)⁻¹ * b)⁻¹ * u * ((geS t.out)⁻¹ * b)))) _)
  filter_upwards [eventually_exists_mem_nhds_one_agree cv j (N.isOpen.mem_nhds N.toSubgroup.one_mem)] with u ⟨v, m, o⟩
  rw [Function.comp, groupElement_eq_of_apply_eq o, k ⟨v, m⟩, finsum_eq_sum_of_fintype, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => congrArg _ (groupElement_eq_of_apply_eq (a.surjective.forall.2 fun z => ?_)).symm
  have : ∀ z, a z = b.1.1.symm z := fun z => (DFunLike.congr_fun e z).symm
  rw [h, this, this]
  exact congrArg b.1.1.symm (congrArg t.out.1 ((o _).trans (congrArg v.1 (congrArg t.out.1.symm (b.1.1.apply_symm_apply z)))))
theorem rp_one_of_mem_co {E} (h : E ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C) : ActsOnGermsBySumsOver 1 E := by
  obtain ⟨i, j, a, N, f, h1, h2⟩ := h
  have := (cv j).2.2.2.1
  have : CompactSpace (Ge (C j)) := compactSpace_geometricGroup₂
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (_ ⧸ N.toSubgroup)
  refine ⟨_, this, fun _ => Pi.single j 1, fun _ => i, fun t => (geS t.out)⁻¹ * ⟨(a.toRingEquiv, 1), a.commutes⟩⁻¹, fun _ => rfl, fun l k => ?_⟩
  obtain rfl | n := eq_or_ne k j
  · simpa only [Pi.single_eq_same, one_smul] using cg_eq_of_transfer_formula cv h1 rfl (h2 l).2
  simp only [Pi.single_eq_of_ne n, zero_smul, Finset.sum_const_zero]
  exact congrArg (fun x => ((x.1 ∘ geT (C k) : _ → _) : Germ (NearIdentityFilter₃ Ω F) ℂ_[p])) ((h2 l).1 k n)
theorem exists_transfer_end {i j} (a : F ≃ₐ[Ω] F) (N : OpenNormalSubgroup (Ge (C j))) (f : N → Ge (C i)) (h : ∀ u z, (f u).1 (a z) = a (u.1.1 z)) : ∃ B : End ℂ_[p] (CurveHomProduct p C), ∀ l, (∀ k ≠ j, B l k = 0) ∧
    ∀ u : N, (B l j).1 u = ∑ᶠ t : Ge (C j) ⧸ N.toSubgroup, (l i).1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u)) := by
  have := (cv j).2.2.2.1
  have : CompactSpace (Ge (C j)) := compactSpace_geometricGroup₂
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (_ ⧸ N.toSubgroup)
  have i0 : (N.toSubgroup.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  let b : ConstantPreservingAutomorphisms Ω F := ⟨(a.toRingEquiv, 1), a.commutes⟩⁻¹
  have e : ∀ u : N, geT (C i) (b⁻¹ * geS u.1 * b) = f u := fun u => groupElement_eq_of_apply_eq (a.surjective.forall.2 fun z => (congrArg (a <| u.1.1 ·) (a.symm_apply_apply z)).trans (h u z).symm)
  have fm : ∀ u v, f (u * v) = f u * f v := fun u v => Subtype.ext (AlgEquiv.ext (a.surjective.forall.2 fun z => by simp [h]))
  have k : ∀ l : CurveHomProduct p C, ∃ m ∈ AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C j) ∅ p : Set (Ge (C j))), ∀ u : N, m u = ∑ t : _ ⧸ N.toSubgroup, (l i).1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u)) := fun l => by
    obtain ⟨l1, l2, l3⟩ := mem_hc_of_mem_span (l i)
    obtain ⟨m, m1, m2, m3⟩ := exists_transfer_additive_map N.toSubgroup (N.isOpen.mem_nhds N.toSubgroup.one_mem) (φ := fun u => (l i).1 (geT _ (b⁻¹ * geS u * b))) (fun x c y d => by rw [e ⟨x, c⟩, e ⟨y, d⟩, ← l2, ← fm, ← e]; rfl)
      ((l1.tendsto' 1 0 (l3 1 (one_mem _))).comp (Tendsto.comp (g := geT _) (y := NearIdentityFilter₃ _ _) (fun s o => mem_map.2 <| mem_of_superset (eventually_exists_mem_nhds_one_agree cv i o) fun u ⟨v, a, b⟩ => show geT _ u ∈ s by rwa [groupElement_eq_of_apply_eq b]) ((tendsto_conj_nhds_constantPreserving b).comp (tendsto_groupElement_nhds _))))
    replace m3 : ∀ u : N, m u = ∑ t : _ ⧸ N.toSubgroup, (l i).1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u)) := fun u => (m3 u u.2).trans (Fintype.sum_equiv (.inv _) _ _ fun t => by
      have o : t.out⁻¹ * t⁻¹.out⁻¹ ∈ N.toSubgroup := (QuotientGroup.eq_one_iff _).1 (by simp)
      have := e (⟨_, o⟩ * MulAut.conjNormal (H := N.toSubgroup) t⁻¹.out u * ⟨_, o⟩⁻¹)
      rw [fm, fm, show f _⁻¹ = _ from map_inv (MonoidHom.mk' f fm) _] at this
      exact (congrArg (l i).1 ((congrArg (geT _ <| b⁻¹ * geS · * b) (by simp [mul_assoc])).trans this)).trans (hc_apply_conj (mem_hc_of_mem_span _) ..))
    refine ⟨m, ⟨m1, m2, fun x o => eq_zero_of_forall_norm_lt fun ε e => ?_⟩, m3⟩
    obtain ⟨U, u1, u2, u3, u⟩ := exists_open_normal_subgroup_norm_lt m1 m2 e
    refine (u x).1 (Subgroup.mem_sInf.1 o U ⟨u1, u2, u3, fun V v _ s w => (u s).2 ?_⟩)
    refine (norm_eq_zero.2 ((mul_eq_zero.1 ((additive_map_pow₂ m2 s _).symm.trans ((m3 ⟨_, N.toSubgroup.pow_index_mem s⟩).trans (Finset.sum_eq_zero fun q _ => ?_)))).resolve_left i0)).trans_lt e
    obtain ⟨W, c, d⟩ := exists_place_conj_valuation_sub_lt_one v ((geS q.out)⁻¹ * b) _ (valuation_pow_apply_sub_lt_one V s.1.toRingEquiv w N.toSubgroup.index)
    refine l3 _ (Subgroup.mem_sInf.2 fun U o => o.2.2.2 W c (by simp) _ fun x o => ?_)
    convert d x o using 3
    rw [← a.apply_symm_apply x, h, a.apply_symm_apply, show s.1.toRingEquiv ^ _ = _ from (map_pow (MulSemiringAction.toRingAut (F ≃ₐ[C j] F) F) ..).symm]; rfl
  choose m m1 m2 using k
  have x : ∀ {v w : Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C j) ∅ p : Set (Ge (C j))))}, (∀ u : N, v.1 u = w.1 u) → v = w := fun o => Subtype.ext (funext fun u => mul_left_cancel₀ i0
    ((additive_map_pow₂ (mem_hc_of_mem_span _).2.1 ..).symm.trans ((o ⟨_, N.toSubgroup.pow_index_mem u⟩).trans (additive_map_pow₂ (mem_hc_of_mem_span _).2.1 ..))))
  exact ⟨.single _ _ j ∘ₗ ⟨⟨fun l => ⟨m l, Submodule.subset_span (m1 l)⟩, fun _ _ => x fun u => by simp [m2, Finset.sum_add_distrib]⟩, fun _ _ => x fun u => by simp [m2, Finset.mul_sum]⟩,
    fun l => ⟨fun k n => Pi.single_eq_of_ne n _, fun u => by simp [m2, finsum_eq_sum_of_fintype]⟩⟩
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem mem_span_co_of_rp_one (Z : Subfield ℂ_[p]) {E} (h : ActsOnGermsBySumsOver 1 E) : E ∈ Submodule.span Z (AbsoluteGenusZero.CurveCorrespondenceOperators p C) := by
  obtain ⟨I, _, q, i, b, u, v⟩ := h
  have := fun k => (cv k).2.2.2.1
  have : ∀ k, CompactSpace (Ge (C k)) := fun k => compactSpace_geometricGroup₂
  have : ∀ k, IsGalois (C k) F := fun k => isGalois_of_isAlgebraic₂
  have k : ∀ k, ∃ N : OpenNormalSubgroup (Ge (C k)), ∀ s : N, ∀ t, ∃ w : Ge (C (i t)), ∀ z, ((b t)⁻¹ * geS s.1 * b t).1.1 z = w.1 z := fun k => by
    have : TotallySeparatedSpace (F ≃ₐ[C k] F) := ⟨krullTopology_isTotallySeparated⟩
    obtain ⟨s, s1, s2, s3⟩ := mem_nhds_iff.1 (eventually_all.2 fun t => ((tendsto_conj_nhds_constantPreserving (b t)).comp (tendsto_groupElement_nhds (C k))).eventually (ge_ev (cv (i t)).1))
    exact (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s2 s3).imp fun N o s => s1 (o s.2)
  choose N f hf using k
  let a : I → F ≃ₐ[Ω] F := fun t => .ofRingEquiv (f := (b t)⁻¹.1.1) fun c => ((b t)⁻¹.2 c).trans (by simp [u])
  have h : ∀ k t s z, (f k s t).1 (a t z) = a t (s.1.1 z) := fun k t s z => (hf ..).symm.trans (congrArg (a t <| s.1.1 ·) ((b t).1.1.apply_symm_apply z))
  choose B hB using fun k t => exists_transfer_end (p := p) cv (a t) (N k) (f k · t) (h k t)
  have := fun k => (N k).toSubgroup.quotient_finite_of_isOpen (N k).isOpen
  have := fun k => Fintype.ofFinite (_ ⧸ (N k).toSubgroup)
  rw [show E = ∑ k, ((N k).toSubgroup.index : ℂ_[p])⁻¹ • ∑ t, q t k • B k t from LinearMap.ext fun l => funext fun k => ?_]
  · exact sum_mem fun k _ => Submodule.smul_mem _ (⟨_, inv_mem (natCast_mem Z _)⟩ : Z) (sum_mem fun t _ => nsmul_mem (Submodule.subset_span (show B k t ∈ AbsoluteGenusZero.CurveCorrespondenceOperators p C from ⟨_, _, _, _, _, h k t, hB k t⟩)) _)
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single k (fun j _ n => by simp [(hB j _ l).1 k n.symm]) (by simp), LinearMap.smul_apply, Pi.smul_apply, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite), Nat.cast_smul_eq_nsmul]
  refine congrFun (curve_classes_ext cv (l := fun k => (N k).toSubgroup.index • E l k) (l' := fun k => (∑ t, q t k • B k t) l k) fun k => show cg p C k ((N k).toSubgroup.index • E l) = cg p C k ((∑ t, q t k • B k t) l) from ?_) k
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_nsmul, fun t => cg_eq_of_transfer_formula cv (h k t) (b := b t) rfl (hB k t l).2, Finset.smul_sum, cc_mul]
  rw [Finset.sum_comm, Subgroup.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun s _ => ?_
  simpa only [v, map_sum, map_nsmul, map_one, AddMonoid.End.coe_one, id] using cc_cg_congr_of_eqOn cv (a := 1) (a' := (geS s.out)⁻¹) (fun z m => (s.out⁻¹.1.commutes ⟨z, m⟩).symm) (E l)
theorem exists_finset_commute_of_rp_one {E : End ℂ_[p] (CurveHomProduct p C)} (h : ActsOnGermsBySumsOver 1 E) : ∃ J : ∀ i, Finset (C i), ∀ (g : RingAut Ω) a ρ, IsCurvePermutingAction C g 1 a ρ → (∀ i, ∀ z ∈ J i, a i z = z) → Commute E ρ := by
  obtain ⟨I, _, q, i, b, u, v⟩ := h
  have := fun k => (cv k).2.2.2.1
  choose T hT using fun k => (cv k).1
  choose J hJ using fun k => exists_finset_algEquiv_inverting (C := C k) (Finset.univ.biUnion T ∪ Finset.univ.biUnion fun t => (T (i t)).image (b t).1.1)
  refine ⟨J, fun g a ρ s o => LinearMap.ext fun l => curve_classes_ext cv fun k => ?_⟩
  choose w hw using fun k => hJ k (a k) (o k)
  let γ : Fin r → ConstantPreservingAutomorphisms Ω F := fun k => geS ⟨w k, algEquiv_mem_geometricGroup _⟩ * ⟨(a k, g), (s k).1⟩
  have y : ∀ k l, cg p C k (ρ l) = cc p (γ k) (cg p C k l) := fun k l => (cg_apply_eq_cc_cg_of_sy cv s k (b := ⟨(a k, g), (s k).1⟩) rfl l).trans (cc_cg_congr_of_eqOn cv (fun z m => ((w k).commutes ⟨_, ((s k).2.1 z).2 m⟩).symm) l)
  simp only [End.mul_apply, y, v, map_sum, map_nsmul, ← cc_mul]
  refine Finset.sum_congr rfl fun t _ => congrArg _ (cc_cg_congr_of_eqOn cv (fun z m => ringAut_eq_of_mem_adjoin (k' := Ω) _ _ (T (i t)) (fun z m => ?_) (fun c => ((b t * γ _).2 c).trans (.trans (by simp [u, γ, geS]) ((γ k * b t).2 c).symm)) z (hT _ ▸ m)) l)
  exact (congrArg (b t).1.1 (hw _ z (by simpa using .inl ⟨_, m⟩))).trans (hw k _ (by simpa using .inr ⟨t, z, m, rfl⟩)).symm
end ProPGrothendieck.MonodromyTensorLemmas.V
