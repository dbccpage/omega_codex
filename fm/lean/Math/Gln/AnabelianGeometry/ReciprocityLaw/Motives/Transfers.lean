import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part04

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
open Module Filter Function IntermediateField ProPGrothendieck ProPGrothendieck.FreeCase ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.MotivicMarkedExtensions.ProPCurves ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I

theorem map_sum_zsmul {ι A B : Type*} [Fintype ι] [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (μ : ι → ℤ) (x : ι → A) : f (∑ t, μ t • x t) = ∑ t, μ t • f (x t) := by
  simp only [map_sum, map_zsmul]

variable {p : ℕ} [hp : Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
  [CharZero k] [IsAlgClosed F]
variable {r : ℕ} {C : Fin r → IntermediateField k F} (cv : ∀ i, Cv (C i) ∅) (m : Nonempty (k →+* PadicAlgCl p)) {b : ∀ C : IntermediateField k F, PadicH1OfSubfield p C →+ FW.To k C}
  (k0 : ∀ (L L' : Type) [Field L] [Algebra k L] [Field L'] [Algebra k L'] (e : L →ₐ[k] L'), FW.Fn k L → FW.Fn k L' → ∃ U, Up (k := k) e.toRingHom U)
  (k1 : ∀ (C X : IntermediateField k F) (a : F ≃ₐ[k] F) (e : C →ₐ[k] X) U, Cv C ∅ → Cv X ∅ → (∀ z : C, a z = e z) → Up e.toRingHom U → ∃ d ≠ (0 : ℕ), ∀ v v', CarriesFunctionTo a v.1 v'.1 → U (b X v') = d • (b C v).1)
  {𝒮 : AddSubgroup (End ℚ_[p] (∀ i, PadicH1OfSubfield p (C i)))} (mem : ∀ N ∈ CorrespondenceEndomorphisms p C, N ∈ 𝒮)
  (div : ∀ (c d : ℕ), ∀ N ∈ 𝒮, ((c : ℚ_[p]) / d) • N ∈ 𝒮)
include cv m k0 k1 mem div

set_option maxHeartbeats 1600000 in
theorem exists_transfer {i j X} (cx : Cv X ∅) (l : C i ≤ X) (e : C j →ₐ[k] X) {U} (u : Up e.toRingHom U) {R : PadicH1OfSubfield p (C i) →ₗ[ℚ_[p]] PadicH1OfSubfield p X} (hR : ∀ v, CarriesFunctionTo id v.1 (R v).1) : ∃ N ∈ 𝒮, ∀ v, (∀ n ≠ j, N v n = 0) ∧ (b _ (N v j)).1 = U (b X (R (v i))) := by
  classical
  have := (cv j).2.2.2.1
  have : CompactSpace (Ge (C j)) := compactSpace_geometricGroup₂
  have := isAlgebraic_fieldRange_of_trdeg_eq_one (cv j) (X.val.comp e) ((trdeg_eq_of_isAlgebraic_intermediate (C j)).symm.trans (cv j).2.1)
  obtain ⟨α, a⟩ := exists_ringAut_extending₂ (cv j) (X := (X.val.comp e).fieldRange) (AlgEquiv.ofInjectiveField _).toRingEquiv
  obtain ⟨α, a⟩ : ∃ α : F ≃ₐ[k] F, ∀ z : C j, α z = e z := ⟨.ofRingEquiv (f := α) fun c => (a (algebraMap k _ c)).trans ((X.val.comp e).commutes c), a⟩
  obtain ⟨W, w, o, q⟩ := eventually_nhds_iff.1 ((tendsto_groupElement_nhds (C j)).eventually ((tendsto_conj_nhds_constantPreserving (⟨(α.toRingEquiv, 1), α.commutes⟩ : ConstantPreservingAutomorphisms k F)⁻¹).eventually (ge_ev (cv i).1)))
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o q
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Ge (C j) ⧸ N.toSubgroup)
  choose f hf using fun u : N => w _ (n u.2)
  replace hf u z : (f u).1 (α z) = α (u.1.1 z) := (hf ..).symm.trans (congrArg (α <| u.1.1 ·) (α.symm_apply_apply z))
  obtain ⟨B, hB⟩ := exists_end_of_correspondence (p := p) cv ⟨i, j, α, N, f, hf⟩
  obtain ⟨φ, φ1⟩ := Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := ℂ_[p]))
  obtain ⟨T, t1, t2⟩ : ∃ T : End ℚ_[p] (∀ i, PadicH1OfSubfield p (C i)), (∀ v, ∀ n ≠ j, T v n = 0) ∧ ∀ v (u : N), (T v j).1 u = ∑ t : Ge (C j) ⧸ N.toSubgroup, (v i).1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u)) :=
    ⟨.pi fun n => (dn _ φ ∘ₗ .proj n ∘ₗ B.restrictScalars _ ∘ₗ .pi fun i => up _ ∘ₗ .proj i).codRestrict _ fun v => let ⟨_, _, _, _, _, h⟩ := g_dn (cv n) completeCurveMapsFreeValues_holds m; (h _ (hasTopPowerWeightCofinally_of_mem_span _)).2 φ,
      fun v n o => Subtype.ext ((congrArg (dn _ φ) ((hB _).1 n o)).trans (map_zero _)), fun v u => (congrArg φ ((hB _).2 u)).trans (by simp [finsum_eq_sum_of_fintype, up, φ1])⟩
  obtain ⟨s, hs, z⟩ := (mem_nhds_subtype _ _ _).1 (N.isOpen.mem_nhds N.toSubgroup.one_mem)
  obtain ⟨Z, hZ⟩ := exists_finset_fixing_subset_of_mem_nhds hs
  obtain ⟨J, hJ⟩ := cx.1
  let β (t : Ge (C j) ⧸ N.toSubgroup) := (α * t.out.1.restrictScalars k)⁻¹
  obtain ⟨Y, cy, y1, y2, y3⟩ : ∃ Y : IntermediateField k F, Cv Y ∅ ∧ C j ≤ Y ∧ (∀ z ∈ Z, z ∈ Y) ∧ ∀ t, ∀ z ∈ X, β t z ∈ Y := ⟨_, cv_sup_adjoin_finset (cv j) (Z ∪ Finset.univ.biUnion fun t => J.image (β t)), le_sup_left, fun z o => le_sup_right (a := C j) (subset_adjoin _ _ (by simp [o])),
    fun t z o => map_mem_of_mem_adjoin (β t).toAlgHom (fun z o => le_sup_right (a := C j) (subset_adjoin _ _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ o⟩)))) z (hJ.ge o)⟩
  let ε t : X →ₐ[k] Y := ((β t).toAlgHom.comp X.val).codRestrict Y.toSubalgebra fun z => y3 t z z.2
  choose V hV using fun t => k0 _ _ (ε t) (correspondenceSpan_f cx) (correspondenceSpan_f cy)
  choose d d0 d1 using fun t => k1 _ _ (β t) _ _ cx cy (fun _ => rfl) (hV t)
  choose S hS using fun t => exists_linearMap_moving_classes (p := p) cx cy ⟨((β t).toRingEquiv, 1), (β t).commutes⟩ (y3 t)
  obtain ⟨V', hV'⟩ := k0 _ _ (inclusion y1) (correspondenceSpan_f (cv j)) (correspondenceSpan_f cy)
  obtain ⟨c, -, c1⟩ := k1 _ _ 1 _ _ (cv j) cy (fun _ => rfl) hV'
  have key v : c • (b _ (T v j)).1 = (∑ t, d t) • U (b X (R (v i))) := by
    rw [← c1 _ (∑ t, S t (R (v i))) fun x y o => ?_, map_sum, AddSubgroup.val_finsetSum, map_sum, Finset.sum_smul]
    · exact Finset.sum_congr rfl fun t _ => by rw [up_c u (hV t) hV' (RingHom.ext fun z => Subtype.ext ((β t).symm_apply_eq.1 ((congrArg α (t.out.1.commutes z)).trans (a z)))), d1 t _ _ (hS t _), map_nsmul]
    have g : x ∈ N := z (hZ _ fun z q => (o z).symm.trans (y.1.commutes ⟨z, y2 z q⟩))
    rw [t2 v ⟨x, g⟩, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => (exists_galois_intertwining_ringAut (β t).toRingEquiv (y3 t) y).elim fun x' q => (hS t _ x' y q).trans (hR _ _ x' (α.surjective.forall.2 fun z => .trans ?_ (hf _ z).symm))
    exact ((β t).symm_apply_eq.2 (q _)).symm.trans (congrArg (α <| t.out.1 ·) ((o _).trans (congrArg (x.1 <| t.out.1.symm ·) (α.symm_apply_apply z))))
  exact ⟨((c : ℚ_[p]) / (∑ t, d t : ℕ)) • T, div _ _ _ (mem _ ⟨⟨i, j, α, N, f, hf⟩, fun v => ⟨t1 v, fun u => (t2 v u).trans (finsum_eq_sum_of_fintype _).symm⟩⟩), fun v => ⟨fun n o => smul_eq_zero_of_right (_ : ℚ_[p]) (t1 v n o),
    congrArg Subtype.val (map_div_smul_eq_of_nsmul_eq (b _) (.proj j ∘ₗ T) ((tr U).comp ((b X).comp (R ∘ₗ .proj i).toAddMonoidHom)) (fun o => d0 1 (Finset.sum_eq_zero_iff.1 o 1 (Finset.mem_univ _))) (fun v => Subtype.ext (key v)) v)⟩⟩

set_option maxHeartbeats 800000 in
theorem exists_combination_of_transfers {i j} {ψ : FW.To k (C i) →+ FW.To k (C j)} (h : FW.Co ψ) : ∃ N ∈ 𝒮, ∀ v, (∀ n ≠ j, N v n = 0) ∧ b _ (N v j) = ψ (b _ (v i)) := by
  classical
  obtain ⟨L, _, _, n, a, c, μ, fL, h⟩ := h
  have := isAlgebraic_fieldRange_of_trdeg_eq_one (cv i) a fL.2
  let : Algebra a.fieldRange F := ((C i).val.comp (AlgEquiv.ofInjectiveField a).symm.toAlgHom).toRingHom.toAlgebra
  let ι : L →ₐ[a.fieldRange] F := IsAlgClosed.lift
  have ι1 (z : C i) : ι (a z) = z := (ι.commutes (AlgEquiv.ofInjectiveField a z)).trans (congrArg Subtype.val ((AlgEquiv.ofInjectiveField a).symm_apply_apply z))
  obtain ⟨J, hJ⟩ := fL.1
  have cx := cv_sup_adjoin_finset (cv i) (J.image ι)
  let ι' : L →ₐ[k] F := ⟨ι, fun x => (congrArg ι (a.commutes x).symm).trans (ι1 _)⟩
  obtain ⟨X, cx, l, ι, ι1⟩ : ∃ X : IntermediateField k F, Cv X ∅ ∧ C i ≤ X ∧ ∃ ι : L →ₐ[k] X, ∀ z : C i, z.1 = ι (a z) := ⟨_, cx, le_sup_left, ι'.codRestrict (toSubalgebra _) fun z =>
    map_mem_of_mem_adjoin ι' (fun z o => le_sup_right (a := C i) (subset_adjoin _ _ (Finset.mem_image_of_mem _ o))) z (hJ.ge trivial), fun z => (ι1 z).symm⟩
  obtain ⟨R, hR⟩ := exists_linearMap_moving_classes (p := p) (cv i) cx 1 l
  obtain ⟨U, u⟩ := k0 _ _ ι fL (correspondenceSpan_f cx)
  obtain ⟨A, a1⟩ := k0 _ _ a (correspondenceSpan_f (cv i)) fL
  obtain ⟨A', a2⟩ := k0 _ _ (ι.comp a) (correspondenceSpan_f (cv i)) (correspondenceSpan_f cx)
  choose G g1 using fun t => k0 _ _ (c t) (correspondenceSpan_f (cv j)) fL
  choose G' g2 using fun t => k0 _ _ (ι.comp (c t)) (correspondenceSpan_f (cv j)) (correspondenceSpan_f cx)
  obtain ⟨d, d0, d1⟩ := k1 _ _ 1 (ι.comp a) _ (cv i) cx ι1 a2
  choose N n1 n2 using fun t => exists_transfer cv m k0 k1 mem div cx l _ (g2 t) hR
  have y v n : (∑ t, μ t • N t) v n = ∑ t, μ t • N t v n := (congrFun (LinearMap.sum_apply ..) n).trans (Finset.sum_apply ..)
  refine ⟨(((1 : ℕ) : ℚ_[p]) / d) • ∑ t, μ t • N t, div _ _ _ (𝒮.sum_mem fun t _ => 𝒮.zsmul_mem (n1 t) _), fun v => ⟨fun n o => smul_eq_zero_of_right (_ : ℚ_[p]) ((y v n).trans (Finset.sum_eq_zero fun t _ => smul_eq_zero_of_right _ ((n2 t v).1 n o))),
    map_div_smul_eq_of_nsmul_eq (b _) (.proj j ∘ₗ ∑ t, μ t • N t) (ψ.comp ((b _).comp (Pi.evalAddMonoidHom _ i))) d0 (fun v => (one_nsmul _).trans ((congrArg (b _) (y v j)).trans ((map_sum_zsmul (b (C j)) μ fun t => N t v j).trans (.trans ?_ (map_nsmul ψ d _))))) v⟩⟩
  exact (h (tr U (b X (R (v i)))) _ (fun t => b _ (N t v j)) ((up_p a1 ..).2 ((d1 _ _ (hR _)).symm.trans (up_c a1 u a2 rfl _))) fun t => (up_p (g1 t) ..).2 ((n2 t v).2.trans (up_c (g1 t) u (g2 t) rfl _))).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Motives
