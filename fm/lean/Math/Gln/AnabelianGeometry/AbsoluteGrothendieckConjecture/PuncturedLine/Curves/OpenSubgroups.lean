import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.PuncturedLineGroup.Cv
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CrossedProductTowers.CP
noncomputable section

theorem exists_continuous_mulEquiv_of_ker_eq {U A B : Type} [Group U] [TopologicalSpace U] [CompactSpace U] [Group A] [TopologicalSpace A]
    [T2Space A] [Group B] [TopologicalSpace B] [T2Space B] (q : U →* A) (r : U →* B) (hq : Continuous q)
    (hr : Continuous r) (sq : Function.Surjective q) (sr : Function.Surjective r) (h : ∀ u : U, q u = 1 ↔ r u = 1) :
    ∃ φ : A ≃* B, Continuous φ ∧ Continuous φ.symm ∧ ∀ u : U, φ (q u) = r u := by
  have hk : q.ker = r.ker := Subgroup.ext h
  let φ : A ≃* B := (QuotientGroup.quotientKerEquivOfSurjective q sq).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivOfSurjective r sr))
  have hφ : ∀ u : U, φ (q u) = r u := fun u => by
    have h2 : (QuotientGroup.quotientKerEquivOfSurjective q sq).symm (q u) = (u : U ⧸ q.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    show QuotientGroup.quotientKerEquivOfSurjective r sr (QuotientGroup.quotientMulEquivOfEq hk
      ((QuotientGroup.quotientKerEquivOfSurjective q sq).symm (q u))) = r u
    rw [h2]
    rfl
  refine ⟨φ, (hq.isClosedMap.isQuotientMap hq sq).continuous_iff.2 ?_,
    (hr.isClosedMap.isQuotientMap hr sr).continuous_iff.2 ?_, hφ⟩
  · rw [show φ ∘ q = r from funext hφ]; exact hr
  · rw [show φ.symm ∘ r = q from funext fun u => by rw [Function.comp_apply, ← hφ, φ.symm_apply_apply]]; exact hq

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem exists_normal_le_of_isOpen (N : Subgroup π.ker) (hN : IsOpen (N : Set π.ker)) : ∃ U ≤ N, IsOpenNormalInExtension p π U := by
  obtain ⟨O, hO, h⟩ := isOpen_induced_iff.1 hN
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
    (show ((1 : π.ker) : E) ∈ O from h.ge N.one_mem)
  exact ⟨W.toSubgroup.comap π.ker.subtype, fun f hf => h.le (hW hf), W.isOpen.preimage continuous_subtype_val,
    fun e u hu => W.isNormal'.conj_mem _ hu e⟩

theorem exists_open_subgroup_extension_cyc_conj_inj {U : Subgroup π.ker} (hN : IsOpenNormalInExtension p π U) {F1 : Type} [Group F1] [TopologicalSpace F1]
    [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] {q : U →* F1}
    (hq : Continuous q) {n1 : ℕ} (y : Fin n1 → F1) (v : Fin n1 → U)
    (hv : ∀ (b b' : Fin n1) (t : F1), q (v b) ∈ Cyc (t * y b' * t⁻¹) → b' = b) :
    ∃ EU : Subgroup E, IsOpen (EU : Set E) ∧ (∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) ∧
      ∀ e ∈ EU, ∀ (b b' : Fin n1) (t : F1), q ⟨_, hN.2 e _ (v b).2⟩ ∈ Cyc (t * y b' * t⁻¹) → b' = b := by
  let C : Set E := ⋃ b : Fin n1, ⋃ b' : Fin n1, ⋃ _ : b' ≠ b,
    {e : E | ∃ t : F1, q ⟨_, hN.2 e _ (v b).2⟩ ∈ Cyc (t * y b' * t⁻¹)}
  have hC : IsClosed C := by
    refine isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun b' => isClosed_iUnion_of_finite fun _ => ?_
    have k1 : IsCompact ((fun a : F1 × F1 => a.1 * a.2 * a.1⁻¹) '' (Set.univ ×ˢ (Cyc (y b') : Set F1))) :=
      (isCompact_univ.prod (Subgroup.isClosed_topologicalClosure _).isCompact).image (by fun_prop)
    have k2 : Continuous fun e : E => q ⟨_, hN.2 e _ (v b).2⟩ := by
      refine hq.comp (continuous_induced_rng.2 (continuous_induced_rng.2 ?_))
      change Continuous fun e : E => e * ((v b : π.ker) : E) * e⁻¹
      fun_prop
    convert k1.isClosed.preimage k2 using 1
    ext e
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨(t, _), ⟨trivial, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 ht⟩, by simp [mul_assoc]⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, h⟩
      refine ⟨t, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).2 ?_⟩
      rw [← show t * w * t⁻¹ = q ⟨_, hN.2 e _ (v b).2⟩ from h]
      simpa [mul_assoc] using hw
  obtain ⟨O, hO, h⟩ := isOpen_induced_iff.1 hN.1
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hO.inter hC.isOpen_compl)
    ⟨show ((1 : π.ker) : E) ∈ O from h.ge U.one_mem, fun he => by
      simp only [C, Set.mem_iUnion] at he
      obtain ⟨b, b', hb, t, ht⟩ := he
      refine hb (hv b b' t ?_)
      rwa [show (⟨_, hN.2 1 _ (v b).2⟩ : U) = v b from Subtype.ext (by simp)] at ht⟩
  have := W.isNormal'
  refine ⟨U.map π.ker.subtype ⊔ W.toSubgroup, Subgroup.isOpen_mono le_sup_right W.isOpen, fun f => ⟨fun hf => ?_,
    fun hf => Subgroup.mem_sup_left ⟨f, hf, rfl⟩⟩, fun e he b b' t ht => ?_⟩
  · obtain ⟨_, ⟨u, hu, rfl⟩, w, hw, e⟩ := Subgroup.mem_sup_of_normal_right.1 hf
    have h1 : ((u⁻¹ * f : π.ker) : E) = w := by rw [Subgroup.coe_mul, ← e]; simp
    have h2 : u⁻¹ * f ∈ U := h.le (show ((u⁻¹ * f : π.ker) : E) ∈ O from h1 ▸ (hW hw).1)
    simpa using U.mul_mem hu h2
  · obtain ⟨_, ⟨u, hu, rfl⟩, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 he
    by_contra hb
    refine (hW hw).2 ?_
    simp only [C, Set.mem_iUnion]
    refine ⟨b, b', hb, (q ⟨u, hu⟩)⁻¹ * t, ?_⟩
    rw [show (⟨_, hN.2 (π.ker.subtype u * w) _ (v b).2⟩ : U) = ⟨u, hu⟩ * ⟨_, hN.2 w _ (v b).2⟩ * ⟨u, hu⟩⁻¹ from
      Subtype.ext (Subtype.ext (by simp [mul_assoc])), map_mul, map_mul, map_inv, mem_cyc_conj_iff_conj_mem_cyc] at ht
    rw [mem_cyc_conj_iff_conj_mem_cyc]
    simpa [mul_assoc] using ht

end
end AbsoluteGrothendieck.PuncturedLineGroup.Cv
