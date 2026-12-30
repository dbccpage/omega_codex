import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.MaximalProPQuotient.WeightCondition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.ProfiniteGroups

namespace AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
variable (p : ℕ) [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem normal_le_extensionNormaliser {N : Subgroup π.ker} {W : Subgroup E} [hW : W.Normal] (h : ∀ f : π.ker, (f : E) ∈ W → f ∈ N) :
    W ≤ ExtensionNormaliser π N := by
  have key : ∀ w ∈ W, ∀ a ∈ N, MulAut.conjNormal w a ∈ N := fun w hw a ha => by
    have h1 : MulAut.conjNormal w a * a⁻¹ ∈ N := h _ (by
      have := W.mul_mem hw (hW.conj_mem _ (W.inv_mem hw) a)
      simpa [mul_assoc] using this)
    simpa using N.mul_mem h1 ha
  intro w hw
  rw [mem_extNormaliser_iff_conj_eq]
  ext a
  rw [mem_cE_iff]
  exact ⟨fun h => by simpa using key w hw _ h, key _ (W.inv_mem hw) a⟩

theorem exists_proP_quotient_extension (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hs : Function.Surjective π)
    {N : Subgroup π.ker} (hN : IsOpen (N : Set π.ker)) (W : Subgroup E) [hW : W.Normal] (hWo : IsOpen (W : Set E))
    (h : ∀ f : π.ker, (f : E) ∈ W → f ∈ N) :
    ∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1)
      (_ : IsTopologicalGroup E1) (_ : CompactSpace E1) (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1)
      (π1 : E1 →* Γ1) (Q : EU →* E1) (q : N →* π1.ker), EU ≤ ExtensionNormaliser π N ∧ Quo p π N EU π1 Q q ∧
      ∀ e ∈ EU, ∃ u ∈ N, ∃ w ∈ W, e = (u : E) * w := by
  have := TowerChain.as_cpt p hπ
  let EU : Subgroup E := N.map π.ker.subtype ⊔ W
  have hd : ∀ e ∈ EU, ∃ u ∈ N, ∃ w ∈ W, e = (u : E) * w := fun e he => by
    obtain ⟨_, ⟨u, hu, rfl⟩, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 he
    exact ⟨u, hu, w, hw, rfl⟩
  have hle : EU ≤ ExtensionNormaliser π N := sup_le Subgroup.le_normalizer (normal_le_extensionNormaliser p h)
  have hEo : IsOpen (EU : Set E) := Subgroup.isOpen_mono le_sup_right hWo
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen hEo).isCompact
  have hm : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ N := fun f => ⟨fun hf => by
    obtain ⟨u, hu, w, hw, e⟩ := hd _ hf
    have h1 : u⁻¹ * f ∈ N := h _ (by rw [Subgroup.coe_mul, e]; simpa using hw)
    simpa using N.mul_mem hu h1, fun hf => Subgroup.mem_sup_left ⟨f, hf, rfl⟩⟩
  let O : Subgroup EU := ((Op p N).map π.ker.subtype).subgroupOf EU
  have hOn : O.Normal := ⟨by
    rintro a ⟨o, ho, e⟩ g
    refine ⟨MulAut.conjNormal (g : E) o, ?_, by simpa using e⟩
    have h1 := (conjNormal_mem_cE_iff π (g : E)).2 ho
    rwa [cE_Op_comm, (mem_extNormaliser_iff_conj_eq π).1 (hle g.2)] at h1⟩
  have hOc : IsClosed (O : Set EU) :=
    ((isClosed_proPResidual₂ (N.isClosed_of_isOpen hN)).isCompact.image continuous_subtype_val).isClosed.preimage
      continuous_subtype_val
  let ρ : EU →* padicAbsGaloisGroup p := Γ.subtype.comp (π.comp EU.subtype)
  have hρ : Continuous ρ := continuous_subtype_val.comp (hπ.comp continuous_subtype_val)
  let π1 : EU ⧸ O →* ρ.range := QuotientGroup.lift O ρ.rangeRestrict (by
    rintro a ⟨o, -, e⟩
    refine Subtype.ext ?_
    change ((π a : Γ) : padicAbsGaloisGroup p) = 1
    rw [← show (o : E) = a from e, show π o = 1 from o.2]; rfl)
  let i : N →* EU := (π.ker.subtype.comp N.subtype).codRestrict EU fun u => (hm _).2 u.2
  have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let q : N →* π1.ker := ((QuotientGroup.mk' O).comp i).codRestrict _ fun u => Subtype.ext (by
    change ((π (u : π.ker) : Γ) : padicAbsGaloisGroup p) = 1
    rw [show π (u : π.ker) = 1 from (u : π.ker).2]; rfl)
  refine ⟨EU, ρ.range, EU ⧸ O, _, _, inferInstance, inferInstance, inferInstance, PuncturedLineInertia.LineGaloisGroup.totallyDisconnected_quotient_of_isClosed O hOc, π1,
    QuotientGroup.mk' O, q, hle, ⟨hEo, hm, ?_, ?_, ?_, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective O,
    fun e => rfl, fun u e he => ?_, (QuotientGroup.continuous_mk.comp hi).subtype_mk _, fun z => ?_, fun u => ?_⟩, hd⟩
  · have h1 := hΓ.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_map_of_continuous_surjective π hπ hs hEo)
    convert h1 using 1
    ext σ
    exact ⟨by rintro ⟨e, rfl⟩; exact ⟨_, ⟨e, e.2, rfl⟩, rfl⟩, by rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩⟩
  · exact (QuotientGroup.isQuotientMap_mk O).continuous_iff.2 (hρ.subtype_mk _)
  · rintro ⟨_, e, rfl⟩
    exact ⟨(e : EU ⧸ O), rfl⟩
  · rw [show e = i u from Subtype.ext he]; rfl
  · obtain ⟨z, hz⟩ := z
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective z
    have h2 : ((π1 (e : EU ⧸ O) : ρ.range) : padicAbsGaloisGroup p) = 1 := congrArg Subtype.val (show π1 (e : EU ⧸ O) = 1 from hz)
    have h1 : π e = 1 := Subtype.ext h2
    exact ⟨⟨⟨e, h1⟩, (hm _).1 e.2⟩, rfl⟩
  · rw [Subtype.ext_iff]
    refine (QuotientGroup.eq_one_iff (i u)).trans ⟨?_, fun h1 => ⟨u, mem_proPResidual_iff.2 ⟨u.2, h1⟩, rfl⟩⟩
    rintro ⟨o, ho, e⟩
    rw [show o = u from Subtype.ext e] at ho
    exact (mem_proPResidual_iff.1 ho).2

theorem exists_mulEquiv_maximalProPQuotient {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {N : Subgroup F}
    (hN : IsOpen (N : Set F)) {A B : Type} [Group A] [TopologicalSpace A] [T2Space A] [Group B] [TopologicalSpace B]
    [T2Space B] {q : N →* A} {q0 : N →* B} (h : Up p N q) (h0 : Up p N q0) :
    ∃ φ : A ≃* B, Continuous φ ∧ Continuous φ.symm ∧ ∀ u : N, φ (q u) = q0 u := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  have hk : q.ker = q0.ker := Subgroup.ext fun u => (h.2.2 u).trans (h0.2.2 u).symm
  let φ : A ≃* B := (QuotientGroup.quotientKerEquivOfSurjective q h.2.1).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivOfSurjective q0 h0.2.1))
  have e : ∀ u : N, φ (q u) = q0 u := fun u => by
    have : (QuotientGroup.quotientKerEquivOfSurjective q h.2.1).symm (q u) = u := (MulEquiv.symm_apply_eq _).2 rfl
    simp only [φ, MulEquiv.trans_apply, this]; rfl
  refine ⟨φ, (h.1.isClosedMap.isQuotientMap h.1 h.2.1).continuous_iff.2 (h0.1.congr fun u => (e u).symm),
    (h0.1.isClosedMap.isQuotientMap h0.1 h0.2.1).continuous_iff.2 (h.1.congr fun u => ?_), e⟩
  exact ((MulEquiv.symm_apply_eq _).2 (e u).symm).symm

end
end AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
