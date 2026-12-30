import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.SourceGroup.Conjugation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Topology
variable {p : ℕ} {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L L' : IntermediateField K Ω} [Group E] [TopologicalSpace E] {C : Set (ValuationSubring L)}
theorem exists_gk_hom_to_map {j : (Ω ≃ₐ[L] Ω) →* E} (jc : Continuous j) (jk : j.ker = (MaxProPUnramifiedKernel L C p).map (ProPGrothendieck.Ge L).subtype) {M : IntermediateField (algebraicClosure K Ω) Ω} {D} (cv : Cv M D)
    (ψ : ProPGrothendieck.Ge M ≃* ProPGrothendieck.Ge L) (c : Continuous ψ) (n : ∀ u, u ∈ MaxProPUnramifiedKernel M D p ↔ ψ u ∈ MaxProPUnramifiedKernel L C p) : ∃ h : ProPGrothendieck.Ge M →* (ProPGrothendieck.Ge L).map j, GaloisHomCondition p D h ∧ ∀ u, (h u).1 = j (ψ u).1 := by
  refine ⟨(hmH j).comp ψ.toMonoidHom, ⟨cv, ((jc.comp continuous_subtype_val).comp c).subtype_mk _, (j.subgroupMap_surjective _).comp ψ.surjective, Subgroup.ext fun u => ?_⟩, fun _ => rfl⟩
  rw [n, ← Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective, ← jk]
  exact Subtype.ext_iff
theorem exists_source_group_factorization [Algebra.IsAlgebraic L Ω] {φ : (Ω ≃ₐ[L] Ω) →* E} (c : Continuous φ) (n : ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) : ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : T2Space F)
    (i : (Ω ≃ₐ[L] Ω) →* F) (χ : F →* E), Continuous i ∧ Function.Surjective i ∧ i.ker = (MaxProPUnramifiedKernel L C p).map (ProPGrothendieck.Ge L).subtype ∧ Continuous χ ∧ ∀ a, χ (i a) = φ a := by
  have := normal_map_Nu L C p
  have : IsClosed ((MaxProPUnramifiedKernel L C p).map (ProPGrothendieck.Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) := (isClosed_Ge L).isClosedMap_subtype_val _ (by
    rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]
    exact isClosed_biInter fun U h => U.isClosed_of_isOpen h.2.1)
  exact ⟨_, _, _, inferInstance, inferInstance, QuotientGroup.mk' _, QuotientGroup.lift _ φ (by rintro _ ⟨s, m, rfl⟩; exact n s m), QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _,
    QuotientGroup.ker_mk' _, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 c, fun _ => rfl⟩
omit [TopologicalSpace E] in
theorem relIndex_conj_range_of_index_centralizer_eq_zero {G : Type} [Group G] (φ : G →* E) (Q : Subgroup E) [Q.Normal] (s : φ.range ⊔ Q = ⊤) (h : (Q ⊔ Subgroup.centralizer Q).index = 0) :
    MulAut.conj.range.relIndex ((MulAut.conjNormal (H := Q)).comp φ).range = 0 := by
  rw [← Subgroup.relIndex_top_right, ← sup_of_le_left (le_top (a := Subgroup.centralizer (Q : Set E))), ← s, sup_assoc, Subgroup.relIndex_sup_right, ← Subgroup.index_comap] at h
  rw [← Subgroup.index_comap, ← zero_dvd_iff, ← h]
  refine Subgroup.index_dvd_of_le fun a ⟨q, e⟩ => ?_
  rw [Subgroup.mem_comap, ← mul_inv_cancel_left q.1 (φ a)]
  refine Subgroup.mul_mem_sup q.2 fun x m => ?_
  have : q.1 * x * q.1⁻¹ = φ a * x * (φ a)⁻¹ := congrArg (fun f : MulAut Q => (f ⟨x, m⟩).1) e
  rw [eq_mul_inv_iff_mul_eq] at this
  rw [mul_assoc, ← this]
  group
omit [TopologicalSpace E] in
theorem ca_iff_carriesOnGeometricGroups {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω ≃ₐ[L'] Ω) →* E} {M M' : IntermediateField (algebraicClosure K Ω) Ω} {ψ : ProPGrothendieck.Ge M ≃* ProPGrothendieck.Ge L} {ψ' : ProPGrothendieck.Ge M' ≃* ProPGrothendieck.Ge L'} (e : ∀ u x, (ψ u).1 x = u.1 x)
    (e' : ∀ u x, (ψ' u).1 x = u.1 x) {Q : Subgroup E} {f : ProPGrothendieck.Ge M → Q} {h : ProPGrothendieck.Ge M' → Q} (hf : ∀ u, (f u).1 = φ (ψ u).1) (hh : ∀ u, (h u).1 = j (ψ' u).1) (θ : Ω → Ω) : CarriesHomTo θ f h ↔ CarriesOnGeometricGroups φ j θ := by
  refine ⟨fun H u m => ?_, fun H u => ?_⟩
  · obtain ⟨v, v1, v2⟩ := H (ψ.symm ⟨u, m⟩)
    simp only [← e, ← e', ψ.apply_symm_apply] at v1
    exact ⟨_, (ψ' v).2, v1, by rw [← hh, v2, hf, ψ.apply_symm_apply]⟩
  · obtain ⟨v, m, v1, v2⟩ := H _ (ψ u).2
    exact ⟨ψ'.symm ⟨v, m⟩, fun z => by rw [← e, ← e', v1, ψ'.apply_symm_apply], Subtype.ext (by rw [hh, hf, ψ'.apply_symm_apply, v2])⟩
theorem continuous_conjNormal₃ [IsTopologicalGroup E] (Q : Subgroup E) [Q.Normal] (a : E) : Continuous (MulAut.conjNormal (H := Q) a) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
set_option linter.unusedVariables false in
theorem normalized_graph_source_group_of_lemmas (hQ : CharactersCocyclesFromValues ∧ FreeLineConnected ∧ RestrictionCompositionFormRules ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ubp : UB') (nbg : NBg) : NUg := by
  classical
  intro p _ k K Ω E _ _ _ _ _ _ _ _ L L' C C' _ _ _ _ φ j p2 sp cv cv' jc js jk ⟨x, hx, y, hy, ab⟩ φc φn cmp hy' inf
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := cv.2.2.2.1
  have := cv'.2.2.2.1
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic k (algebraicClosure K Ω) := .trans k K _
  have : IsScalarTower k (algebraicClosure K Ω) Ω := .of_algebraMap_eq fun _ => rfl
  have hι := (inH.emb p (algebraicClosure K Ω) k sp).1
  obtain ⟨F, _, _, _, _, i, χ, ic, is, ik, χc, hχ⟩ := exists_source_group_factorization φc φn
  obtain ⟨M, D, ψ, m1, m2, e, m3, -⟩ := exists_curve_over_algebraicClosure_nu_iff p cv
  obtain ⟨M', D', ψ', n1, n2, e', n3, n4, n5⟩ := exists_curve_over_algebraicClosure_nu_iff p cv'
  obtain ⟨g, G, hg⟩ := exists_gk_hom_to_map ic ik m1 ψ m2 m3
  obtain ⟨h, H, hh⟩ := exists_gk_hom_to_map jc jk n1 ψ' n2 n3
  have := (Ge_normal₃ L).map i is
  have := (Ge_normal₃ L').map j js
  have mem : ∀ (a : Ω ≃ₐ[L] Ω) (b : Ω ≃ₐ[L'] Ω), (∀ x, IsAlgebraic K x → a x = b x) → φ a * (j b)⁻¹ ∈ (ProPGrothendieck.Ge L').map j := fun a b h => by
    obtain ⟨t, ht⟩ := js (φ a)
    refine ⟨t * b⁻¹, (hm_mem _).2 fun x m => ?_, by rw [map_mul, map_inv, ht]⟩
    rw [AlgEquiv.mul_apply, ← cmp a t ht.symm _ (isAlgebraic_algEquiv_apply₂ _ m), h _ (isAlgebraic_algEquiv_apply₂ _ m)]
    exact b.apply_symm_apply x
  obtain ⟨f, hf⟩ : ∃ f : (ProPGrothendieck.Ge L).map i →* (ProPGrothendieck.Ge L').map j, ∀ u, (f u).1 = χ u := ⟨(χ.comp (Subgroup.subtype _)).codRestrict _ (by
    rintro ⟨_, a, m, rfl⟩
    simpa [hχ] using mem a 1 ((hm_mem a).1 m)), fun _ => rfl⟩
  have fg : ∀ u, ((f ∘ g) u).1 = φ (ψ u).1 := fun u => by rw [Function.comp, hf, hg, hχ]
  have na : f (⟨_, x, hx, rfl⟩ * ⟨_, y, hy, rfl⟩) ≠ f (⟨_, y, hy, rfl⟩ * ⟨_, x, hx, rfl⟩) := fun a => ab (by
    simpa only [hf, Subgroup.coe_mul, map_mul, hχ] using congrArg Subtype.val a)
  obtain ⟨θ, hθ⟩ := nbg p _ Ω _ M' D' h p2 hι H k _ M D g f ((MulAut.conjNormal.comp i).prod (MulAut.conjNormal.comp φ)).range sp G
    (hy'.imp (.imp_right n5) (.imp_left (.imp_right n4))) (continuous_induced_rng.2 ((χc.comp continuous_subtype_val).congr fun u => (hf u).symm)) ⟨_, _, na⟩
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨continuous_conjNormal₃ _ _, continuous_conjNormal₃ _ _, fun u => Subtype.ext (by simp [hf, hχ])⟩)
    (by
      rw [← MonoidHom.range_comp, MonoidHom.snd_comp_prod]
      refine relIndex_conj_range_of_index_centralizer_eq_zero φ _ (eq_top_iff.2 fun b _ => ?_) inf
      obtain ⟨b, rfl⟩ := js b
      obtain ⟨a, ha⟩ := (restrictionToConstantsOpenSurjective_holds K Ω L C cv).2.2.2.1 ((b.restrictScalars K).restrictNormal _)
      have := Subgroup.inv_mem _ (mem a b fun x m => (ha ⟨x, mem_algebraicClosure_iff.2 m⟩).trans ((b.restrictScalars K).restrictNormal_commutes (algebraicClosure K Ω) _))
      rw [sup_comm, ← inv_mul_cancel_right (j b) (φ a)]
      exact Subgroup.mul_mem_sup (by simpa using this) ⟨a, rfl⟩)
    fun U => by
      obtain ⟨V, oV, hV⟩ := isOpen_induced_iff.1 U.isOpen
      obtain ⟨W, hW, sW⟩ := exists_nhds_split_inv (oV.mem_nhds (hV.ge U.one_mem))
      obtain ⟨S, hS⟩ := near_one_almost_commutes k cv.1 (φ ⁻¹' W) (φc.continuousAt.preimage_mem_nhds (by rwa [map_one]))
      obtain ⟨S', hS'⟩ := near_one_almost_commutes k cv'.1 (j ⁻¹' W) (jc.continuousAt.preimage_mem_nhds (by rwa [map_one]))
      refine ⟨S ∪ S', fun s κ κ' hs c c' => ?_⟩
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := js (φ a)
      obtain ⟨w, w1, w2⟩ := hS s (fun z m => hs z (Finset.mem_union_left _ m)) a
      obtain ⟨v, v1, v2⟩ := hS' s (fun z m => hs z (Finset.mem_union_right _ m)) b
      have q := mem (w * a) (v * b) fun x m => by
        rw [← s.apply_symm_apply x, w2, v2, cmp a b hb.symm (s.symm x) (((m.restrictScalars k).algHom s.symm.toAlgHom).tower_top K)]
      refine ⟨⟨_, q⟩, hV.le (show _ ∈ V by simpa [hb, div_eq_mul_inv, mul_assoc] using sW _ w1 _ v1), w * a, Prod.ext (conj_conjNormal_eq_conjNormal ψ e s.injective g hg c w2).symm ?_⟩
      change MulAut.conjNormal (φ (w * a)) = _ * (κ' * MulAut.conjNormal (φ a) * κ'⁻¹)
      rw [← hb, conj_conjNormal_eq_conjNormal ψ' e' s.injective h hh c' v2, ← MulAut.conjNormal_val, ← map_mul, inv_mul_cancel_right]
  refine exists_algHom_algEquiv_descent jc js cmp θ ((ca_iff_carriesOnGeometricGroups e e' fg hh θ).1 hθ) fun θ' c z hz => ubp p _ Ω _ M' D' h p2 hι H ⟨_, _, by simpa only [map_mul] using na⟩ M _ θ' θ m1.1
    ((ca_iff_carriesOnGeometricGroups e e' fg hh θ').2 c) hθ z fun u m => (e' u z).symm.trans (hz _ ?_)
  rw [MonoidHom.mem_ker, ← hh, MonoidHom.mem_ker.1 m]
  rfl
end ProPGrothendieck.HyperbolicCurves
