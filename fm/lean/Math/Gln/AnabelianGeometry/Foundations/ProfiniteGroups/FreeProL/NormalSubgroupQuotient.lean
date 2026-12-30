import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InvariantCharacters.Part03
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.NormalSubgroupQuotient₂
open FoxDerivatives InvariantCharactersPart03
variable {l : ℕ} [Fact l.Prime] {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
theorem pp {l : ℕ} {G : Type} [Group G] (D U : Subgroup G) [U.Normal] : IsPGroup l (D.map (QuotientGroup.mk' U)) ↔ ∀ g ∈ D, ∃ k, g ^ l ^ k ∈ U :=
  ⟨fun h g hg => (h ⟨_, g, hg, rfl⟩).imp fun k hk => (QuotientGroup.eq_one_iff (g ^ l ^ k)).1 (congrArg Subtype.val hk), by
    rintro h ⟨_, g, hg, rfl⟩
    exact (h g hg).imp fun k hk => Subtype.ext ((QuotientGroup.eq_one_iff (g ^ l ^ k)).2 hk)⟩
theorem main (j : Γ →* G) (hj : Topology.IsEmbedding j) [hn : j.range.Normal] (I : G → Prop) (hI : ∀ g, I g → g ∈ j.range) (hc : ∀ g, I g → ∀ h, I (h * g * h⁻¹))
    {J : Type} [Finite J] {x : J → Γ} (hx : FrI l {g | I (j g)} x)
    (he : ∀ χ : Γ →* Multiplicative ℤ_[l], Continuous χ → (∀ g, I (j g) → χ g = 1) → (∀ F g g', j g' = F * j g * F⁻¹ → χ g' = χ g) → ∀ g, χ g = 1)
    (N : Subgroup G) [N.Normal] (hN : ∀ g, g ∈ N ↔ g ∈ j.range ∧ ∀ U : OpenNormalSubgroup G, (∀ g, I g → g ∈ U) → (∀ g ∈ j.range, ∃ k, g ^ l ^ k ∈ U) → g ∈ U) :
    IsClosed (N : Set G) ∧ ∀ F : G, Dense ((j.range ⊔ Subgroup.zpowers F : Subgroup G) : Set G) → GroupRingUnramifiedFrobenius.Fre l (j.range.map (QuotientGroup.mk' N)) (QuotientGroup.mk' N F) := by
  have jc : IsCompact (j.range : Set G) := isCompact_range hj.continuous
  let X := {U : OpenNormalSubgroup G // (∀ g, I g → g ∈ U) ∧ ∀ g ∈ j.range, ∃ k, g ^ l ^ k ∈ U}
  have eN : (N : Set G) = (j.range : Set G) ∩ ⋂ U : X, (U.1 : Set G) := by
    ext g; simp only [SetLike.mem_coe, hN, Set.mem_inter_iff, Set.mem_iInter, X, Subtype.forall, and_imp]
  have Nc : IsClosed (N : Set G) := eN ▸ jc.isClosed.inter (isClosed_iInter fun U => U.1.isClosed)
  refine ⟨Nc, fun F hF => ?_⟩
  let q : Γ →* j.range.map (QuotientGroup.mk' N) := ((QuotientGroup.mk' N).comp j).codRestrict _ fun g => ⟨_, ⟨g, rfl⟩, rfl⟩
  have hq : Function.Surjective q := by rintro ⟨_, _, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
  have qc : Continuous q := (QuotientGroup.continuous_mk.comp hj.continuous).subtype_mk _
  have qk : ∀ g, q g = 1 ↔ j g ∈ N := fun g => Subtype.ext_iff.trans (QuotientGroup.eq_one_iff _)
  have qI : ∀ g, I (j g) → q g = 1 := fun g hg => (qk g).2 ((hN _).2 ⟨⟨g, rfl⟩, fun U h _ => h _ hg⟩)
  have hn' := hn.map _ (QuotientGroup.mk'_surjective N)
  have hd : Dense ((j.range.map (QuotientGroup.mk' N) ⊔ Subgroup.zpowers (QuotientGroup.mk' N F) : Subgroup (G ⧸ N)) : Set (G ⧸ N)) := by
    rw [← MonoidHom.map_zpowers, ← Subgroup.map_sup]
    exact (QuotientGroup.mk'_surjective N).denseRange.dense_image QuotientGroup.continuous_mk hF
  refine ⟨hn', (jc.image QuotientGroup.continuous_mk).isClosed, hd, fun M => (pp _ _).2 ?_, ?_, fun χ c1 c2 => ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨T, hT⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (jc.diff (M.isOpen.preimage QuotientGroup.continuous_mk)) (fun U : X => (U.1 : Set G)) (fun U => U.1.isClosed)
      (Set.eq_empty_of_forall_notMem fun a ha => ha.1.2 (by
        rw [Set.mem_preimage, (QuotientGroup.eq_one_iff a).2 (eN.ge ⟨ha.1.1, ha.2⟩)]; exact one_mem _))
    choose k hk using fun U : X => U.2.2 g hg
    refine ⟨T.sup k, by_contra fun h => Set.eq_empty_iff_forall_notMem.1 hT (g ^ l ^ T.sup k) ⟨⟨pow_mem hg _, h⟩, Set.mem_iInter₂.2 fun U hU => ?_⟩⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) hU)
    rw [hm, pow_add, pow_mul]
    exact pow_mem (hk U) _
  · let ε := Finite.equivFin J
    refine ⟨_, fun i => q (x (ε.symm i)), fun Q _ _ hQ y => ?_⟩
    obtain ⟨f', ⟨g1, g2, g3⟩, g4⟩ := hx Q hQ (y ∘ ε)
    have hk : q.ker ≤ f'.ker := by
      obtain ⟨t, ht, e⟩ := hj.isOpen_iff.1 g1
      obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht (by
        have : (1 : Γ) ∈ j ⁻¹' t := e ▸ f'.ker.one_mem
        simpa using this)
      let U : OpenNormalSubgroup G := ⟨⟨(f'.ker.map j).normalCore ⊔ V.toSubgroup, Subgroup.isOpen_mono le_sup_right V.isOpen⟩, inferInstance⟩
      intro g hg
      have := ((hN _).1 ((qk g).1 hg)).2 U (fun g hg => Subgroup.mem_sup_left fun b => ?_) fun g hg => ?_
      · obtain ⟨a, ha, v, hv, e2⟩ := Subgroup.mem_sup_of_normal_right.1 this
        obtain ⟨a, ha', rfl⟩ := Subgroup.normalCore_le _ ha
        have : a⁻¹ * g ∈ j ⁻¹' t := hV (by rw [map_mul, ← e2, map_inv, inv_mul_cancel_left]; exact hv)
        rw [e] at this
        simpa using f'.ker.mul_mem ha' this
      · obtain ⟨a, ha⟩ := hI _ (hc g hg b)
        exact ⟨a, g2 a (by rw [Set.mem_setOf_eq, ha]; exact hc g hg b), ha⟩
      · obtain ⟨k, hk⟩ := hQ.exists_card_eq
        refine ⟨k, Subgroup.mem_sup_left fun b => ?_⟩
        obtain ⟨a, ha⟩ := hn.conj_mem g hg b
        exact ⟨a ^ l ^ k, by show f' _ = 1; rw [map_pow, ← hk, pow_card_eq_one'], by rw [map_pow, ha, conj_pow]⟩
    obtain ⟨f, f1, rfl⟩ := desc q qc hq f' g1 hk
    refine ⟨f, ⟨f1, fun i => by simpa using g3 (ε.symm i)⟩, fun u hu => (MonoidHom.cancel_right hq).1 (g4 _ ⟨hu.1.preimage qc, fun g hg => ?_, fun i => ?_⟩)⟩
    · simp [qI g hg]
    · simpa using hu.2 (ε i)
  · let E : Subgroup (G ⧸ N) := ⟨⟨⟨{a | ∀ g, χ (MulAut.conjNormal a g) = χ g}, fun {a b} ha hb g => by rw [map_mul, MulAut.mul_apply, ha, hb]⟩, fun g => by simp⟩,
      fun {a} ha g => by rw [← ha, ← MulAut.mul_apply, ← map_mul]; simp⟩
    have Ec : IsClosed (E : Set (G ⧸ N)) := by
      change IsClosed {a | ∀ g, χ (MulAut.conjNormal a g) = χ g}
      rw [Set.setOf_forall]
      exact isClosed_iInter fun g => isClosed_eq (c1.comp (continuous_induced_rng.2 (show Continuous fun a : G ⧸ N => a * g.1 * a⁻¹ by fun_prop))) continuous_const
    have hE : ∀ a, a ∈ E := fun a => closure_minimal (SetLike.coe_subset_coe.2 (sup_le (fun a ha g => by
      rw [show MulAut.conjNormal a g = ⟨a, ha⟩ * g * ⟨a, ha⟩⁻¹ from rfl]; simp) ((Subgroup.zpowers_le (H := E)).2 fun g => c2 g _ rfl))) Ec (hd a)
    refine MonoidHom.ext fun g => ?_
    obtain ⟨g, rfl⟩ := hq g
    refine he (χ.comp q) (c1.comp qc) (fun g hg => by simp [qI g hg]) (fun F g g' h => Eq.trans (congrArg χ (Subtype.ext ?_)) (hE (F : G ⧸ N) (q g))) g
    exact congrArg (QuotientGroup.mk' N) h
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.NormalSubgroupQuotient₂
