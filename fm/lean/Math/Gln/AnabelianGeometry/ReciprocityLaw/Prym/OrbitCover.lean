import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitDefs
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Main.Part01

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
open IntermediateField Topology ProPGrothendieck.MotivicMarkedExtensions.T1
variable {p : ℕ} [hp : Fact p.Prime]

section embedding
variable {F Ω : Type} [Field F] [Algebra (PadicAlgCl p) F] [Field Ω] [Algebra (PadicAlgCl p) Ω]
  (j : F →ₐ[PadicAlgCl p] Ω)

theorem tails_map {Γ : Set (RingAut F)} {Γ' : Set (RingAut Ω)}
    {C : IntermediateField (PadicAlgCl p) F} {d : RingAut F} {d' : RingAut Ω} {k n : ℕ}
    (hΓ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ∀ a, γ' (j a) = j (γ a)) (hd : ∀ a, d' (j a) = j (d a))
    (h : Tails Γ C d k n) : Tails Γ' (C.map j) d' k n := by
  obtain ⟨hk, r, hr, w, hw, U, hconst, hwU, heq, hdr, hdw, hkeep, hstab, γ, hγ⟩ := h
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring Ω, ∀ z, j z ∈ V ↔ z ∈ U := ProPGrothendieck.NodalCurveReduction.exists_valuationSubring_prolongation (j : F →+* Ω) U
  have hlt (z) : V.valuation (j z) < 1 ↔ U.valuation z < 1 := by
    rw [ProPGrothendieck.FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ProPGrothendieck.FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, hV, map_eq_zero]
  have hone (z) : V.valuation (j z) = 1 ↔ U.valuation z = 1 := by
    simp only [eq_iff_le_not_lt, hlt, ValuationSubring.valuation_le_one_iff, hV]
  have hpow (i : ℕ) (a) : (d' ^ i) (j a) = j ((d ^ i) a) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih, hd]
  choose g hgΓ hg using fun s => hΓ _ (γ s).2
  have hinv (s z) : (g s)⁻¹ (j z) = j ((γ s).1⁻¹ z) :=
    (g s).symm_apply_eq.2 ((hg s _).trans (congrArg j ((γ s).1.apply_symm_apply z))).symm
  refine ⟨hk, j r, ⟨r, hr, rfl⟩, j w, ⟨w, hw, rfl⟩, V, fun c => ?_, (hV w).2 hwU,
    by simpa using (hlt _).2 heq, by rw [hd, hdr], ?_, ?_, fun a ha => hstab a fun z hz hzU => ?_,
    fun s => ⟨g s, hgΓ s⟩, fun i i' hne => ?_⟩
  · rw [← j.commutes, ← map_sub, hV, hone]
    exact hconst c
  · rwa [hpow, ← map_one j, ← map_sub, ← map_sub, hlt]
  · rintro _ ⟨a, ha, rfl⟩ haV
    exact Set.mem_of_eq_of_mem (hpow _ a) ((hV _).2 (hkeep a ha ((hV a).1 haV)))
  · rw [← hV, ← hpow]
    exact ha _ ⟨z, hz, rfl⟩ ((hV z).2 hzU)
  obtain ⟨σ, hσ, a, ha, hact⟩ := hγ i i' hne
  obtain ⟨σ', hσ', hσσ'⟩ := hΓ σ hσ
  refine ⟨σ', hσ', a, ha, fun s z' hz' hzV => ?_⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ C, j z = z' := hz'
  simp only [RingAut.mul_apply, hinv, hσσ', hg, hpow, ← map_sub, hlt]
  exact hact s z hz ((hV z).1 hzV)

theorem exists_map_padicSubfield (B : Finset F) {T : Finset Ω}
    (hT : ∀ a ∈ T, a ∈ (padicSubfield p B).map (j : F →+* Ω)) :
    ∃ B', T ⊆ B' ∧ (padicSubfield p B).map (j : F →+* Ω) = padicSubfield p B' := by
  classical
  refine ⟨T ∪ B.image j, Finset.subset_union_left, le_antisymm
    (Subfield.map_le_iff_le_comap.2 (Subfield.closure_le.2 ?_)) (Subfield.closure_le.2 ?_)⟩
  · rintro a (ha | ⟨c, rfl⟩) <;> refine Subfield.subset_closure ?_
    exacts [.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem j ha)),
      .inr ⟨c, (j.commutes _).symm⟩]
  · rintro a (ha | ⟨c, rfl⟩)
    · refine (Finset.mem_union.1 ha).elim (hT a) fun ha => ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨b, Subfield.subset_closure (.inl hb), rfl⟩
    · exact ⟨_, Subfield.subset_closure (.inr ⟨c, rfl⟩), j.commutes _⟩

end embedding

def IsCoverOf (Z' Z : Fr p) (V : OpenSubgroup Z.P) : Prop :=
  ∃ (i : Z'.P ≃ₜ* V.toSubgroup) (ι : Z'.T.KK ≃ₐ[PadicAlgCl p] Z.T.KK),
    (∀ a d, ι (Z'.T.af d a) = Z.T.af (i d) (ι a)) ∧ Z'.g = V.toSubgroup.index * (Z.g - 1) + 1

theorem exists_isCoverOf {Z : Fr p} {N : Subfield Z.T.KK} (hN : Z.IsModelOverPadicField N) (S : OpenSubgroup Z.P)
    (hS : S.toSubgroup.index < p) : ∃ V ≤ S, ∃ Z', IsCoverOf Z' Z V ∧ ∃ N', Z'.IsModelOverPadicField N' := by
  have : S.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let V : OpenSubgroup Z.P := ⟨S.toSubgroup.normalCore,
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (S.toSubgroup.normalCore_isClosed S.isClosed)⟩
  have hdvd : S.toSubgroup.normalCore.index ∣ S.toSubgroup.index.factorial := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card _
  have hgood := (Top.main_lemma69 p Z).2 ⟨V, S.toSubgroup.normalCore_normal⟩ fun h =>
    hS.not_ge (hp.out.dvd_factorial.1 (h.trans hdvd))
  obtain ⟨N', hle, hfinite, hadjoin, hnormal⟩ := GoodReductionTowerFrames.exists_normal_model_adjoin_eq_fixedField V hN
  exact ⟨V, S.toSubgroup.normalCore_le, GoodReductionTowerFrames.towerOverGoodLayer Z V (Top.main_lemma104 p Z V _ rfl).2.2.1 hgood.1,
    ⟨.refl _, .refl, fun _ _ => rfl, rfl⟩, N', hle hN.1, hfinite, hadjoin.trans (GoodReductionTowerFrames.fixedField_comp_subtype_top Z V).symm,
    hnormal⟩

variable {K : Type} [Field K] {X : Extension K}

structure Covering (Y : LocalCurve X p) (T : Finset Y.Ω) (Z : Fr p) where
  φ : Z.P →* X.Δ
  j : Z.T.KK →ₐ[PadicAlgCl p] Y.Ω
  isOpenEmbedding : IsOpenEmbedding φ
  action : ∀ {u d}, Y.h u = φ d → ∀ a, u.1 (j a) = j (Z.T.af d a)
  exists_eq : ∀ u : ProPGrothendieck.Ge Y.M, (∀ a, (∀ d, Z.T.af d a = a) → u.1 (j a) = j a) → ∃ d, Y.h u = φ d
  extend : ∀ γ : RingAut Z.T.KK, ∃ γ' : RingAut Y.Ω, ∀ a, γ' (j a) = j (γ a)
  holds : ∀ a ∈ T, ∃ b, (∀ d, Z.T.af d b = b) ∧ j b = a
  euler : 2 * Z.g - 2 = φ.range.index * (2 * Y.g - 2)

namespace Covering
variable {Y : LocalCurve X p} {T : Finset Y.Ω} {Z : Fr p} (c : Covering Y T Z)

def hom : Z.P →* X.E := X.Δ.subtype.comp c.φ

theorem isEmbedding_hom : IsEmbedding c.hom :=
  IsEmbedding.subtypeVal.comp c.isOpenEmbedding.isEmbedding

theorem subgroupOf_map (O : Subgroup Z.P) : (O.map c.hom).subgroupOf X.Δ = O.map c.φ := by
  rw [hom, ← Subgroup.map_map]
  exact Subgroup.comap_map_eq_self_of_injective X.Δ.subtype_injective _

theorem isCover_map (O : OpenSubgroup Z.P) : X.IsCover (O.toSubgroup.map c.hom) := by
  rw [Extension.isCover_iff, subgroupOf_map]
  exact ⟨Subgroup.map_le_iff_le_comap.2 fun d _ => (c.φ d).2, c.isOpenEmbedding.isOpenMap _ O.isOpen⟩

theorem exists_comp {Z' : Fr p} {V : OpenSubgroup Z.P} (h : IsCoverOf Z' Z V) :
    ∃ c' : Covering Y T Z', ∀ d', ∃ d ∈ V, c'.hom d' = c.hom d := by
  obtain ⟨i, ι, hι, hg⟩ := h
  have hfixed (a) (ha : ∀ d ∈ V, Z.T.af d a = a) (d) : Z'.T.af d (ι.symm a) = ι.symm a :=
    ι.injective (by rw [hι, ι.apply_symm_apply, ha _ (i d).2])
  refine ⟨⟨c.φ.comp (V.toSubgroup.subtype.comp i.toMonoidHom), c.j.comp ι.toAlgHom,
    c.isOpenEmbedding.comp (V.isOpen.isOpenEmbedding_subtypeVal.comp i.toHomeomorph.isOpenEmbedding),
    fun h a => (c.action h _).trans (congrArg c.j (hι a _).symm), fun u hu => ?_, fun γ => ?_,
    fun a ha => ?_, ?_⟩, fun d => ⟨i d, (i d).2, rfl⟩⟩
  · replace hu (a) (ha : ∀ d ∈ V, Z.T.af d a = a) : u.1 (c.j a) = c.j a := by
      simpa using hu _ (hfixed a ha)
    obtain ⟨d, hd⟩ := c.exists_eq u fun a ha => hu a fun d _ => ha d
    obtain ⟨e, he, hde⟩ := ProPGrothendieck.exists_mem_closed_subgroup_eq_of_fixes Z.T.lin.2 V.toSubgroup V.isClosed (Z.T.af d) fun a ha =>
      c.j.injective ((c.action hd a).symm.trans (hu a ha))
    obtain rfl := Z.T.inj hde
    exact ⟨i.symm ⟨_, he⟩, hd.trans (congrArg (c.φ ·.1) (i.apply_symm_apply ⟨_, he⟩).symm)⟩
  · obtain ⟨γ', hγ'⟩ := c.extend ((ι.symm.toRingEquiv.trans γ).trans ι.toRingEquiv)
    exact ⟨γ', fun a => (hγ' _).trans (congrArg (fun b => c.j (ι (γ b))) (ι.symm_apply_apply a))⟩
  · obtain ⟨b, hb, rfl⟩ := c.holds a ha
    exact ⟨ι.symm b, hfixed b fun d _ => hb d, congrArg c.j (ι.apply_symm_apply b)⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_comp,
      i.toMonoidHom.range_eq_top_of_surjective i.surjective, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype, Subgroup.index_map_of_injective _ c.isOpenEmbedding.injective,
      mul_assoc, ← c.euler, hg, ← Nat.mul_sub_one, ← Nat.mul_sub_one, Nat.add_sub_cancel,
      mul_left_comm]

theorem hasTails {N : Subfield Z.T.KK} (hN : Z.IsModelOverPadicField N) (hT : ∀ a ∈ T, ∃ b ∈ N, c.j b = a)
    {O : Subgroup Z.P} {ψ : O →* ℂ_[p]} {θ : X.E → ℂ_[p]} (hθ : ∀ d : O, θ (c.hom d) = ψ d)
    (h : HasTails Z N ψ) : ∃ k, Y.HasTails T (O.map c.hom) θ k := by
  obtain ⟨k, F, htails⟩ := h
  obtain ⟨B, hB⟩ := F.finite
  obtain ⟨B', hTB, hB'⟩ := exists_map_padicSubfield c.j B (T := T) fun a ha =>
    (hT a ha).imp fun b hb => ⟨hB.le (F.le hb.1), hb.2⟩
  rw [← hB] at hB'
  obtain ⟨d, hd⟩ := Y.group.2.2.1 (c.φ F.d)
  have hj : Function.Injective c.j := c.j.injective
  refine ⟨k, F.L.map (c.j : Z.T.KK →+* Y.Ω), B', c.j F.y, ⟨c.j F.ζ, F.ζ, F.root_mem, rfl⟩, d, hTB,
    hB', fun u => ⟨?_, fun hu => ?_⟩, (map_ne_zero c.j).2 F.ne_zero, ⟨_, F.pow_mem, map_pow ..⟩,
    IsPrimitiveRoot.coe_submonoidClass_iff.1 (F.root.map_of_injective hj),
    ⟨F.d, F.d.2, congrArg Subtype.val hd.symm⟩, by rw [c.action hd, F.deck, map_mul], ?_, ?_, ?_⟩
  · rintro ⟨e, he, heu⟩ _ ⟨a, ha, rfl⟩
    exact (c.action (Subtype.ext heu.symm) a).trans (congrArg c.j ((F.mem_iff e).1 he a ha))
  · obtain ⟨e, he⟩ := c.exists_eq u fun a ha => by
      replace ha := hN.2.2.1.ge ((ProPGrothendieck.tower_mem_fixedField_top_iff Z.T a).2 ha)
      induction ha using adjoin_induction with
      | mem a ha => exact hu _ ⟨a, F.le ha, rfl⟩
      | algebraMap a => exact c.j.commutes a ▸ (u.1.restrictScalars (PadicAlgCl p)).commutes a
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
      | inv a _ ha => rw [map_inv₀, map_inv₀, ha]
      | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
    exact ⟨e, (F.mem_iff e).2 fun a ha => hj ((c.action he a).symm.trans (hu _ ⟨a, ha, rfl⟩)),
      congrArg Subtype.val he.symm⟩
  · rw [hd]
    exact (hθ F.d).symm ▸ F.generator
  · rintro u ⟨e, he, heu⟩
    rw [c.action (Subtype.ext heu.symm), hj.eq_iff, ← heu, hθ ⟨e, he⟩]
    exact F.eq_one_iff _
  rw [Subgroup.relIndex, subgroupOf_map,
    Subgroup.index_map_of_injective _ c.isOpenEmbedding.injective, mul_assoc, ← c.euler]
  have := tails_map c.j (Γ' := inertialOver p (F.L.map (c.j : Z.T.KK →+* Y.Ω)))
    (d' := d.1.toRingEquiv) (fun γ hγ => ?_) (c.action hd) htails
  · rwa [KummerForm.curve, adjoin_map, Set.image_insert_eq] at this
  obtain ⟨γ', hγ'⟩ := c.extend γ
  refine ⟨γ', ⟨?_, fun a ha => (hγ.2 a ha).imp fun b hb => ⟨?_, hb.2⟩⟩, hγ'⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (hγ' a).trans (congrArg c.j (hγ.1 a ha))
  · rw [← c.j.commutes, hγ', hb.1, c.j.commutes]

end Covering

theorem exists_covering {Y : LocalCurve X p} {T : Finset Y.Ω} {S : Subgroup X.E}
    (hY : Y.HasGoodReduction) (hT : adjoin (PadicAlgCl p) (T : Set Y.Ω) = Y.M) (hS : X.IsCover S)
    (hindex : S.relIndex X.Δ < p) :
    ∃ (Z : Fr p) (c : Covering Y T Z), (∀ d, c.hom d ∈ S) ∧ ∃ N, Z.IsModelOverPadicField N := by
  have : CompactSpace X.Δ := isCompact_iff_compactSpace.1 X.isCover_Δ.isCompact
  obtain ⟨v, hv⟩ := hY
  obtain ⟨Z, i, j, N, hg, hN, hTN, hj, -, hextend⟩ :=
    Top.main_lemma56 p Y.g Y.Ω X.Δ Y.M Y.h Y.ne_two Y.genus Y.group v T hv hT
  let c : Covering Y T Z :=
    { φ := i.symm.toMonoidHom
      j := j
      isOpenEmbedding := i.symm.toHomeomorph.isOpenEmbedding
      action := fun {u d} h a => by rw [← (hj a).2, i.eq_symm_apply.1 h]
      exists_eq := fun u _ => ⟨_, (i.symm_apply_apply _).symm⟩
      extend := hextend
      holds := fun a ha => (hTN ha).imp fun b hb =>
        ⟨(ProPGrothendieck.tower_mem_fixedField_top_iff Z.T b).1 (hN.2.2.1.le (subset_adjoin _ _ hb.1)), hb.2⟩
      euler := by
        rw [i.symm.toMonoidHom.range_eq_top_of_surjective i.symm.surjective, Subgroup.index_top,
          one_mul, hg] }
  obtain ⟨V, hV, Z', hZ', hN'⟩ := exists_isCoverOf hN
    (.comap c.φ i.symm.continuous ⟨S.subgroupOf X.Δ, (Extension.isCover_iff.1 hS).2⟩)
    ((Subgroup.index_comap_of_surjective _ i.symm.surjective).trans_lt hindex)
  obtain ⟨c', hc'⟩ := c.exists_comp hZ'
  exact ⟨Z', c', fun d' => (hc' d').elim fun d hd => hd.2 ▸ hV hd.1, hN'⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
