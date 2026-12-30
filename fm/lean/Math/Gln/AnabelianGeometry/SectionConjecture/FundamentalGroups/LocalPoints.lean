import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.UniversalCoverConstantExtension

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
namespace SectionLocalPoints
open scoped IntermediateField Cardinal

theorem nonunits_comap {L L' : Type} [Field L] [Field L'] (u : L →+* L') (w : ValuationSubring L') (x : L) :
    x ∈ (w.comap u).nonunits ↔ u x ∈ w.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero]; rfl

variable {K F k F' : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field k] [Algebra K k] [Field F'] [Algebra k F']
  (ι : AlgebraicClosure K →ₐ[K] unr K F ∅) (s : Gal K →ₜ* FundamentalGroupOutside K F ∅) (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure k)
  (ι' : AlgebraicClosure k →ₐ[k] unr k F' ∅) {i : F →+* F'}

theorem exists_emb (hU : U) (hF : IsCurve K F) (hi : IsConstExt K F k F' i) : ∃ u : unr K F ∅ →+* unr k F' ∅,
    (∀ a, u (algebraMap F _ a) = algebraMap F' _ (i a)) ∧ ∀ a, u (ι a) = ι' (j a) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨u, hu⟩ := hU.map K F _ k F' _ ∅ ∅ i ⟨.refl⟩ ⟨.refl⟩ fun w hw _ => or_iff_not_imp_left.2 fun h =>
    ⟨⟨h, fun a => by change i _ ∈ w; rw [hi.comm]; exact hw.mem _⟩, by simp⟩
  replace hu (a) : u (algebraMap F _ a) = algebraMap F' _ (i a) := RingHom.congr_fun hu a
  let : Algebra K (unr k F' ∅) := ((algebraMap k _).comp (algebraMap K k)).toAlgebra
  let f₁ : AlgebraicClosure K →ₐ[K] unr k F' ∅ := { u.comp (ι : AlgebraicClosure K →+* _) with
    commutes' := fun a => by
      change u (ι _) = algebraMap k _ (algebraMap K k a)
      rw [ι.commutes, IsScalarTower.algebraMap_apply K F, hu, hi.comm, ← IsScalarTower.algebraMap_apply] }
  let f₂ : AlgebraicClosure K →ₐ[K] unr k F' ∅ := { (ι' : AlgebraicClosure k →+* _).comp (j : AlgebraicClosure K →+* _) with
    commutes' := fun a => by
      change ι' (j _) = algebraMap k _ (algebraMap K k a)
      rw [j.commutes, IsScalarTower.algebraMap_apply K k, ι'.commutes] }
  let := (f₁ : AlgebraicClosure K →+* unr k F' ∅).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (unr k F' ∅) := .of_algebraMap_eq fun a => (f₁.commutes a).symm
  obtain ⟨g, hg⟩ := constantProjection_surjective hF ι (f₂.restrictNormal' (AlgebraicClosure K))
  refine ⟨u.comp (g : unr K F ∅ →+* _), fun a => by simp [hu], fun a => ?_⟩
  have := f₂.restrictNormal_commutes (AlgebraicClosure K) a
  exact (congrArg u ((constantProjection_eq_iff ι g _).1 hg a)).trans this

theorem point (hB : B) (hU : U) (hC : ConstExt) (hk : #k ≤ 𝔠) (hF : IsCurve K F) (hi : IsConstExt K F k F' i) (hP : Fixes k F')
    (hs : ∀ σ a, s σ (ι a) = ι (σ a)) {res : Gal k →ₜ* Gal K} (hr : IsRes j res) :
    (∃ z, IsPoint ι s j res z) ∧ ∀ w w', IsPlace K w → IsPlace K w' → (∀ σ x, s σ x ∈ w ↔ x ∈ w) → (∀ σ x, s σ x ∈ w' ↔ x ∈ w') →
      w = w' := by
  obtain ⟨ι'⟩ := nonempty_ι (k := k) (F := F') ∅
  obtain ⟨u, hu, hu'⟩ := exists_emb ι j ι' hU hF hi
  have hF' := (hC.curve K F k F' i hF hi).1
  let := (ι : AlgebraicClosure K →+* unr K F ∅).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (unr K F ∅) := .of_algebraMap_eq fun a => (ι.commutes a).symm
  let := (ι' : AlgebraicClosure k →+* unr k F' ∅).toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (unr k F' ∅) := .of_algebraMap_eq fun a => (ι'.commutes a).symm
  let := (j : AlgebraicClosure K →+* AlgebraicClosure k).toAlgebra
  have hkb : #(AlgebraicClosure k) ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max k _).trans (max_le hk Cardinal.aleph0_le_continuum)
  have hc : IsConstExt (AlgebraicClosure K) (unr K F ∅) (AlgebraicClosure k) (unr k F' ∅) u :=
    constExt_unr hB hU hC hkb hF hi ⟨.refl⟩ ⟨.refl⟩ u hu hu'
  obtain ⟨s', h1, h2⟩ := exists_section hC hF hi hu hc (s.comp res) fun σ a => by
    change u (s (res σ) (ι a)) = ι' (σ (j a))
    rw [hs, hu', hr.comm]
  replace h1 : ∀ σ a, s' σ (ι' a) = ι' (σ a) := h1
  replace h2 : ∀ σ x, s' σ (u x) = u (s (res σ) x) := h2
  obtain ⟨v, ⟨hv, hfix⟩, huniq⟩ := hP ι' s' h1
  constructor
  · let z : Red (unr K F ∅) (AlgebraicClosure k) :=
      ⟨v.comap u, (red hF' ι' hv).comp ((u.comp (v.comap u).subtype).codRestrict v fun x => x.2), fun x =>
        (red_eq_zero_iff hF' ι' hv _).trans (nonunits_comap u v x).symm⟩
    refine ⟨z, fun a => ⟨?_, (red_eq_iff hF' ι' hv _ _).2 ?_⟩, fun σ y y' ⟨h, e⟩ => ⟨?_, (red_eq_iff hF' ι' hv _ _).2 ?_⟩⟩
    · change u _ ∈ v
      rw [hu']; exact hv.ι_mem ι' _
    · change u (ι a) - _ ∈ _
      rw [hu', sub_self]; exact zero_mem _
    · change u _ ∈ v
      rw [← h2, hfix]; exact h
    · change u (s (res σ) y) - _ ∈ _
      rw [← h2, ← h1, ← map_sub, Carries.nonunits (hfix σ)]
      exact (red_eq_iff hF' ι' hv _ _).1 e
  · suffices h : ∀ w, IsPlace K w → (∀ σ x, s σ x ∈ w ↔ x ∈ w) → w = v.comap u from
      fun w w' a b c d => (h w a c).trans (h w' b d).symm
    intro w hw hfw
    let z : Red (unr K F ∅) (AlgebraicClosure k) := ⟨w, (j : AlgebraicClosure K →+* _).comp (red hF ι hw), fun x =>
      (map_eq_zero j).trans (red_eq_zero_iff hF ι hw x)⟩
    have hz (σ a b) : z.Sends a b → z.Sends (s (res σ) a) (σ b) := by
      rintro ⟨h, rfl⟩
      refine ⟨(hfw _ _).2 h, (congrArg j ((red_eq_iff hF ι hw _ _).2 ?_)).trans (hr.comm σ (red hF ι hw ⟨a, h⟩))⟩
      rw [← hs, ← map_sub, Carries.nonunits (hfw _)]
      exact (red_eq_iff hF ι hw ⟨a, h⟩ _).1 rfl
    obtain ⟨w₁, ⟨e1, e2⟩, e3⟩ := (hC.disjoint _ _ _ _ u (trdeg_eq_one hF) (fun a ha => minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral))) hc).2.2 z (.inl inferInstance)
      fun a => ⟨hw.ι_mem ι a, congrArg j (red_ι hF ι hw a)⟩
    have hw₁ : IsPlace k w₁.1 := ⟨w₁.2.ne, fun a => ι'.commutes a ▸ w₁.2.mem _⟩
    rw [← huniq w₁.1 ⟨hw₁, fun σ => ?_⟩, e1]
    have hcar : Carries (s' σ) (push (s' σ).symm w₁.1) w₁.1 := fun _ => Iff.rfl
    have hpl := (carries_push (s' σ).symm w₁.1).isPlace hw₁
    have := e3 ⟨push (s' σ).symm w₁.1, hpl.ne, hpl.ι_mem ι'⟩ ⟨SetLike.ext fun x => ?_, fun a b hab => ?_⟩
    · intro x
      rw [hcar x]
      exact SetLike.ext_iff.1 (congrArg Subtype.val this) x
    · change s' σ (u x) ∈ w₁.1 ↔ x ∈ w
      rw [h2, ← hfw (res σ) x]
      exact SetLike.ext_iff.1 e1 _
    · change u a - ι' b ∈ _
      rw [← hcar.nonunits, map_sub, h1, h2]
      exact e2 _ _ (hz σ a b hab)

end SectionLocalPoints

theorem pt_of (hP : P) (hM : M) (hB : B) (hU : U) (hC : ConstExt) (hD : D) : SectionHasLocalPoints := by
  intro K F _ _ _ _ ι s hF hg hs v j res hr
  obtain ⟨hk, p, _, _, _⟩ := hD.padic K v
  obtain ⟨F', _, _, i, hi⟩ := hC.ex K F (v.adicCompletion K) hF
  obtain ⟨hF', hg', -⟩ := hC.curve K F _ F' i hF hi
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  exact SectionLocalPoints.point ι s j hB hU hC hk hF hi (hP p _ F' hF' (hM.nonAb _ F' hk hF' (hg.trans hg'))) hs hr

end SectionsAndComplements.FunctionField₂
