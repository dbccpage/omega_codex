import Gln.AnabelianGeometry.SectionConjecture.MovingPointSpecialisation.Uniqueness

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.MovingPointSpecialisation
open scoped IntermediateField Classical Cardinal

theorem typeOne (hRE : RiemannExistenceStatement) {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] {g : ℕ} (η : Place k F)
    (hk : #k ≤ 𝔠) (hF : IsCurve k F) (hg : genus k F = g) : ∃ (a b : Fin g → FundamentalGroupOutside k F {η.1}) (c : Fin 1 → FundamentalGroupOutside k F {η.1}), IsType a b c := by
  obtain ⟨a, b, c, h, -⟩ := hRE k F g 1 (fun _ => η) hk hF hg (Function.injective_of_subsingleton _)
  have h1 : ∃ (a b : Fin g → FundamentalGroupOutside k F (Set.range fun _ : Fin 1 => η.1)) (c : Fin 1 → _), IsType a b c := ⟨a, b, c, h⟩
  rwa [Set.range_const] at h1

theorem isUnr (hRR : RiemannRochStatement) (hRE : RiemannExistenceStatement) (hQ : Q) (hU : U) {Ω F L κ F' L' : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Field F] [Field L]
    [Algebra Ω F] [Algebra F L] [Field κ] [IsAlgClosed κ] [CharZero κ] [Field F'] [Field L'] [Algebra κ F'] [Algebra F' L'] [IsGalois F' L']
    (η : Place Ω F) (x : Place κ F') (hΩ : #Ω ≤ 𝔠) (hκ : #κ ≤ 𝔠) (hF : IsCurve Ω F) (hF' : IsCurve κ F') (hg : genus κ F' = genus Ω F)
    (hL : IsUnr Ω F {η.1} L) (hL' : UnramifiedOff κ L' {x.1}) (e : (L ≃ₐ[F] L) ≃* (L' ≃ₐ[F'] L')) (he : Continuous e.symm) :
    IsUnr κ F' {x.1} L' := by
  obtain ⟨g, hg', -⟩ := (hRR Ω F hF).riemannRoch
  obtain ⟨a, b, c, h⟩ := typeOne hRE η hΩ hF hg'
  obtain ⟨a', b', c', h'⟩ := typeOne hRE x hκ hF' (hg.trans hg')
  have := hU.galois Ω F L _ hL
  have := hU.galois Ω F (unr Ω F {η.1}) _ ⟨AlgEquiv.refl⟩
  have := hU.galois κ F' (unr κ F' {x.1}) _ ⟨AlgEquiv.refl⟩
  have := pf F (unr Ω F {η.1})
  have := pf F' (unr κ F' {x.1})
  obtain ⟨ψ⟩ := hL
  obtain ⟨φ⟩ := (hU.off κ F' L' _ hF').1 hL'
  let : Algebra L' (unr κ F' {x.1}) := φ.toRingHom.toAlgebra
  have : IsScalarTower F' L' (unr κ F' {x.1}) := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  let res : FundamentalGroupOutside κ F' {x.1} →* (L' ≃ₐ[F'] L') := AlgEquiv.restrictNormalHom L'
  have hres (σ : FundamentalGroupOutside κ F' {x.1}) (y : L') : φ (res σ y) = σ (φ y) := AlgEquiv.restrictNormal_commutes σ L' y
  have hinj := hQ.hopf _ _ g 1 a' b' c' a b c ((AlgEquiv.autCongr ψ).toMonoidHom.comp (e.symm.toMonoidHom.comp res)) h' h
    ((cont_of_comm (AlgEquiv.autCongr ψ).toMonoidHom ψ.symm.toRingEquiv.toRingHom fun σ y => by simp).comp
      (he.comp (cont_of_comm res φ.toRingHom hres)))
    ((AlgEquiv.autCongr ψ).surjective.comp (e.symm.surjective.comp (AlgEquiv.restrictNormalHom_surjective _)))
  refine ⟨AlgEquiv.ofBijective φ ⟨φ.injective, fun y => ?_⟩⟩
  have h1 : y ∈ φ.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup φ.fieldRange, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have h2 : res σ = 1 := AlgEquiv.ext fun y => φ.injective
      ((hres σ y).trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ⟨y, rfl⟩))
    obtain rfl : σ = 1 := hinj (by rw [map_one, MonoidHom.comp_apply, MonoidHom.comp_apply, h2, map_one, map_one])
    rfl
  exact h1

theorem adjoin_inv (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (t : F) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  refine le_antisymm ?_ ?_ <;> rw [IntermediateField.adjoin_simple_le_iff]
  · exact inv_mem (IntermediateField.mem_adjoin_simple_self k t)
  · exact inv_mem_iff.1 (IntermediateField.mem_adjoin_simple_self k t⁻¹)

theorem good_inv {Ω κ L L' : Type} [Field Ω] [Field κ] [Field L] [Field L'] [Algebra Ω L] [Algebra κ L'] {R : Red L L'} {ρ : Red Ω κ}
    {t : L} {t' : L'} (h : R.Good ρ t t') : R.Good ρ t⁻¹ t'⁻¹ :=
  { h with
    sends := inv h.sends (by rintro rfl; exact h.transcendental isAlgebraic_zero)
    transcendental := fun a => h.transcendental (IsAlgebraic.inv_iff.1 a)
    degree := by rw [adjoin_inv, adjoin_inv]; exact h.degree }

variable {k F Ω F₁ κ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Field F₁] [Algebra Ω F₁] [Field κ] [IsAlgClosed κ] [Algebra k κ]

theorem model (hRR : RiemannRochStatement) (hG : G) (hF : IsCurve k F) {i₁ : F →+* F₁} (h₁ : IsConstExt k F Ω F₁ i₁) (ρ : Red Ω κ)
    (hρ : Function.Surjective ρ.r) (hk : ∀ a, ρ.Sends (algebraMap k Ω a) (algebraMap k κ a)) (η : Place Ω F₁) :
    ∃ (F' : Type) (_ : Field F') (_ : Algebra κ F') (R : Red F₁ F') (i' : F →+* F') (t : F), IsConstExt k F κ F' i' ∧
      (∀ a, R.Sends (i₁ a) (i' a)) ∧ R.Good ρ (i₁ t) (i' t) ∧ ∃ a ∈ ρ.W, i₁ t - algebraMap Ω F₁ a ∈ η.1.nonunits := by
  obtain ⟨t, y, A, hA, h⟩ := hG k F hF
  obtain ⟨-, F', _, _, R, t', y', hR, hy, htop⟩ := h Ω κ F₁ i₁ ρ h₁ hρ fun a ha =>
    ⟨_, (map_ne_zero _).2 (by rintro rfl; exact hA ha), hk a⟩
  have hc (a : k) : R.Sends (i₁ (algebraMap k F a)) (algebraMap κ F' (algebraMap k κ a)) := by
    rw [h₁.comm]; exact hR.above.2 _ _ (hk a)
  have hW : (pull R i₁ (RingHom.id _)).W = ⊤ := by
    by_contra hn
    obtain ⟨a, ha⟩ := (hRR k F hF).value ⟨R.W.comap i₁, hn, fun a => (hc a).1⟩ t hR.sends.1
    rw [nonunits_comap, map_sub, ← zero_iff] at ha
    exact hR.transcendental (sub_eq_zero.1 (uniq (sub hR.sends (hc a)) ha) ▸ isAlgebraic_algebraMap _)
  obtain ⟨i', hi⟩ := hom_of_top hW
  have hi' (a : F) : R.Sends (i₁ a) (i' a) := by
    obtain ⟨_, h1, rfl⟩ := pull_sends.1 (hi a); exact h1
  obtain rfl := uniq hR.sends (hi' t)
  obtain rfl := uniq hy (hi' y)
  have h' : IsConstExt k F κ F' i' := ⟨fun a => uniq (hi' _) (hc a), ⟨t, hR.transcendental⟩,
    top_le_iff.1 (htop ▸ IntermediateField.adjoin.mono _ _ _ (by rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩))⟩
  obtain ⟨E, hE, hE'⟩ := ev η ((hRR Ω F₁ hR.curve).value η)
  have hR' : R.Good ρ (i₁ t⁻¹) (i' t⁻¹) := by simpa only [map_inv₀] using good_inv hR
  by_cases h1 : i₁ t ∈ E.W
  · obtain ⟨a, ha⟩ := ex h1
    by_cases h2 : a ∈ ρ.W
    · exact ⟨F', _, _, R, i', t, h', hi', hR, a, h2, (hE' _ _).1 ha⟩
    · refine ⟨F', _, _, R, i', t⁻¹, h', hi', hR', a⁻¹, (ρ.W.mem_or_inv_mem a).resolve_left h2, (hE' _ _).1 ?_⟩
      rw [map_inv₀]
      exact inv ha (by rintro rfl; exact h2 ρ.W.zero_mem)
  · refine ⟨F', _, _, R, i', t⁻¹, h', hi', hR', 0, ρ.W.zero_mem, (hE' _ _).1 ?_⟩
    rw [map_inv₀, zero_iff, ValuationSubring.inv_mem_nonunits_iff]
    exact Or.inr h1

variable {F' Λ F₂ : Type} [Field F'] [Algebra κ F'] [Field Λ] [IsAlgClosed Λ] [Algebra k Λ] [Algebra κ Λ] [IsScalarTower k κ Λ]
  [Field F₂] [Algebra Λ F₂]

theorem middle (hC : ConstExt) (hF : IsCurve k F) {i' : F →+* F'} (h' : IsConstExt k F κ F' i') {i₂ : F →+* F₂}
    (h₂ : IsConstExt k F Λ F₂ i₂) : ∃ u : F' →+* F₂, (∀ a, u (i' a) = i₂ a) ∧ IsConstExt κ F' Λ F₂ u := by
  obtain ⟨t, ht⟩ := h₂.free
  obtain ⟨u, ⟨h1, h2⟩, -⟩ := (hC.disjoint k F κ F' i' (trdeg_one hF) hF.const h').2.1 F₂ i₂ ((algebraMap Λ F₂).comp (algebraMap κ Λ))
    (fun a => by rw [h₂.comm, IsScalarTower.algebraMap_apply k κ Λ]; rfl) ⟨t, fun h => ht (by
      let j := (algebraMap Λ F₂).comp (algebraMap κ Λ)
      refine h.ringHom_of_comp_eq ((algebraMap κ Λ).comp (RingHom.rangeRestrictFieldEquiv j).symm.toRingHom) (RingHom.id F₂)
        (RingHom.injective _) ?_
      ext a
      obtain ⟨b, rfl⟩ := (RingHom.rangeRestrictFieldEquiv j).surjective a
      simp [j]
      rfl)⟩
  have h3 (a : F) : u (i' a) = i₂ a := RingHom.congr_fun h1 a
  refine ⟨u, h3, fun a => RingHom.congr_fun h2 a, ⟨i' t, by rwa [h3]⟩, top_le_iff.1 (h₂.top ▸ IntermediateField.adjoin.mono _ _ _ ?_)⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨_, h3 a⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem above (hRR : RiemannRochStatement) (hC : ConstExt) (hF : IsCurve k F) {i₁ : F →+* F₁} (h₁ : IsConstExt k F Ω F₁ i₁) {i' : F →+* F'}
    (h' : IsConstExt k F κ F' i') {i₂ : F →+* F₂} (h₂ : IsConstExt k F Λ F₂ i₂) {u : F' →+* F₂} (hu : ∀ a, u (i' a) = i₂ a)
    (hu' : IsConstExt κ F' Λ F₂ u) {ρ : Red Ω κ} {R : Red F₁ F'} (hR : ∀ a, R.Sends (i₁ a) (i' a)) {t : F} (ht : Transcendental κ (i' t))
    (η : Place Ω F₁) (x' : Place κ F') (x : Place Λ F₂) (htη : i₁ t ∈ η.1) (hsp : R.SpecialisesTo₃ ρ (i₁ t) η.1 x'.1)
    (hx : ∀ a b b', i₁ a - algebraMap Ω F₁ b ∈ η.1.nonunits → ρ.Sends b b' → i₂ a - algebraMap Λ F₂ (algebraMap κ Λ b') ∈ x.1.nonunits) :
    {w | IsPlace Λ w ∧ w.comap u ∈ ({x'.1} : Set _)} = {x.1} := by
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective
  have hF₁ := (hC.curve k F Ω F₁ i₁ hF h₁).1
  have hF' := (hC.curve k F κ F' i' hF h').1
  have hF₂ := (hC.curve k F Λ F₂ i₂ hF h₂).1
  have htk : Transcendental k t := fun h => by
    obtain ⟨a, rfl⟩ := hF.const t h
    exact ht (h'.comm a ▸ isAlgebraic_algebraMap _)
  have := ((hRR k F hF).poles t htk).1
  have : Algebra.IsAlgebraic (Algebra.adjoin k {t}) F := IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have hint (a : F) (ha : IsIntegral (Algebra.adjoin k {t}) a) : IsIntegral (Algebra.adjoin Ω {i₁ t}) (i₁ a) := by
    refine ha.map_of_comp_eq ((i₁.comp (algebraMap (Algebra.adjoin k {t}) F)).codRestrict (Algebra.adjoin Ω {i₁ t}) ?_) i₁ rfl
    rintro ⟨c, hc⟩
    change i₁ c ∈ _
    induction hc using Algebra.adjoin_induction with
    | mem c hc => exact hc ▸ Algebra.self_mem_adjoin_singleton _ _
    | algebraMap c => rw [h₁.comm]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
  have hη (c : Algebra.adjoin Ω {i₁ t}) : algebraMap _ F₁ c ∈ η.1 := by
    obtain ⟨c, hc⟩ := c
    change c ∈ _
    induction hc using Algebra.adjoin_induction with
    | mem c hc => exact hc ▸ htη
    | algebraMap c => exact η.2.mem c
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  obtain ⟨E, hE, hE'⟩ := ev x ((hRR Λ F₂ hF₂).value x)
  have hEs (a b) : (pull E i₂ (RingHom.id Λ)).Sends a b ↔ i₂ a - algebraMap Λ F₂ b ∈ x.1.nonunits := by simp [pull_sends, hE']
  have only (w : Place Λ F₂) (hw : w.1.comap u = x'.1) : w = x := by
    obtain ⟨D, hD, hD'⟩ := ev w ((hRR Λ F₂ hF₂).value w)
    have hDs (a b) : (pull D i₂ (RingHom.id Λ)).Sends a b ↔ i₂ a - algebraMap Λ F₂ b ∈ w.1.nonunits := by simp [pull_sends, hD']
    have hag := agree (B := Algebra.adjoin k {t}) (pull E i₂ (RingHom.id Λ)) (pull D i₂ (RingHom.id Λ)) fun a ha => by
      obtain ⟨b, hb⟩ := (hRR Ω F₁ hF₁).value η _ (mem_of_isIntegral η.1 hη (hint a ha))
      obtain ⟨b', h1, h2⟩ := hsp _ _ b (hint a ha) (hR a) hb
      rw [← hw, nonunits_comap, map_sub, hu, hu'.comm] at h2
      exact ⟨_, (hEs _ _).2 (hx a b b' hb h1), (hDs _ _).2 h2⟩
    refine ((hC.disjoint k F Λ F₂ i₂ (trdeg_one hF) hF.const h₂).2.2 (pull E i₂ (RingHom.id Λ)) (Or.inl inferInstance) fun a => ?_).unique
      ⟨hD ▸ W_eq hag, fun a b h => (hDs _ _).1 (hag a b h)⟩ ⟨hE ▸ rfl, fun a b h => (hEs _ _).1 h⟩
    rw [hEs, h₂.comm, sub_self]
    exact zero_mem _
  obtain ⟨D, hD, hD'⟩ := ev x' ((hRR κ F' hF').value x')
  obtain ⟨w, ⟨hw, -⟩, -⟩ := (hC.disjoint κ F' Λ F₂ u (trdeg_one hF') hF'.const hu').2.2 (pull D (RingHom.id _) (algebraMap κ Λ))
    (Or.inl inferInstance) fun a => pull_sends.2 ⟨a, (hD' _ _).2 (by simp), rfl⟩
  have hw' : w.1.comap u = x'.1 := hw.trans hD
  obtain rfl := only w hw'
  ext v
  exact ⟨fun h => congrArg Subtype.val (only ⟨v, h.1⟩ h.2), by rintro rfl; exact ⟨w.2, hw'⟩⟩

end SectionsAndComplements.FunctionField₂.MovingPointSpecialisation
