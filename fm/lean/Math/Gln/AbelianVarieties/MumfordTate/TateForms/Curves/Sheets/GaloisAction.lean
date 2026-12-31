import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.SheetSumDefs

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG IntermediateField
theorem oGal (h : FixedAlgebraicElement) (h' : DeckGroupFreeAction) : SheetSumGaloisStatement := by
  intro K₀ n g l _ Φ K _ _ _ _ p _ φ₀ L _ _
  classical
  have hEk : ∀ k : Subfield ℂ_[p], (∀ r, φ₀ r ∈ k) → ∀ y ∈ adjoin ℚ (Set.range φ₀), y ∈ k := by
    intro k hk y hy
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hy
    refine (Subfield.closure_le.mpr ?_) hy
    rintro _ (⟨q, rfl⟩ | ⟨r, rfl⟩)
    · rw [eq_ratCast]; exact SubfieldClass.ratCast_mem k q
    · exact hk r
  have mkE : ∀ τ : ℂ_[p] ≃+* ℂ_[p], (∀ r, τ (φ₀ r) = φ₀ r) →
      ∃ τ' : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p], ∀ y, τ' y = τ y := by
    intro τ hτ
    exact ⟨AlgEquiv.ofRingEquiv (f := τ) (fun y => hEk (RingHom.eqLocusField τ.toRingHom (RingHom.id _)) hτ y.1 y.2),
      fun y => rfl⟩
  have hLE : ∀ r, φ₀ r ∈ L := fun r => L.algebraMap_mem ⟨φ₀ r, subset_adjoin ℚ _ ⟨r, rfl⟩⟩
  have halg : ∀ {R : Type} [CommRing R] (k : Subfield ℂ_[p]) (ψ : R →+* k) (q : Polynomial R) (z : ℂ_[p]),
      q.map ψ ≠ 0 → q.eval₂ (k.subtype.comp ψ) z = 0 → IsAlgebraic k z := by
    intro R _ k ψ q z hq hz
    refine ⟨q.map ψ, hq, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hz
  obtain ⟨Γ, _, _, res, hsurj, hres⟩ : ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ)
      (res : (ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p]) →* Γ), Function.Surjective res ∧
        ∀ a b, res a = res b ↔ ∀ x ∈ L, a x = b x := by
    refine ⟨_, inferInstance, Fintype.ofFinite _, (AlgEquiv.restrictNormalHom L).rangeRestrict,
      MonoidHom.rangeRestrict_surjective _, fun a b => ?_⟩
    constructor
    · intro hab x hx
      have := congrArg (fun e => ((e.1 ⟨x, hx⟩ : L) : ℂ_[p])) hab
      exact (AlgEquiv.restrictNormalHom_apply L a ⟨x, hx⟩).symm.trans
        (this.trans (AlgEquiv.restrictNormalHom_apply L b ⟨x, hx⟩))
    · intro hab
      apply Subtype.ext
      apply AlgEquiv.ext
      intro y
      apply Subtype.ext
      exact (AlgEquiv.restrictNormalHom_apply L a y).trans
        ((hab _ y.2).trans (AlgEquiv.restrictNormalHom_apply L b y).symm)
  refine ⟨Γ, inferInstance, inferInstance, res, fun τ x hx => ?_, ?_⟩
  · show τ ((⟨x, hx⟩ : L) : ℂ_[p]) ∈ L
    rw [← AlgEquiv.restrictNormalHom_apply]
    exact SetLike.coe_mem _
  intro N X φ rep hφ hrep
  have hmulG : ∀ (γ γ' : X.G) f, (γ * γ').1 f = γ.1 (γ'.1 f) := fun _ _ _ => rfl
  have hinvL : ∀ (γ : X.G) f, γ.1 ((γ⁻¹).1 f) = f := fun γ f => by
    show (γ * γ⁻¹).1 f = f
    rw [mul_inv_cancel]; rfl
  have hinvR : ∀ (γ : X.G) f, (γ⁻¹).1 (γ.1 f) = f := fun γ f => by
    show (γ⁻¹ * γ).1 f = f
    rw [inv_mul_cancel]; rfl
  have hφr : ∀ (f : X.S) (hf : f.1 ∈ RegK Φ K), φ f = φ₀ ⟨f.1, hf⟩ := by
    intro f hf; rw [← hφ]; rfl
  have hall : ∀ a : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p], ∃ γ : X.G, ∀ f, φ (γ.1 f) = a (φ f) := by
    intro a
    obtain ⟨σ, hσ, hσf⟩ := (X.sep ℂ_[p] φ).2.1 ((a : ℂ_[p] →+* ℂ_[p]).comp φ) (fun f hf => by
      rw [RingHom.comp_apply, hφr f hf]
      exact a.commutes ⟨φ₀ ⟨f.1, hf⟩, subset_adjoin ℚ _ ⟨_, rfl⟩⟩)
    exact ⟨⟨σ, hσ⟩, fun f => (hσf f).symm⟩
  have h11 : ∀ f, φ ((1 : X.G).1 f) = (1 : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p]) (φ f) := fun f => rfl
  have hmul : ∀ (γ γ' : X.G) (a a' : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p]),
      (∀ f, φ (γ.1 f) = a (φ f)) → (∀ f, φ (γ'.1 f) = a' (φ f)) →
        (∀ f, φ ((γ * γ').1 f) = (a * a') (φ f)) ∧ ∀ f, φ ((γ⁻¹).1 f) = a⁻¹ (φ f) := by
    intro γ γ' a a' ha ha'
    refine ⟨fun f => ?_, fun f => ?_⟩
    · rw [hmulG, ha, ha', AlgEquiv.mul_apply]
    · apply a.injective
      rw [← ha, hinvL]
      exact (AlgEquiv.apply_symm_apply a (φ f)).symm
  have h1res : ∀ a : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p], (∀ f, φ ((1 : X.G).1 f) = a (φ f)) → res a = 1 := by
    intro a ha
    rw [← map_one res, hres]
    intro x hx
    rw [AlgEquiv.one_apply]
    exact hrep.2.2 a (fun f => (ha f).symm) x hx
  have hrepE : ∀ σ σ' : X.G, rep σ = rep σ' ↔ ∃ a : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p],
      ∀ f, φ ((σ * σ'⁻¹).1 f) = a (φ f) := by
    intro σ σ'
    rw [hrep.1]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, fun f => by rw [hmulG, ha, hinvL]⟩
    · rintro ⟨a, ha⟩; exact ⟨a, fun f => by rw [← ha, hmulG, hinvR]⟩
  obtain ⟨κ, mv, hbij, hκ, hact⟩ := h' X.G (ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p]) Γ
    (fun γ τ => ∀ f, φ (γ.1 f) = τ (φ f)) res rep hsurj h11 hmul h1res hrepE hrep.2.1 hall
  beta_reduce at hκ hact
  refine ⟨κ, mv, ⟨hbij, fun k hk x hx => ?_, fun σ τ => ?_⟩, ?_⟩
  · have hk0 : ∀ r, φ₀ r ∈ k := fun r => by rw [← hφ]; exact hk _
    apply h ℂ_[p] k x
    · obtain ⟨q, hq0, hqx⟩ := (IsAlgebraic.of_finite (adjoin ℚ (Set.range φ₀)) (⟨x, hx⟩ : L)).algebraMap (A := ℂ_[p])
      let ψ : adjoin ℚ (Set.range φ₀) →+* k :=
        (adjoin ℚ (Set.range φ₀)).val.toRingHom.codRestrict k (fun y => hEk k hk0 y.1 y.2)
      have hψ : k.subtype.comp ψ = algebraMap (adjoin ℚ (Set.range φ₀)) ℂ_[p] := RingHom.ext fun _ => rfl
      refine halg k ψ q x ?_ (by rw [hψ]; exact hqx)
      rw [Ne, Polynomial.map_eq_zero_iff (fun a b hab => Subtype.ext (by have h2 := congrArg Subtype.val hab; exact h2))]
      exact hq0
    · intro τ hτ
      obtain ⟨τ', hτ'⟩ := mkE τ (fun r => hτ _ (hk0 r))
      rw [← hτ']
      exact hrep.2.2 τ' (fun f => by rw [hτ']; exact hτ _ (hk f)) x hx
  · rw [hκ]
    constructor
    · rintro ⟨a, ha, hE⟩
      exact ⟨a, (hres a τ).1 ha, fun f => by rw [← hE, hmulG, hinvR]⟩
    · rintro ⟨a, ha, hE⟩
      exact ⟨a, (hres a τ).2 ha, fun f => by rw [hmulG, hE, hinvL]⟩
  intro P c c' b e F hF
  subst hF
  have key : ∀ τ : ℂ_[p] ≃ₐ[adjoin ℚ (Set.range φ₀)] ℂ_[p],
      τ (φ (∑ σ, (if κ σ = c' ∧ P (rep σ) then (mv σ c).1 b * σ.1 e else 0))) =
        ∑ σ, if κ σ = res τ * c' ∧ P (rep σ) then φ ((mv σ c).1 b) * φ (σ.1 e) else 0 := by
    intro τ
    obtain ⟨γ, hγ⟩ := hall τ
    rw [← hγ, map_sum, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft γ) _ _ (fun σ => ?_)
    obtain ⟨h1, h2, h3⟩ := hact γ τ σ hγ
    simp only [Equiv.coe_mulLeft, h1, h2, h3, mul_right_inj]
    split_ifs <;> simp only [map_mul, map_zero, hmulG]
  have hm : φ (∑ σ, (if κ σ = c' ∧ P (rep σ) then (mv σ c).1 b * σ.1 e else 0)) ∈ L.toSubfield := by
    apply h ℂ_[p] L.toSubfield
    · obtain ⟨q, hqm, hq⟩ := X.int _ (∑ σ, (if κ σ = c' ∧ P (rep σ) then (mv σ c).1 b * σ.1 e else 0)).2
      let ψ : RegK Φ K →+* L.toSubfield := φ₀.codRestrict L.toSubfield hLE
      refine halg L.toSubfield ψ q _ (hqm.map ψ).ne_zero ?_
      have hψ : L.toSubfield.subtype.comp ψ = φ.comp (Subring.inclusion X.le) := by
        rw [hφ]; rfl
      rw [hψ, ← Polynomial.hom_eval₂]
      refine (congrArg φ (?_ : _ = (0 : X.S))).trans (map_zero φ)
      apply Subtype.ext
      exact (Polynomial.hom_eval₂ q _ X.S.subtype _).trans hq
    · intro τ hτ
      obtain ⟨τ', hτ'⟩ := mkE τ (fun r => hτ _ (hLE r))
      have h1 : res τ' = 1 := by
        rw [← map_one res, hres]
        intro x hx
        rw [hτ', AlgEquiv.one_apply]
        exact hτ x hx
      rw [← hτ', key τ', h1, one_mul, map_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      split_ifs <;> simp only [map_mul, map_zero]
  exact ⟨hm, key⟩

end MumfordTateTateForms.LU
