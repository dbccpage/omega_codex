import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.ValuationComap

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable {M : Type} [Field M] [Algebra F M] [IsGalois F M] [Algebra k M] [IsScalarTower k F M]

theorem stabiliser_action_finite_level {O : ValuationSubring M} {V : Place k F} {t : F} (hO : O.comap (algebraMap F M) = V.1)
    (ht : IsUnif V t) (E : IntermediateField F M) [FiniteDimensional F E] [IsGalois F E] :
    ∃ (s : M) (e : ℕ), s ∈ E ∧ s ≠ 0 ∧ 0 < e ∧ e ∣ Module.finrank F E ∧
      O.valuation (algebraMap F M t) = O.valuation s ^ e ∧
      (∀ x ∈ E, x ≠ 0 → ∃ j : ℤ, O.valuation x = O.valuation s ^ j) ∧
      (∀ x ∈ E, O.valuation x = 1 → ∃ c : k, c ≠ 0 ∧ congruentToConstant O x c) ∧
      (∀ σ : M ≃ₐ[F] M, stabilisesValuationRing O σ → ∃ c : k, c ^ e = 1 ∧ actsByConstant O σ s c) ∧
      (∀ σ : M ≃ₐ[F] M, stabilisesValuationRing O σ → actsByConstant O σ s (1 : k) → ∀ x ∈ E, σ x = x) ∧
      (∀ c : k, c ^ e = 1 → ∃ σ : M ≃ₐ[F] M, stabilisesValuationRing O σ ∧ actsByConstant O σ s c) := by
  classical
  letI : Algebra (RatFunc k) E := ((algebraMap F E).comp (algebraMap (RatFunc k) F)).toAlgebra
  haveI : IsScalarTower (RatFunc k) F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional (RatFunc k) E := Module.Finite.trans F E
  haveI : IsScalarTower k (RatFunc k) E := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) F E, ← IsScalarTower.algebraMap_apply k (RatFunc k) F,
      ← IsScalarTower.algebraMap_apply k F E])
  set iE := algebraMap E M
  have hkM : ∀ c : k, algebraMap k M c ∈ O := fun c => by
    rw [IsScalarTower.algebraMap_apply k F M, ← ValuationSubring.mem_comap, hO]; exact V.2.1 c
  have hFE : algebraMap F M = iE.comp (algebraMap F E) := IsScalarTower.algebraMap_eq F E M
  have hkE : ∀ c : k, iE (algebraMap k E c) = algebraMap k M c := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E, ← RingHom.comp_apply, ← hFE,
      ← IsScalarTower.algebraMap_apply k F M]
  let W : Place k E := ⟨O.comap iE, fun c => by
      rw [ValuationSubring.mem_comap, hkE]; exact hkM c, by
      intro h
      apply V.2.2
      rw [← hO, hFE, ← ValuationSubring.comap_comap, h]
      ext z; simp⟩
  have hW : W.1.comap (algebraMap F E) = V.1 := by
    rw [← hO, hFE, ← ValuationSubring.comap_comap]
  have hlt : ∀ z : E, W.1.valuation z < 1 ↔ O.valuation (iE z) < 1 := fun z => comap_valuation_lt_one_iff₆ iE O z
  obtain ⟨sE, hs⟩ := exists_isUnif_thm W
  obtain ⟨hdvd, h2, h3, h4⟩ := stab_fin W V hW ht hs
  set tE := algebraMap F E t
  have ht0 : t ≠ 0 := ht.1
  have htE0 : tE ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).2 ht0
  have htlt : W.1.valuation tE < 1 := by
    have h := ht.2.1
    rw [← hW] at h
    exact (comap_valuation_lt_one_iff₆ _ _ t).1 h
  have hord1 : 1 ≤ ord W tE := ((val_lt_one_iff W tE).1 htlt).resolve_left htE0
  set e := (ord W tE).toNat
  have he : (e : ℤ) = ord W tE := Int.toNat_of_nonneg (by omega)
  have hsE0 : sE ≠ 0 := hs.1
  have hpow : ∀ x : E, x ≠ 0 → O.valuation (iE x) = O.valuation (iE sE) ^ ord W x := fun x hx =>
    valuation_map_eq_zpow_of_comap iE O hsE0 _ (ord_spec W hs hx)
  have hstb : ∀ σ : M ≃ₐ[F] M, stabilisesValuationRing O σ → ∀ z : E, z ∈ W.1 ↔ σ.restrictNormal E z ∈ W.1 := by
    intro σ hσ z
    change iE z ∈ O ↔ iE (σ.restrictNormal E z) ∈ O
    rw [AlgEquiv.restrictNormal_commutes]
    exact hσ _
  have hact : ∀ (σ : M ≃ₐ[F] M) (c : k), W.1.valuation (σ.restrictNormal E sE / sE - algebraMap k E c) < 1 ↔
      actsByConstant O σ (iE sE) c := by
    intro σ c
    rw [hlt, map_sub, map_div₀, AlgEquiv.restrictNormal_commutes, hkE]
    rfl
  refine ⟨iE sE, e, (sE).2, (map_ne_zero_iff _ iE.injective).2 hsE0, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdvd
  · rw [hFE, RingHom.comp_apply, hpow tE htE0, ← he, zpow_natCast]
  · intro x hx hx0
    refine ⟨ord W ⟨x, hx⟩, ?_⟩
    exact hpow ⟨x, hx⟩ (fun h => hx0 (congrArg Subtype.val h))
  · intro x hx hv
    set xE : E := ⟨x, hx⟩
    have hxW : xE ∈ W.1 := by
      change iE xE ∈ O
      rw [← O.valuation_le_one_iff]; exact le_of_eq hv
    obtain ⟨c, hc⟩ := ord_value W (f := xE) (g := 1) one_ne_zero (ord_one W)
      (Or.inr ((mem_iff_ord W xE).1 hxW))
    have hc' : W.1.valuation (xE - algebraMap k E c) < 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      rcases hc with h | h
      · rw [h, map_zero]; exact zero_lt_one
      · exact (val_lt_one_iff W _).2 (Or.inr (by simpa using h))
    rw [hlt, map_sub, hkE] at hc'
    refine ⟨c, fun h0 => ?_, hc'⟩
    rw [h0, map_zero, sub_zero] at hc'
    change O.valuation x < 1 at hc'
    rw [hv] at hc'
    exact lt_irrefl _ hc'
  · intro σ hσ
    obtain ⟨c, hc1, hc2⟩ := h2 (σ.restrictNormal E) (hstb σ hσ)
    exact ⟨c, hc1, (hact σ c).1 hc2⟩
  · intro σ hσ h1 x hx
    have h5 := h3 (σ.restrictNormal E) (hstb σ hσ) (by
      have := (hact σ 1).2 h1
      rwa [map_one] at this)
    have h6 := AlgEquiv.restrictNormal_commutes σ E ⟨x, hx⟩
    rw [h5] at h6
    exact h6.symm
  · intro c hc
    obtain ⟨σ', hσ'1, hσ'2⟩ := h4 c hc
    set σ1 : M ≃ₐ[F] M := σ'.liftNormal M
    have hr : σ1.restrictNormal E = σ' := σ'.restrict_liftNormal M
    have hcj : ∀ x : E, algebraMap E M x ∈ O ↔ algebraMap E M x ∈ O.comap (σ1 : M →+* M) := by
      intro x
      rw [ValuationSubring.mem_comap]
      change iE x ∈ O ↔ σ1 (iE x) ∈ O
      rw [← AlgEquiv.restrictNormal_commutes, hr]
      exact hσ'1 x
    obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois O (O.comap (σ1 : M →+* M)) hcj
    refine ⟨σ1 * δ.restrictScalars F, fun z => ?_, ?_⟩
    · rw [hδ z, ValuationSubring.mem_comap]; rfl
    · have hδs : δ (iE sE) = iE sE := δ.commutes sE
      have : (σ1 * δ.restrictScalars F) (iE sE) = σ1 (iE sE) := by
        change σ1 (δ (iE sE)) = _
        rw [hδs]
      unfold actsByConstant
      rw [this]
      have h7 := (hact σ1 c).1 (by rw [hr]; exact hσ'2)
      exact h7

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
