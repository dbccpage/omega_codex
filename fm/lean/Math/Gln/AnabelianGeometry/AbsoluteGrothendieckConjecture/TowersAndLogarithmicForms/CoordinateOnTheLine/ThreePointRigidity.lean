import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ThreePointCoordinate

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem div_mem_valuationSubring_of_valuation_le (O : ValuationSubring F) {a b : F} (hb : b ≠ 0) (h : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hb))]
  exact h

theorem inv_mem_valuationSubring_of_not_valuation_lt_one (O : ValuationSubring F) {a : F} (ha : a ∈ O) (h : ¬ O.valuation a < 1) : a⁻¹ ∈ O := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  have h1 : O.valuation a = 1 := le_antisymm ha (not_lt.1 h)
  rw [map_inv₀, h1, inv_one]

theorem isUnif_map_of_preserves_place (ψ : F ≃+* F) (P : Place k F) (hP : ∀ z, ψ z ∈ P.1 ↔ z ∈ P.1) {t : F} (ht : IsUnif P t) :
    IsUnif P (ψ t) := by
  have h : ∀ z, z ∈ P.1 ↔ ψ.toRingHom z ∈ P.1 := fun z => (hP z).symm
  refine ⟨(map_ne_zero ψ).2 ht.1, (valuation_lt_one_iff_valuation_map_lt_one ψ.toRingHom P.1 P.1 h t).1 ht.2.1, fun a ha => ?_⟩
  have ea : a = ψ.toRingHom (ψ.symm a) := (ψ.apply_symm_apply a).symm
  rw [ea] at ha ⊢
  exact (valuation_le_iff_valuation_map_le ψ.toRingHom P.1 P.1 h _ _).1 (ht.2.2 _ ((valuation_lt_one_iff_valuation_map_lt_one ψ.toRingHom P.1 P.1 h _).2 ha))

theorem place_eq_of_map_mem_iff (ψ : F ≃+* F) {P V : Place k F} (hP : ∀ z, ψ z ∈ P.1 ↔ z ∈ P.1) (hV : ∀ z, ψ z ∈ V.1 ↔ z ∈ P.1) :
    V = P := by
  apply Subtype.ext
  ext y
  have := hV (ψ.symm y)
  rw [ψ.apply_symm_apply] at this
  rw [this, ← hP, ψ.apply_symm_apply]

def placeComapOfRingEquiv (ψ : F ≃+* F) (hc : ∀ c : k, ∃ c' : k, ψ (algebraMap k F c) = algebraMap k F c') (V : Place k F) :
    Place k F :=
  ⟨V.1.comap ψ.toRingHom, fun c => by
    obtain ⟨c', hc'⟩ := hc c
    show ψ _ ∈ V.1
    rw [hc']; exact V.2.1 c', fun h => V.2.2 (eq_top_iff.2 fun z _ => by
      have : ψ.symm z ∈ V.1.comap ψ.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      change ψ (ψ.symm z) ∈ V.1 at this
      rwa [ψ.apply_symm_apply] at this)⟩

theorem exists_eq_algebraMap_of_mem_all_places {g : F} (h : ∀ V : Place k F, g ∈ V.1) : ∃ c : k, g = algebraMap k F c := by
  by_contra hc
  push Not at hc
  have ht : Transcendental k g := fun ha => by
    obtain ⟨c, hc'⟩ := const_of_algebraic ha
    exact hc c hc'
  obtain ⟨hfd, hP⟩ := poleDivisorDegree_holds k F g ht
  rw [finsum_eq_zero_of_forall_eq_zero fun V => max_eq_left (by
    have := (mem_iff_ord V g).1 (h V); omega)] at hP
  have : 0 < Module.finrank k⟮g⟯ F := Module.finrank_pos
  omega

theorem ringEquiv_apply_eq_self_of_preserves_three_places {τ : F} (hτ : k⟮τ⟯ = ⊤) {P0 P1 P2 : Place k F} (hu0 : IsUnif P0 τ⁻¹) (hV : ∀ V, V ≠ P0 → τ ∈ V.1)
    (h1 : P1.1.valuation τ < 1) (h2 : P2.1.valuation (τ - 1) < 1) (ψ : F ≃+* F)
    (hc : ∀ c : k, ∃ c' : k, ψ (algebraMap k F c) = algebraMap k F c')
    (hψ0 : ∀ z, ψ z ∈ P0.1 ↔ z ∈ P0.1) (hψ1 : ∀ z, ψ z ∈ P1.1 ↔ z ∈ P1.1) (hψ2 : ∀ z, ψ z ∈ P2.1 ↔ z ∈ P2.1) :
    ψ τ = τ := by
  obtain ⟨Z, hZ⟩ := exists_unique_simple_zero_sub_const hτ 0
  simp only [map_zero, sub_zero] at hZ
  have hZ1 : P1 = Z := (hZ P1 h1).1
  subst hZ1
  have hu1 : IsUnif P1 τ := (hZ P1 h1).2
  have hτ0 := ne_zero_of_adjoin_simple_eq_top hτ
  have hψτ : ψ τ ≠ 0 := (map_ne_zero ψ).2 hτ0
  have hg : ∀ V : Place k F, ψ τ / τ ∈ V.1 := by
    intro V
    by_cases hV0 : V = P0
    · subst hV0
      have hu0' := isUnif_map_of_preserves_place ψ V hψ0 hu0
      rw [map_inv₀] at hu0'
      have : ψ τ / τ = τ⁻¹ / (ψ τ)⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_comm]
      rw [this]
      exact div_mem_valuationSubring_of_valuation_le V.1 (inv_ne_zero hψτ) (hu0'.2.2 _ hu0.2.1)
    by_cases hV1 : V = P1
    · subst hV1
      have hu1' := isUnif_map_of_preserves_place ψ V hψ1 hu1
      exact div_mem_valuationSubring_of_valuation_le V.1 hτ0 (hu1.2.2 _ hu1'.2.1)
    set W := placeComapOfRingEquiv ψ hc V
    have hWm : ∀ z, z ∈ W.1 ↔ ψ z ∈ V.1 := fun z => Iff.rfl
    have hW0 : W ≠ P0 := by
      intro h; apply hV0
      exact place_eq_of_map_mem_iff ψ hψ0 (fun z => by rw [← hWm, h])
    have hW1 : W ≠ P1 := by
      intro h; apply hV1
      exact place_eq_of_map_mem_iff ψ hψ1 (fun z => by rw [← hWm, h])
    have hτW : τ ∈ W.1 := hV W hW0
    have hτW' : τ⁻¹ ∈ W.1 := inv_mem_valuationSubring_of_not_valuation_lt_one W.1 hτW fun h => hW1 (hZ W h).1
    have hτV' : τ⁻¹ ∈ V.1 := inv_mem_valuationSubring_of_not_valuation_lt_one V.1 (hV V hV0) fun h => hV1 (hZ V h).1
    rw [div_eq_mul_inv]
    exact mul_mem ((hWm τ).1 hτW) hτV'
  obtain ⟨β, hβ⟩ := exists_eq_algebraMap_of_mem_all_places hg
  have hψ : ψ τ = algebraMap k F β * τ := by rw [← hβ, div_mul_cancel₀ _ hτ0]
  have hβ0 : β ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at hψ; exact hψτ hψ
  have h3 : P2.1.valuation (ψ (τ - 1)) < 1 :=
    (valuation_lt_one_iff_valuation_map_lt_one ψ.toRingHom P2.1 P2.1 (fun z => (hψ2 z).symm) _).1 h2
  rw [map_sub, map_one, hψ] at h3
  have h4 := (valuation_algebraMap_mul_lt_one_iff hβ0 P2 (τ - 1)).2 h2
  have h5 : P2.1.valuation (algebraMap k F (β - 1)) < 1 := by
    have e : algebraMap k F (β - 1) = (algebraMap k F β * τ - 1) - algebraMap k F β * (τ - 1) := by
      rw [map_sub, map_one]; ring
    rw [e, sub_eq_add_neg]
    exact Valuation.map_add_lt _ h3 (by rw [Valuation.map_neg]; exact h4)
  rw [val_lt_one_iff, ord_const] at h5
  have h6 : β - 1 = 0 := by
    rcases h5 with h | h
    · exact (map_eq_zero_iff _ (algebraMap k F).injective).1 h
    · norm_num at h
  rw [hψ, sub_eq_zero.1 h6, map_one, one_mul]

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
