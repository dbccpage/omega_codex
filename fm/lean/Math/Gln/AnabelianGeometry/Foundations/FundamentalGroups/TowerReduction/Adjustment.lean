import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.UnadjustedReductionStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerMonotone
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.StabiliserConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem towerPlacePush_inv_cancel {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (τ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    TowerPlacePush τ (TowerPlacePush τ⁻¹ W) = W := by
  apply Subtype.ext; ext x
  rw [mem_towerPlacePush_iff, mem_towerPlacePush_iff]
  show τ⁻¹.symm (τ.symm x) ∈ W.1 ↔ x ∈ W.1
  have : τ⁻¹.symm (τ.symm x) = x := by
    show (τ⁻¹)⁻¹ (τ⁻¹ x) = x
    rw [inv_inv]; exact τ.apply_symm_apply x
  rw [this]

theorem twOverSet_towerPlacePush {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {S : Set (HPlace k L)} (τ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S)
    (hW : twOverSet k L S _ W.1) : twOverSet k L S _ (TowerPlacePush τ W).1 := by
  obtain ⟨V, hV, h⟩ := hW
  exact ⟨V, hV, (comap_towerPlacePush τ W).trans h⟩

theorem nonempty_towerReduction_of_adjustment {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA]
    (hAc : IsAlgClosed A) (hLA : Algebra.IsAlgebraic L A) (halg : Algebra.IsAlgebraic F AA)
    {l : ℕ} {S : Set (HPlace k L)} {z : HPlace k L} {O : ValuationSubring A}
    [Algebra (IsLocalRing.ResidueField O) L] (hO : O.comap (algebraMap L A) = z.1)
    {G : GoodRed A O F L} (P : TowerPreReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S))
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a)) :
    Nonempty (TowerReduction k L A F AA O G l S z (ConstantAndGenericPlaces k L A F S) io) := by
  classical
  let g : L →+* twT A F AA l (ConstantAndGenericPlaces k L A F S) :=
    (algebraMap F (twT A F AA l (ConstantAndGenericPlaces k L A F S))).comp (algebraMap L F)
  have hint : ∀ y : twT k L A l S, IsIntegral L y := fun y =>
    IntermediateField.isIntegral_iff.2 ((hLA.isAlgebraic (y : A)).isIntegral)
  have hB : ∀ y : twT k L A l S, io y ∈ P.B := fun y =>
    map_mem_valuationSubring_of_isIntegral P.B g (fun a => (P.r_L a).1) io hio y (hint y)
  have hAlg : ∀ y : twT k L A l S, ∃ p : Polynomial L, p ≠ 0 ∧ p.eval₂ g (io y) = 0 :=
    fun y => exists_ne_zero_eval_eq_zero_of_isIntegral g io hio y (hint y)
  let ψ0 : twT k L A l S →+* twT k L A l (insert z S) :=
    P.r.comp (io.codRestrict P.B.toSubring hB)
  have hψ0 : ∀ y, ψ0 y = P.r ⟨io y, hB y⟩ := fun y => rfl
  have hψ : ∀ a : L, ψ0 (algebraMap L _ a) = algebraMap L _ a := by
    intro a
    rw [hψ0]
    obtain ⟨h, e⟩ := P.r_L a
    rw [← e]; congr 1; exact Subtype.ext (hio a)
  obtain ⟨τ, hτ⟩ := exists_towerGalois_apply_hom_eq hAc hLA l (Set.subset_insert z S) ψ0 hψ
  let red' := P.red.trans (TowerGaloisConj τ)
  have hmap : ∀ H : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)),
      H.map red'.toMulEquiv.toMonoidHom =
        (H.map P.red.toMulEquiv.toMonoidHom).map (MulAut.conj τ).toMonoidHom := by
    intro H; rw [Subgroup.map_map]; rfl
  have halgM : Algebra.IsAlgebraic F (twT A F AA l (ConstantAndGenericPlaces k L A F S)) :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.2 (halg.isAlgebraic (x : AA))⟩
  refine ⟨⟨P.B, P.comap_eq, P.uniq, (τ : _ ≃+* _).toRingHom.comp P.r, ?_, ?_, ?_, red', ?_,
    ?_, ?_, ?_, ?_⟩⟩
  · intro x
    obtain ⟨b, hb⟩ := P.r_surj (τ.symm x)
    exact ⟨b, by change τ (P.r b) = x; rw [hb]; exact τ.apply_symm_apply x⟩
  · intro b
    change τ (P.r b) = 0 ↔ _
    rw [map_eq_zero_iff τ τ.injective]; exact P.r_ker b
  · intro a
    obtain ⟨h, e⟩ := P.r_L a
    exact ⟨h, by change τ (P.r _) = _; rw [e, AlgEquiv.commutes]⟩
  · intro σ b
    obtain ⟨h, e⟩ := P.red_r σ b
    refine ⟨h, ?_⟩
    change τ (P.r _) = (τ * P.red σ * τ⁻¹) (τ (P.r b))
    rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    congr 2
    exact (τ.symm_apply_apply _).symm
  · intro W hW
    refine ⟨TowerPlacePush τ (P.pl W hW), twOverSet_towerPlacePush τ _ (P.place_lies_over W hW), ?_⟩
    rw [hmap, P.place_stabilizer, twStab_towerPlacePush]
  · intro W' hW'
    obtain ⟨W, hW, he⟩ := P.place_surjective₅ (TowerPlacePush τ⁻¹ W') (twOverSet_towerPlacePush _ _ hW')
    refine ⟨W, hW, ?_⟩
    rw [hmap, P.place_stabilizer W hW, he, ← twStab_towerPlacePush, towerPlacePush_inv_cancel]
  · intro y
    exact ⟨hB y, hτ y⟩
  · intro W hWe
    have hWS : twOverSet A F (ConstantAndGenericPlaces k L A F S) _ W.1 := by
      refine ⟨⟨W.1.comap (algebraMap F _), fun c => W.2.2 c, valuationSubring_comap_ne_top_of_isAlgebraic halgM W.1 W.2.1⟩,
        Or.inr ?_, rfl⟩
      intro a
      show (W.1.comap (algebraMap F _)).valuation _ < 1
      rw [valuation_comap_ringHom_lt_one_iff, map_sub]
      have := hWe (algebraMap L _ a)
      rw [hio] at this
      exact this
    refine ⟨TowerPlacePush τ (P.pl W hWS), ?_, ?_, ?_⟩
    · rw [comap_towerPlacePush]
      symm
      apply valuationSubring_eq_of_le_of_lt_one
      · intro a ha
        have hOa : algebraMap L A a ∈ O := by rw [← hO] at ha; exact ha
        obtain ⟨h, e⟩ := P.r_L a
        show algebraMap L _ a ∈ (P.pl W hWS).1
        rw [← e]
        refine P.place_valuation W hWS ⟨_, h⟩ ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a,
          by simp⟩ ⟨algebraMap L A a, hOa⟩ ?_
        have := hWe (algebraMap L _ a)
        rw [hio] at this
        exact this
      · intro a ha
        rw [← hO, valuation_comap_ringHom_lt_one_iff] at ha
        have hOa : algebraMap L A a ∈ O := (O.valuation_le_one_iff _).1 ha.le
        have hmax : (⟨algebraMap L A a, hOa⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
          (ValuationSubring.valuation_lt_one_iff O _).2 ha
        rw [valuation_comap_ringHom_lt_one_iff]
        obtain ⟨h, e⟩ := P.r_L a
        rw [← e]
        refine P.place_valuation_max W hWS ⟨_, h⟩ ⟨Polynomial.X - Polynomial.C a,
          Polynomial.X_sub_C_ne_zero a, by simp⟩ ⟨algebraMap L A a, hOa⟩ hmax ?_
        have := hWe (algebraMap L _ a)
        rw [hio] at this
        exact this
    · rw [hmap, P.place_stabilizer, twStab_towerPlacePush]
    · rintro y ⟨y0, hy0⟩
      have hyτ : y = τ (P.r ⟨io y0, hB y0⟩) := Subtype.ext ((hy0.symm.trans (hτ y0).symm))
      rw [← hy0, mem_towerPlacePush_iff, hyτ, AlgEquiv.symm_apply_apply]
      constructor
      · intro hm
        by_contra hn
        have hyp525 : y0 ≠ 0 := fun h0 => hn (by rw [h0]; exact O.zero_mem)
        have hinvO : (y0 : A)⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hn
        have hmax : (⟨(y0 : A)⁻¹, hinvO⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
          rw [ValuationSubring.valuation_lt_one_iff, valuation_lt_one_iff_mem_and_mul_ne_one]
          refine ⟨hinvO, fun w hw hwe => hn ?_⟩
          have hy00 : (y0 : A) ≠ 0 := fun h0 => hyp525 (Subtype.ext h0)
          have : w = (y0 : A) := by
            rw [inv_mul_eq_one₀ hy00] at hwe; exact hwe.symm
          rw [← this]; exact hw
        have hcoe : ((y0⁻¹ : twT k L A l S) : A) = (y0 : A)⁻¹ := by simp
        have hv := P.place_valuation_max W hWS ⟨io y0⁻¹, hB _⟩ (hAlg _) ⟨(y0 : A)⁻¹, hinvO⟩ hmax (by
          have := hWe y0⁻¹
          rw [hcoe] at this
          exact this)
        have hprod : P.r ⟨io y0⁻¹, hB _⟩ * P.r ⟨io y0, hB y0⟩ = 1 := by
          rw [← map_mul]
          have : (⟨io y0⁻¹, hB _⟩ * ⟨io y0, hB y0⟩ : P.B) = 1 := by
            apply Subtype.ext
            show io y0⁻¹ * io y0 = 1
            rw [← map_mul, inv_mul_cancel₀ hyp525, map_one]
          rw [this, map_one]
        exact ((valuation_lt_one_iff_mem_and_mul_ne_one _ _).1 hv).2 _ hm hprod
      · intro hO0
        exact P.place_valuation W hWS ⟨io y0, hB y0⟩ (hAlg y0) ⟨y0, hO0⟩ (hWe y0)

end G
end PadicSections
