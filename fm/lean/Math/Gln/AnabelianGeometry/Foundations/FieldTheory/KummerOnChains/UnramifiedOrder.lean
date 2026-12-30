import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.OrderDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.SmallPoints.Existence
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove

noncomputable section

namespace PadicSections
namespace G
namespace TowerPlaceAtValue

open B HR Polynomial ChainInductionGaloisAction MoebiusCoordinateInTower MoebiusChainField ChainFixerTower GenusZeroSpecialisation ChainInvariant

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

theorem transc [IsAlgClosed k] (z : AlgebraicClosure (RatFunc k)) (hT : GeneratesRationalCoordinate z) : Transcendental k z := by
  intro halg
  have hi : IsIntegral k z := halg.isIntegral
  have : FiniteDimensional k (IntermediateField.adjoin k ({z} : Set (AlgebraicClosure (RatFunc k)))) :=
    IntermediateField.adjoin.finiteDimensional hi
  have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin k ({z} : Set (AlgebraicClosure (RatFunc k))))
  have hz : z ∈ (⊥ : IntermediateField k (AlgebraicClosure (RatFunc k))) := by
    rw [← h]; exact IntermediateField.mem_adjoin_simple_self k z
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hz
  exact KummerCoordinateInTower.ne_algebraMap_of_TC₂ z hT c hc.symm

theorem place_at [IsAlgClosed k] (Z : MarkedLineTower l a) (hT : GeneratesRationalCoordinate (Z : AlgebraicClosure (RatFunc k))) (c : k) :
    ∃ W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a),
      W.1.valuation (Z - algebraMap k (MarkedLineTower l a) c) < 1 := by
  have htr := transc _ hT
  have hinj : ∀ p : k[X], p ≠ 0 → aeval Z p ≠ 0 := by
    intro p hp h
    apply htr
    refine ⟨p, hp, ?_⟩
    rw [← LayerValuationTransfer.aeval_coe, h]; rfl
  let ψ : RatFunc k →+* MarkedLineTower l a := RatFunc.liftRingHom (aeval Z).toRingHom (fun p hp => by
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    exact hinj p hp)
  have hψ : ∀ p : k[X], ψ (algebraMap k[X] (RatFunc k) p) = aeval Z p := by
    intro p
    have := RatFunc.liftRingHom_apply_div (aeval Z).toRingHom (fun p hp => by
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
      exact hinj p hp) p 1
    simp only [map_one, div_one] at this
    exact this
  have hψc : ∀ c' : k, ψ (algebraMap k (RatFunc k) c') = algebraMap k (MarkedLineTower l a) c' := by
    intro c'
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, hψ, aeval_C]
  obtain ⟨V, hV⟩ := exists_place_over_point k (some c)
  obtain ⟨W0, hW0⟩ := @PadicSections.K.PlaceExtensionExistence.ext_exists (RatFunc k) (MarkedLineTower l a) _ _ ψ.toAlgebra V.1
  have hW0' : ∀ x, ψ x ∈ W0 ↔ x ∈ V.1 := hW0
  have hne : W0 ≠ ⊤ := by
    rintro rfl
    apply V.2.2
    exact eq_top_iff.2 fun x _ => (hW0' x).1 trivial
  refine ⟨⟨W0, hne, fun c' => ?_⟩, ?_⟩
  · have e1 : algebraMap (RatFunc k) (MarkedLineTower l a) (algebraMap k (RatFunc k) c') = algebraMap k (MarkedLineTower l a) c' :=
      cK_eq_algebraMap c'
    rw [e1, ← hψc]; exact (hW0' _).2 (V.2.1 c')
  · have hV' : V.1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 := hV
    rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₇] at hV' ⊢
    rcases hV' with h0 | hinv
    · exfalso
      have := congrArg RatFunc.intDegree (sub_eq_zero.1 h0)
      rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_X, RatFunc.intDegree_C] at this
      exact absurd this (by decide)
    · right
      intro hmem
      apply hinv
      rw [← hW0', map_inv₀, map_sub]
      have hX : ψ RatFunc.X = Z := by
        rw [← RatFunc.algebraMap_X, hψ, aeval_X]
      rw [hX, hψc]
      exact hmem

end TowerPlaceAtValue
end G
end PadicSections

namespace PadicSections
namespace G

open B HR Polynomial ChainInductionGaloisAction MoebiusCoordinateInTower MoebiusChainField ChainFixerTower GenusZeroSpecialisation ChainInvariant

theorem rootMultiplicityDivisibleOffBranchSet_holds : RootMultiplicityDivisibleOffBranchSet := by
  intro k _ l n a hk hl hl0 hn ha z S hc b N hb hN y hy0 hyfix P Q hP hQ hPQ c hcS
  obtain ⟨hz, -, -, -, hTz, hPl, -⟩ := normalisedChainInTower_holds k l n a hk hl hl0 hn ha z S hc
  set Z : MarkedLineTower l a := ⟨z, hz⟩ with hZdef
  obtain ⟨W, hW⟩ := TowerPlaceAtValue.place_at Z hTz c
  have hb0 : twBase k (RatFunc k) (AlgebraicClosure (RatFunc k)) l :=
    ⟨hk, RatFuncLinearPrimes.isFunField, inferInstance, inferInstance, hl, hl0⟩
  have hcst : ∀ d : k, algebraMap k (MarkedLineTower l a) d ∈ W.1 := RationalFunctionValuationAtValue.consts W
  have hZW : Z ∈ W.1 := by
    have : Z = (Z - algebraMap k (MarkedLineTower l a) c) + algebraMap k (MarkedLineTower l a) c := by ring
    rw [this]
    exact add_mem ((W.1.valuation_le_one_iff _).1 hW.le) (hcst c)
  have hnot : ¬ twOverSet k (RatFunc k) (ptS a) _ W.1 := by
    rintro ⟨V, ⟨i, hVi⟩, hWV⟩
    obtain ⟨c', hc'S, hval⟩ := (hPl W).1 ⟨i, V, hVi, hWV⟩
    cases c' with
    | none =>
      have h1 : 1 < W.1.valuation Z := hval
      exact absurd ((W.1.valuation_le_one_iff _).2 hZW) (not_le.2 h1)
    | some d =>
      have h1 : W.1.valuation (Z - algebraMap k (MarkedLineTower l a) d) < 1 := hval
      by_cases hdc : d = c
      · exact hcS (hdc ▸ hc'S)
      · have e : algebraMap k (MarkedLineTower l a) (c - d) = (Z - algebraMap k (MarkedLineTower l a) d) - (Z - algebraMap k (MarkedLineTower l a) c) := by
          rw [map_sub]; ring
        have h2 : W.1.valuation (algebraMap k (MarkedLineTower l a) (c - d)) < 1 := by
          rw [e]
          exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hW)
        rw [PolynomialValuationAtValue.val_const W.1 hcst _ (sub_ne_zero.2 (Ne.symm hdc))] at h2
        exact lt_irrefl _ h2
  have hstab := (towerUnramifiedOutside_holds k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a) hb0).2.1 W hnot
  have hfix : ∀ s ∈ twStab W ⊓ fx l a z, s y = y := by
    intro s hs
    have : s = 1 := by
      have h := hs.1
      rw [hstab] at h
      exact h
    rw [this]; rfl
  exact (orderDivisibleOfInertiaFixes_holds k l n a hk hl hl0 hn ha z S hc hz b N hb hN y hy0 hyfix P Q hP hQ hPQ W hfix).1 c hW

end G
end PadicSections
