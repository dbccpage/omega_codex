import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.CanonicalDivisorReduction
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.PreservesRationality
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.PoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.ExactPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.SpanningSetValuation
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G
namespace DerivationValuation

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem loc {p : ℕ} (hp : p.Prime) {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hM : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) (τ : C.F) (hτ : B.IsUnif V τ) :
    Δ.dr τ ≠ 0 ∧ ∀ u ∈ V.1, Δ.dr u / Δ.dr τ ∈ V.1 := by
  haveI := UniformizerNotPthPower.charP hU C
  haveI : Fact p.Prime := ⟨hp⟩
  have hPbU : ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ) :=
    pBasisOfNotPthPower_holds p K k Ω hp hU C hM τ (UniformizerNotPthPower.unif_not_pow hp V τ hτ)
  have hne : Δ.dr τ ≠ 0 := DerivationTermValuation.derivation_ne_zero_of_pBasis Δ.dr hPbU Δ.h₁
  exact ⟨hne, DerivationRegularUniformizer.reg hp V hτ (placesDiscrete_holds p K k Ω hp hU C hM V τ hτ) hPbU Δ.dr hne⟩

theorem valuation_derivation_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂)
    (t b : C.F) (ht : B.IsUnif V t) (hne : Δ.dr t ≠ 0) :
    V.1.valuation (Δ.dr b) = V.1.valuation (Δ.dr b / Δ.dr t) * V.1.valuation t ^ (-Δ.K₀ V) := by
  rw [← Δ.hK V t ht, ← map_mul, div_mul_cancel₀ _ hne]

theorem gl : CanonicalDivisorDefinedOver := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hM Δ L
  haveI := hU.2.2.1
  haveI := UniformizerNotPthPower.charP hU C
  obtain ⟨G, hG, -, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hM L
  have hRb := rationalDivisorDifference_holds p K k Ω hp hU C hM L
  have hex : ∀ V : C.CurvePlace₂, ∃ τ : C.F, B.IsUnif V τ := fun V => by
    obtain ⟨t, -, -, hu⟩ := (gn_holds₃ p K k Ω hp hU C hM).1 V
    exact ⟨_, hu⟩
  set N : ℕ := p * (2 * C.g + 1) + 1 with hNdef
  have hp2 := hp.two_le
  have hN1 : 2 * C.g + 1 ≤ N := by rw [hNdef]; nlinarith
  have hNF : ((N : ℕ) : C.F) = 1 := by
    rw [hNdef]; push_cast; rw [CharP.cast_eq_zero, zero_mul, zero_add]
  obtain ⟨s, hsm, hsp⟩ := CanonicalSpanGenerators.span_fin C hM N
  set D₂ : C.Dv := Δ.K₀ + C.nInf ((N : ℤ) + 1) with hD₂
  let e := s.equivFin
  let h : Fin s.card → C.F := fun i => Δ.dr (e.symm i).1
  have hinf_b : ∀ b ∈ s, ∀ t, B.IsUnif C.inf t →
      C.inf.1.valuation b ≤ C.inf.1.valuation t ^ (-(N : ℤ)) := by
    intro b hb t ht
    have := ((PadicSections.V.CPMove_mem _ _).1 (hsm b hb).1) C.inf t ht
    simpa [Cv.nInf] using this
  have hfin_b : ∀ b ∈ s, ∀ V : C.CurvePlace₂, V ≠ C.inf → b ∈ V.1 := by
    intro b hb V hV
    obtain ⟨t, ht⟩ := hex V
    have := ((PadicSections.V.CPMove_mem _ _).1 (hsm b hb).1) V t ht
    have e0 : C.nInf (N : ℤ) V = 0 := by simp [Cv.nInf, Finsupp.single_apply, Ne.symm hV]
    rw [e0, neg_zero, zpow_zero] at this
    exact (V.1.valuation_le_one_iff b).1 this
  have hmemD : ∀ b ∈ s, Δ.dr b ∈ B.LSp D₂ := by
    intro b hb
    rw [PadicSections.V.CPMove_mem]
    intro V t ht
    obtain ⟨hne, hreg⟩ := loc hp hU C hM Δ V t ht
    have hv0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
    rw [valuation_derivation_eq Δ V t b ht hne]
    by_cases hV : V = C.inf
    · subst hV
      have h1 := DerivationBoundAtInfinity.inf_bound C.inf ht Δ.dr hne hreg N (hinf_b b hb t ht)
      have eD : -(D₂ C.inf) = (-(N : ℤ) - 1) + -Δ.K₀ C.inf := by
        simp [hD₂, Cv.nInf]; ring
      rw [eD, zpow_add₀ hv0]
      gcongr
    · have h1 := (V.1.valuation_le_one_iff _).2 (hreg b (hfin_b b hb V hV))
      have eD : D₂ V = Δ.K₀ V := by simp [hD₂, Cv.nInf, Finsupp.single_apply, Ne.symm hV]
      rw [eD]
      calc V.1.valuation (Δ.dr b / Δ.dr t) * V.1.valuation t ^ (-Δ.K₀ V)
          ≤ 1 * V.1.valuation t ^ (-Δ.K₀ V) := by gcongr
        _ = _ := one_mul _
  have hexcl : ∀ V : C.CurvePlace₂, ∃ b ∈ s, Δ.dr b ∉ B.LSp (D₂ - C.pnt V) := by
    intro V
    obtain ⟨τ, hτ⟩ := hex V
    obtain ⟨hne, hreg⟩ := loc hp hU C hM Δ V τ hτ
    have h0 : 0 < V.1.valuation τ := zero_lt_iff.2 (B.Voc_unif_ne_zero V hτ)
    have hv0 : V.1.valuation τ ≠ 0 := B.Voc_unif_ne_zero V hτ
    have key : ∀ b : C.F, ∀ a : ℤ, V.1.valuation (Δ.dr b / Δ.dr τ) = V.1.valuation τ ^ a →
        -(D₂ V) = a + -Δ.K₀ V → Δ.dr b ∉ B.LSp (D₂ - C.pnt V) := by
      intro b a hb ha hmem
      rw [PadicSections.V.CPMove_mem] at hmem
      have h1 := hmem V τ hτ
      rw [valuation_derivation_eq Δ V τ b hτ hne, hb, ← zpow_add₀ hv0] at h1
      have e1 : -((D₂ - C.pnt V) V) = a + -Δ.K₀ V + 1 := by
        simp only [Finsupp.sub_apply, Cv.pnt, Finsupp.single_eq_same]
        linarith [ha]
      rw [e1, zpow_le_zpow_iff_right_of_lt_one₀ h0 hτ.1] at h1
      omega
    by_cases hV : V = C.inf
    · subst hV
      obtain ⟨x, hx, hx1, hx2⟩ := RiemannRochExistencePlaces.exists_inf hU C hM N (by omega) τ hτ
      have hvN : C.inf.1.valuation ((N : ℕ) : C.F) = 1 := by rw [hNF, map_one]
      have hxd := DerivationBoundAtInfinity.inf_der C.inf hτ Δ.dr hne hreg N hvN hx1 hx2
      obtain ⟨b, hb, hbv⟩ := CanonicalSpanGenerators.find_gen C.inf Δ.dr τ s x (hsp hx) _ (zpow_ne_zero _ hv0)
        (fun b hb => DerivationBoundAtInfinity.inf_bound C.inf hτ Δ.dr hne hreg N (hinf_b b hb τ hτ)) hxd
      exact ⟨b, hb, key b _ hbv (by simp [hD₂, Cv.nInf]; ring)⟩
    · obtain ⟨x, hx, hx1, hx2⟩ := RiemannRochExistencePlaces.exists_fin hU C hM N hN1 V hV τ hτ
      have hxd := DerivationBoundAtInfinity.fin_der V hτ Δ.dr hne hreg hx1 hx2
      obtain ⟨b, hb, hbv⟩ := CanonicalSpanGenerators.find_gen V Δ.dr τ s x (hsp hx) 1 one_ne_zero
        (fun b hb => (V.1.valuation_le_one_iff _).2 (hreg b (hfin_b b hb V hV))) hxd
      refine ⟨b, hb, key b 0 (by rw [hbv, zpow_zero]) ?_⟩
      simp [hD₂, Cv.nInf, Finsupp.single_apply, Ne.symm hV]
  have hneg : -Δ.K₀ ∈ G := by
    refine (hG _).2 fun M => ?_
    have hD1 : C.IsSpannedOverSubfield L (B.LSp (C.nInf (M + (N : ℤ) + 1))) := by
      have := (hG 0).1 G.zero_mem (M + (N : ℤ) + 1)
      rwa [zero_add] at this
    have hR := hRb (C.nInf (M + (N : ℤ) + 1)) D₂ s.card h
      (fun i => ⟨derivation_mem_functionsOver_of_mem_base hp hU C hM Δ L _ (hsm _ (e.symm i).2).2, hmemD _ (e.symm i).2⟩)
      (fun V => by
        obtain ⟨b, hb, hbn⟩ := hexcl V
        refine ⟨e ⟨b, hb⟩, ?_⟩
        simpa [h] using hbn)
      hD1
    have eq : C.nInf (M + (N : ℤ) + 1) - D₂ = -Δ.K₀ + C.nInf M := by
      ext V
      simp only [hD₂, Cv.nInf, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.neg_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> ring
    rwa [eq] at hR
  have hK := G.neg_mem hneg
  rw [neg_neg] at hK
  exact (hG _).1 hK

end DerivationValuation
end PadicSections.G
