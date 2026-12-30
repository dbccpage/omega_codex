import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.SlicesOfSections

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductEquivariantSpan

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

open ThetaProductFreezeSecond

theorem good_b (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n : ℕ) (hn : 2 ≤ n)
    (A : (ThetaVarietyData.prod T T').M) (hA : (ThetaVarietyData.prod T T').IsFixedOverSubfield L A) (X : (ThetaVarietyData.prod T T').M) :
    ∃ B : Fin n → (ThetaVarietyData.prod T T').M, (∀ i, (ThetaVarietyData.prod T T').IsFixedOverSubfield L (B i)) ∧ ∑ i, B i = A ∧
      (ThetaVarietyData.prod T T').ThetaTranslateProduct B X ≠ 0 := by
  obtain ⟨X1, X2⟩ := X
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h T hT L hL
  obtain ⟨-, -, -, c4'⟩ := hS0a p K k Ω hp hU h' T' hT' L hL
  obtain ⟨E1, hE1f, hE1s, hyp135⟩ := c4 n A.1 {X1} hn (ThetaProductFixedPoints.fx_fst_of_fx_prod T T' L A hA)
  obtain ⟨E2, hE2f, hE2s, hyp139⟩ := c4' n A.2 {X2} hn (ThetaProductFixedPoints.fx_snd_of_fx_prod T T' L A hA)
  refine ⟨fun i => ((E1 i, E2 i) : T.M × T'.M), fun i => ThetaProductFixedPoints.isRationalPoint_prod_mk T T' L _ _ (hE1f i) (hE2f i),
    ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · exact (map_sum (AddMonoidHom.fst T.M T'.M) (fun i => ((E1 i, E2 i) : T.M × T'.M)) Finset.univ).trans hE1s
    · exact (map_sum (AddMonoidHom.snd T.M T'.M) (fun i => ((E1 i, E2 i) : T.M × T'.M)) Finset.univ).trans hE2s
  · rw [dn_prod]
    exact mul_ne_zero (hyp135 X1 (by simp)) (hyp139 X2 (by simp))

theorem equiv_span (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n : ℕ) (hn : 2 ≤ n)
    (A : (ThetaVarietyData.prod T T').M) (hA : (ThetaVarietyData.prod T T').IsFixedOverSubfield L A) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ L, σ c = c) :
    ∃ q : (ThetaVarietyData.prod T T').M → Ω, ∀ g ∈ Submodule.span L ((ThetaVarietyData.prod T T').Sec L n A),
      ∀ X, g (σ • X) = q X * σ (g X) := by
  choose B hBf hBs hBnz using good_b hS0a hp hU T T' hT hT' L hL n hn A hA
  obtain ⟨-, -, ⟨Q, -, hQ⟩⟩ := ThetaProductGaloisEquivariance.o4 T T' hT hT' σ
  refine ⟨fun X => (ThetaVarietyData.prod T T').ThetaTranslateProduct (B X) (σ • X) / σ ((ThetaVarietyData.prod T T').ThetaTranslateProduct (B X) X), ?_⟩
  have hDs : ∀ X, (ThetaVarietyData.prod T T').ThetaTranslateProduct (B X) (σ • X) ≠ 0 := by
    intro X
    unfold ThetaVarietyData.ThetaTranslateProduct
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have e : σ • X + B X i = σ • (X + B X i) := by rw [smul_add, hBf X i σ hσ]
    rw [e, hQ]
    exact mul_ne_zero (Units.ne_zero _)
      ((map_ne_zero σ).2 ((Finset.prod_ne_zero_iff.1 (hBnz X)) i (Finset.mem_univ _)))
  intro g hg
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · intro f hf X
    have r := hf (B X) (hBf X) (hBs X)
    have e := (r.1 X (hBnz X)).2.2 σ hσ
    rw [map_div₀, div_eq_iff (hDs X)] at e
    rw [e]
    ring
  · intro X; simp
  · intro f g' _ _ h1 h2 X
    simp only [Pi.add_apply, h1 X, h2 X, map_add]
    ring
  · intro a f _ h1 X
    simp only [Pi.smul_apply, Algebra.smul_def, IntermediateField.algebraMap_apply, h1 X, map_mul,
      hσ _ a.2]
    ring

end ThetaProductEquivariantSpan

end PadicSections.G.ThetaVarieties
