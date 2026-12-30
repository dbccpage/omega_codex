import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.Duals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇ transposeInv_inv₄ longestElement_mem_maximalCompact)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem factorisation_comp_transposeInv [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (hb : St_base) (hW : InverseTransposeLongWeylRules) (hd : GammaMultiplicativity.WhittakerOfDualFunction) (A : UniformInfinitePlaces k ℝ ι) (v κ' : G k m → ℂ) (W' : ι → GL (Fin m) ℝ → ℂ)
    (hc : Continuous v) (hq : IsInvariantRationalUnipotentFromRow m v) (h : WhittakerFactorsAtInfinity A (-1) v κ' W') :
    WhittakerFactorsAtInfinity A 1 (v ∘ transposeInverse₃) (fun y => κ' (wl m * (jE (wl m))⁻¹ * transposeInverse₃ y)) (fun i => dl (W' i)) := by
  have C := hb.cmp k m
  have gf : glInfiniteComponent (wl m * (jE (wl m))⁻¹ : G k m) = 1 := by rw [map_mul, map_inv, infComponent_longWeyl hW, (C.jE _).1, mul_inv_cancel]
  have gvf : ∀ u, gv u (wl m * (jE (wl m))⁻¹ : G k m) = wl m := fun u => by rw [map_mul, map_inv, localComponent_longWeyl hW, (C.jE _).2 u, inv_one, mul_one]
  obtain ⟨⟨y0, h0, hk⟩, h2⟩ := h
  refine ⟨⟨transposeInverse₃ ((wl m * (jE (wl m))⁻¹)⁻¹ * y0), ?_, ?_⟩, fun y x hy => ?_⟩
  · rw [infComponent_transposeInv hW, map_mul, map_inv, gf, h0, inv_one, one_mul, t1]
  · show κ' (_ * transposeInverse₃ (transposeInverse₃ _)) ≠ 0
    rwa [transposeInv_transposeInv₇, mul_inv_cancel_left]
  · have e := (hd k m (1 : k) v hc hq (y * jE x)).1
    have key : wl m * transposeInverse₃ (y * jE x) = (wl m * (jE (wl m))⁻¹ * transposeInverse₃ y) * jE (wl m * transposeInverse₃ x) := by
      refine C.ext _ _ ?_ fun u => ?_
      · rw [infComponent_longWeyl_mul_transposeInv hW, map_mul, hy, one_mul, (C.jE x).1, map_mul, map_mul, gf, infComponent_transposeInv hW, hy, t1, one_mul, one_mul, (C.jE _).1]
      · rw [localComponent_longWeyl_mul_transposeInv hW, map_mul, (C.jE x).2 u, mul_one, map_mul, map_mul, gvf, localComponent_transposeInv hW, (C.jE _).2 u, mul_one]
    have f := h2 (wl m * (jE (wl m))⁻¹ * transposeInverse₃ y) (wl m * transposeInverse₃ x) (by rw [map_mul, gf, infComponent_transposeInv hW, hy, t1, one_mul])
    simp only [Int.cast_neg, Int.cast_one] at f ⊢
    rw [e, key, f]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold dl
    congr 1
    exact map_longWeyl_mul_transposeInv hW _ x

theorem invariant_comp_transposeInv (hW : InverseTransposeLongWeylRules) (v : G k m → ℂ) (hi : ∀ (γ : GL (Fin m) k) g, v (rat γ * g) = v g) : IsInvariantRationalUnipotentFromRow m (v ∘ transposeInverse₃) := fun γ g _ => by
  show v (transposeInverse₃ (rat γ * g)) = v (transposeInverse₃ g)
  have : transposeInverse₃ (rat γ : G k m) = rat (transposeInverse₃ γ) := (((hW _ m).2.2.2.2.2 _ _).2 γ).symm
  rw [transposeInv_mul₆, this, hi]

end GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts
