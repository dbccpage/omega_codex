import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.HeckeEigenvalues
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeGammaFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity

theorem le_succ_of_mem_vars_dual (m : ℕ) (F : MvPolynomial ℕ ℂ) : ∀ j ∈ (dl m F).vars, j ≤ m + 1 := by
  intro j hj
  have h1 : dl m F = MvPolynomial.bind₁ (fun j => if j = m + 1 then MvPolynomial.X m else MvPolynomial.X (m - j) * MvPolynomial.X (m + 1)) F := rfl
  rw [h1] at hj
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_bind₁ _ _ hj)
  split_ifs at hi
  · rw [MvPolynomial.vars_X] at hi
    have := Finset.mem_singleton.1 hi; omega
  · rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hi) with h | h
    · rw [MvPolynomial.vars_X] at h
      have := Finset.mem_singleton.1 h; omega
    · rw [MvPolynomial.vars_X] at h
      have := Finset.mem_singleton.1 h; omega

theorem esymmTop (β : Multiset ℂ) (m : ℕ) (h : β.card = m) (h0 : (0 : ℂ) ∉ β) : β.esymm m ≠ 0 := by
  subst h
  unfold Multiset.esymm
  rw [Multiset.powersetCard_self]
  simpa using Multiset.prod_ne_zero h0

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → ExistsHeckeRealisation → SphericalHeckeScalarAction → St_d1 → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → TwistedSphericalHeckeEigenvalues → DualInvertsSatakeParameters → ProductAtInverseTwistedParameters → GammaMultiplicativity.ExistsHeckeSumOfTranslates := by
  intro _ _ hhk hhke hd1 _ hq1 _ _ _ _ _ _ _ hs5a hs5b hs5c k _ _ _ m c u₁ a hc ha ha0
  obtain ⟨π, hπ⟩ := u₁.valuation_exists_uniformizer k
  have hv : Valued.v (π : u₁.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have ne : (π : u₁.adicCompletion k) ≠ 0 := fun e => by rw [e, map_zero] at hv; exact WithZero.exp_ne_zero.symm hv
  have hϖ : Unif u₁ (Units.mk0 _ ne) := hv
  set ϖ := Units.mk0 _ ne
  obtain ⟨𝔥, h𝔥⟩ := hhk k u₁ m ϖ hϖ
  obtain ⟨F, hFv, ⟨N, P, c₀, i, ε, hdat, hev⟩, hZ⟩ := hd1 k u₁ m ϖ 𝔥 a hϖ h𝔥 ha ha0
  refine ⟨𝔥 F, fun Φ hΦc hΦi hSat => ?_, fun Ξ b χ e hSatΞ hb0 hχ he => ?_⟩
  · have e1 : WhittakerRays.act ((𝔥 F).mapDomain fun y => up m.le_succ (finitePlaceEmbedding u₁ y)) Φ = hkH u₁ (𝔥 F) Φ := by
      funext g
      unfold WhittakerRays.act hkH
      rw [Finsupp.sum_mapDomain_index (by simp) (by intro y a b; ring)]
    rw [e1]; exact hZ c Φ hΦc hΦi hSat
  · have hq : 1 < q u₁ := by have := (hq1 k).1 u₁; linarith
    obtain ⟨dop, op0⟩ := hs5c (q u₁) m b e N P c₀ i ε hq hSatΞ.1 hb0 he hdat
    refine ⟨_, dop, op0, fun s h => ?_⟩
    obtain ⟨hRK, hT⟩ := hs5a k u₁ m ϖ Ξ b χ e s h hϖ hSatΞ hχ
    set θ : GL (Fin m) (u₁.adicCompletion k) → ℂ := fun x => tw Ξ χ (h * finitePlaceEmbedding u₁ x) * exp ((s - 1 / 2) * lnd (h * finitePlaceEmbedding u₁ x)) with hθ
    have hcs : halfShiftedNormPower u₁ e s ≠ 0 := mul_ne_zero he (Complex.exp_ne_zero _)
    have hβc : (b.map (halfShiftedNormPower u₁ e s * ·)).card = m := by rw [Multiset.card_map]; exact hSatΞ.1
    have hβ0 : (0 : ℂ) ∉ b.map (halfShiftedNormPower u₁ e s * ·) := by
      intro h0
      obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
      rcases mul_eq_zero.1 hz0 with h' | h'
      · exact hcs h'
      · exact hb0 (h' ▸ hz)
    have l1 : ((𝔥 F).sum fun y x => x * (tw Ξ χ (h * (finitePlaceEmbedding u₁ y)⁻¹) * exp ((s - 1 / 2) * lnd (h * (finitePlaceEmbedding u₁ y)⁻¹)))) = WhittakerRays.act ((𝔥 F).mapDomain (·⁻¹)) θ 1 := by
      unfold WhittakerRays.act
      rw [Finsupp.sum_mapDomain_index (by simp) (by intro y a b; ring)]
      refine Finsupp.sum_congr fun y _ => ?_
      simp only [hθ, one_mul, map_inv]
    rw [l1, h𝔥.adj F θ hRK, hhke k u₁ m ϖ 𝔥 _ θ h𝔥 hRK (esymmTop _ m hβc hβ0) hT (dl m F) (le_succ_of_mem_vars_dual m F), hs5b m _ F hβc hβ0 hFv,
      hev _ (by rw [Multiset.card_map]; exact hβc) (by
        intro h0
        obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
        exact hβ0 ((inv_eq_zero.1 hz0) ▸ hz))]
    simp only [Pi.smul_apply, smul_eq_mul, hθ, map_one, mul_one, Multiset.map_map, Function.comp, halfShiftedNormPower]

end GeneralLinearForms.Proofs₂.SatakeGammaFactor
