import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ContinuityAtIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.ArchimedeanHaarUnimodular → EisensteinSums.St_kern → IntegrableKernelConvolution → EisensteinSums.FourierCoefficientSlowlyIncreasing → PrescribedWeightArchimedeanData := by
  intro K hC hH hK h0 hM k _ _ _ _ m c S a Φ₀ hc0 hA
  obtain ⟨r, hΦc, C, hΦb⟩ := hA.mg
  obtain ⟨M, hMd, hLev⟩ := hA.lev
  obtain ⟨⟨ν, hν⟩, -⟩ := hH k (m + 1)
  haveI := hν
  obtain ⟨hWc, -, hWe, -⟩ := hC k (m + 1) c Φ₀ (m + 1) hΦc hA.inv 0 (Nat.zero_le _)
  obtain ⟨⟨-, CW, hWb⟩, -⟩ := hM k (m + 1) r c Φ₀ 0 ⟨hΦc, C, hΦb⟩
  have hfc : Continuous fun x : GL (Fin (m + 1)) (EE k) => co c 0 Φ₀ (1 * jE x) :=
    hWc.comp (continuous_const.mul (K.cmp k (m + 1)).cont.2.1)
  obtain ⟨δ, hδ, hnear⟩ := exists_norm_sub_apply_one_le_of_continuous₂ hfc (half_pos (norm_pos_iff.2 hA.one))
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun ε hε hε0 => ?_⟩
  obtain ⟨β, κ, ai, hβm, hβp, hβs, hβ1, hκm, hD, hac, ha1, hae, hal, key⟩ := hK k m c r ε ν hc0 hε
  have hκf : ∫⁻ x, ‖κ x‖ₑ * ENNReal.ofReal (nm x ^ r) ∂ν < ⊤ := by
    obtain ⟨C0, h⟩ := hD 0
    have := h 1 (by simp)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
      inv_one, one_mul] at this
    exact lt_of_le_of_lt this ENNReal.ofReal_lt_top
  have hβi : Integrable β ν := by
    by_contra h; rw [integral_undef h] at hβ1; exact zero_ne_one hβ1
  have hβf := beta_fin ν r (hε0.trans (min_le_right _ _)) hβs hβi
  obtain ⟨K1, h1⟩ := h0 k (m + 1) r ν κ (Nat.succ_pos m) hκm hκf
  obtain ⟨K2, h2⟩ := h0 k (m + 1) r ν (fun x => (β x : ℂ)) (Nat.succ_pos m) (Complex.measurable_ofReal.comp hβm) hβf
  obtain ⟨c1, b1, i1, l1, s1, z1, o1⟩ := h1 Φ₀ C hΦc hΦb
  obtain ⟨c2, b2, i2, l2, s2, z2, o2⟩ := h2 Φ₀ C hΦc hΦb
  refine ⟨M, cvE ν κ Φ₀, cvE ν (fun x => (β x : ℂ)) Φ₀, ai, ?_⟩
  exact
    { md := hMd
      mg := ⟨r, ⟨c1, K1 * C, b1⟩, smoothGrowthCondition_convolution K.cmp K.ht ν hΦc hΦb hκm hκf hD⟩
      inv := i1 _ hA.inv
      cen := fun z => (hA.cen z).imp fun w hw => z1 z w hw
      lev := l1 M hLev
      sat := fun u hu => ⟨s1 u _ (hA.sat u hu).1, s2 u _ (hA.sat u hu).1⟩
      mgβ := ⟨⟨r, c2, K2 * C, b2⟩, i2 _ hA.inv⟩
      w := fun x y hy => by
        rw [o1, o2]
        exact testVector_coefficient_aux K.cmp K.ht ν c hWc hWb hWe key x y hy
      ne := by
        rw [o2]
        refine ne0 ν hA.one hβm hβp hβ1 hfc.measurable fun x hx => ?_
        have := hnear x ((hβs x hx).trans (hε0.trans (min_le_left _ _)))
        rwa [map_one, mul_one] at this
      aic := ⟨hac, ha1, hae⟩
      archWeightSupport := fun h hh => by
        obtain ⟨u, σ, t, e1, e2, e3, -⟩ := hal h hh
        exact ⟨u, σ, e1, e2, e3⟩ }

end GeneralLinearForms.Proofs₂.TestVectorInfinitePlaces
