import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure leafTaylorData (S : W4Base p Cp G) (n0 : ℕ) where
  De : S.integralPowerSeries →+* MvPowerSeries (Fin S.g) S.integralPowerSeries
  TaylorExpansion_constantCoeff : ∀ f, constantCoeff (De f) = f
  TaylorExpansion_coeff : ∀ (f : S.integralPowerSeries) (I : Fin S.g →₀ ℕ),
    constantCoeff ((coeff I (De f) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) =
      coeff I (f : MvPowerSeries (Fin S.g) Cp)
  TaylorExpansion_linear : ∀ (c : Cp) (f g : S.integralPowerSeries), ‖c‖ ≤ 1 →
    (g : MvPowerSeries (Fin S.g) Cp) = C c * (f : MvPowerSeries (Fin S.g) Cp) →
    ∀ I, ((coeff I (De g) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) =
      C c * ((coeff I (De f) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp)
  j : (n : ℕ) → n0 ≤ n → (S.integralPowerSeries →+* S.A n ⊤)
  j_equiv : ∀ n (hn : n0 ≤ n) (σ : G) f,
    ainfAction S σ (j n hn f : S.Ainf) = (j n hn (intPowerSeriesAction S σ f) : S.Ainf)
  j_lin : ∀ n (hn : n0 ≤ n) (c : Cp) (f g : S.integralPowerSeries), ‖c‖ ≤ 1 →
    (g : MvPowerSeries (Fin S.g) Cp) = C c * (f : MvPowerSeries (Fin S.g) Cp) →
    (j n hn g : S.Ainf) = S.mono 0 (C c) * (j n hn f : S.Ainf)
  j_norm : ∀ n (hn : n0 ≤ n) f, S.snorm (j n hn f : S.Ainf) ≤ 1
  j_ev : ∀ n (hn : n0 ≤ n) (f : S.integralPowerSeries),
    ainfConstantTermEval S (j n hn f : S.Ainf) = constantCoeff (f : MvPowerSeries (Fin S.g) Cp)
  r : ℕ → ℝ
  r_pos : ∀ n, 0 < r n
  r_tend : Tendsto r atTop (𝓝 1)
  tau : (n : ℕ) → n0 ≤ n → (S.A n ⊤ →+* MvPowerSeries (Fin S.g) S.Ainf)
  tau_mem : ∀ n (hn : n0 ≤ n) x I, coeff I (tau n hn x) ∈ S.A n ⊤
  tau_const : ∀ n (hn : n0 ≤ n) x, constantCoeff (tau n hn x) = x
  tau_bound : ∀ n (hn : n0 ≤ n) x I,
    S.snorm (coeff I (tau n hn x)) ≤ (r n)⁻¹ ^ multiIndexTotalDegree I * S.snorm x
  tau_j : ∀ n (hn : n0 ≤ n) f,
    tau n hn (j n hn f) = MvPowerSeries.map ((S.A n ⊤).subtype.comp (j n hn)) (De f)
  tau_i : ∀ m n (hm : n0 ≤ m) (hn : n0 ≤ n) (hmn : m ≤ n) (x : S.A m ⊤),
    tau n hn ⟨x, S.A_mono hmn ⊤ x.2⟩ =
      MvPowerSeries.subst
        (fun i => MvPowerSeries.map (algebraMap Cp S.Ainf) (S.powerSeriesFamilyIterate (multiplicativePSeries S) (n - m) i))
        (tau m hm x)

def leafDataOfTaylorData (S : W4Base p Cp G) (n0 : ℕ) (hn0 : S.T ⊆ (S.lat n0 : Set (padicRationalSpace p S.h)))
    (L : leafTaylorData S n0) : LeafData S where
  n0 := n0
  n0_T := hn0
  actR := intPowerSeriesAction S
  actR_semi := intPowerSeriesAction_semi S
  actR_X := intPowerSeriesAction_X S
  action_preserves_scalarMultiples := exists_intPowerSeriesAction_eq_C_mul S
  De := L.De
  TaylorExpansion_constantCoeff := L.TaylorExpansion_constantCoeff
  TaylorExpansion_coeff := L.TaylorExpansion_coeff
  TaylorExpansion_linear := L.TaylorExpansion_linear
  pp := multiplicativePSeries S
  leafSeriesIntegral := multiplicativePSeries_int S
  leafSeriesConstantCoeff := multiplicativePSeries_const S
  linearity_property := multiplicativePSeries_lin S
  actA := ainfAction S
  actA_mono := ainfAction_mono₂ S
  ev := ainfConstantTermEval S
  ev_mono := constantEval_mono S
  j := L.j
  j_equiv := L.j_equiv
  j_lin := L.j_lin
  j_norm := L.j_norm
  j_ev := L.j_ev
  ev_le := fun n _ x hx => norm_constantEval_le_snorm S n x hx
  r := L.r
  r_pos := L.r_pos
  r_tend := L.r_tend
  tau := L.tau
  tau_mem := L.tau_mem
  tau_const := L.tau_const
  tau_bound := L.tau_bound
  tau_j := L.tau_j
  tau_i := L.tau_i

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
