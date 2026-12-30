import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

open MvPowerSeries Filter Topology

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def multiIndexTotalDegree {g : ℕ} (I : Fin g →₀ ℕ) : ℕ := I.sum fun _ k => k

structure LeafData (S : W4Base p Cp G) where
  n0 : ℕ
  n0_T : S.T ⊆ (S.lat n0 : Set (padicRationalSpace p S.h))
  actR : G →* (S.integralPowerSeries ≃+* S.integralPowerSeries)
  actR_semi : ∀ (σ : G) (c : Cp) (f g : S.integralPowerSeries), ‖c‖ ≤ 1 →
    (g : MvPowerSeries (Fin S.g) Cp) = C c * (f : MvPowerSeries (Fin S.g) Cp) →
    (actR σ g : MvPowerSeries (Fin S.g) Cp) = C (σ • c) * (actR σ f : MvPowerSeries (Fin S.g) Cp)
  actR_X : ∀ (σ : G) (f : S.integralPowerSeries), constantCoeff (f : MvPowerSeries (Fin S.g) Cp) = 0 →
    constantCoeff (actR σ f : MvPowerSeries (Fin S.g) Cp) = 0
  action_preserves_scalarMultiples : ∀ (σ : G) (κ : Cp) (f g : S.integralPowerSeries), ‖κ‖ ≤ 1 →
    (f : MvPowerSeries (Fin S.g) Cp) = C κ * (g : MvPowerSeries (Fin S.g) Cp) →
    ∃ g' : S.integralPowerSeries, (actR σ f : MvPowerSeries (Fin S.g) Cp) = C κ * (g' : MvPowerSeries (Fin S.g) Cp)
  De : S.integralPowerSeries →+* MvPowerSeries (Fin S.g) S.integralPowerSeries
  TaylorExpansion_constantCoeff : ∀ f, constantCoeff (De f) = f
  TaylorExpansion_coeff : ∀ (f : S.integralPowerSeries) (I : Fin S.g →₀ ℕ),
    constantCoeff ((coeff I (De f) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) =
      coeff I (f : MvPowerSeries (Fin S.g) Cp)
  TaylorExpansion_linear : ∀ (c : Cp) (f g : S.integralPowerSeries), ‖c‖ ≤ 1 →
    (g : MvPowerSeries (Fin S.g) Cp) = C c * (f : MvPowerSeries (Fin S.g) Cp) →
    ∀ I, ((coeff I (De g) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) =
      C c * ((coeff I (De f) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp)
  pp : Fin S.g → MvPowerSeries (Fin S.g) Cp
  leafSeriesIntegral : ∀ i I, ‖coeff I (pp i)‖ ≤ 1
  leafSeriesConstantCoeff : ∀ i, constantCoeff (pp i) = 0
  linearity_property : ∀ i j, coeff (Finsupp.single j 1) (pp i) = if i = j then (p : Cp) else 0
  actA : G → (S.Ainf ≃+* S.Ainf)
  actA_mono : ∀ (σ : G) a f, actA σ (S.mono a f) = S.mono (S.act σ a) (S.semilinearActPowerSeries σ f)
  ev : S.Ainf →+* Cp
  ev_mono : ∀ a f, ev (S.mono a f) = constantCoeff f
  j : (n : ℕ) → n0 ≤ n → (S.integralPowerSeries →+* S.A n ⊤)
  j_equiv : ∀ n (hn : n0 ≤ n) (σ : G) f,
    actA σ (j n hn f : S.Ainf) = (j n hn (actR σ f) : S.Ainf)
  j_lin : ∀ n (hn : n0 ≤ n) (c : Cp) (f g : S.integralPowerSeries), ‖c‖ ≤ 1 →
    (g : MvPowerSeries (Fin S.g) Cp) = C c * (f : MvPowerSeries (Fin S.g) Cp) →
    (j n hn g : S.Ainf) = S.mono 0 (C c) * (j n hn f : S.Ainf)
  j_norm : ∀ n (hn : n0 ≤ n) f, S.snorm (j n hn f : S.Ainf) ≤ 1
  j_ev : ∀ n (hn : n0 ≤ n) (f : S.integralPowerSeries),
    ev (j n hn f : S.Ainf) = constantCoeff (f : MvPowerSeries (Fin S.g) Cp)
  ev_le : ∀ n, n0 ≤ n → ∀ x ∈ S.A n ⊤, ‖ev x‖ ≤ S.snorm x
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
        (fun i => MvPowerSeries.map (algebraMap Cp S.Ainf) (S.powerSeriesFamilyIterate pp (n - m) i))
        (tau m hm x)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
