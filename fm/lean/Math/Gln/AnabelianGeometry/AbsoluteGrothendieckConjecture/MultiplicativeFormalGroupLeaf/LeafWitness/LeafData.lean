import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnSeries.PowerSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.FormalGroupTaylorMap.IntegralCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.De AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

structure semilinearActionLaws (S : W4Base p Cp G) (actR : G →* (S.integralPowerSeries ≃+* S.integralPowerSeries)) : Prop where
  hsemi : ∀ (σ : G) (c : Cp) (f g : S.integralPowerSeries), ‖c‖ ≤ 1 →
    (g : MvPowerSeries (Fin S.g) Cp) = C c * (f : MvPowerSeries (Fin S.g) Cp) →
    (actR σ g : MvPowerSeries (Fin S.g) Cp) = C (σ • c) * (actR σ f : MvPowerSeries (Fin S.g) Cp)
  hX : ∀ (σ : G) (f : S.integralPowerSeries), constantCoeff (f : MvPowerSeries (Fin S.g) Cp) = 0 →
    constantCoeff (actR σ f : MvPowerSeries (Fin S.g) Cp) = 0
  hka : ∀ (σ : G) (κ : Cp) (f g : S.integralPowerSeries), ‖κ‖ ≤ 1 →
    (f : MvPowerSeries (Fin S.g) Cp) = C κ * (g : MvPowerSeries (Fin S.g) Cp) →
    ∃ g' : S.integralPowerSeries, (actR σ f : MvPowerSeries (Fin S.g) Cp) = C κ * (g' : MvPowerSeries (Fin S.g) Cp)

structure taylorMapLaws (S : W4Base p Cp G) (De : S.integralPowerSeries →+* MvPowerSeries (Fin S.g) S.integralPowerSeries) :
    Prop where
  hzero : ∀ f, constantCoeff (De f) = f
  hcoeff : ∀ (f : S.integralPowerSeries) (I : Fin S.g →₀ ℕ),
    constantCoeff ((coeff I (De f) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) =
      coeff I (f : MvPowerSeries (Fin S.g) Cp)
  hlin : ∀ (c : Cp) (f g : S.integralPowerSeries), ‖c‖ ≤ 1 →
    (g : MvPowerSeries (Fin S.g) Cp) = C c * (f : MvPowerSeries (Fin S.g) Cp) →
    ∀ I, ((coeff I (De g) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp) =
      C c * ((coeff I (De f) : S.integralPowerSeries) : MvPowerSeries (Fin S.g) Cp)

structure generalKummerData (S : W4Base p Cp G) (n0 : ℕ) (actR : G →* (S.integralPowerSeries ≃+* S.integralPowerSeries))
    (De : S.integralPowerSeries →+* MvPowerSeries (Fin S.g) S.integralPowerSeries) where
  j : (n : ℕ) → n0 ≤ n → (S.integralPowerSeries →+* S.A n ⊤)
  j_equiv : ∀ n (hn : n0 ≤ n) (σ : G) f,
    ainfAction S σ (j n hn f : S.Ainf) = (j n hn (actR σ f) : S.Ainf)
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

def leafDataOfLaws (S : W4Base p Cp G) (n0 : ℕ) (hn0 : S.T ⊆ (S.lat n0 : Set (padicRationalSpace p S.h)))
    (actR : G →* (S.integralPowerSeries ≃+* S.integralPowerSeries)) (hA : semilinearActionLaws S actR)
    (De : S.integralPowerSeries →+* MvPowerSeries (Fin S.g) S.integralPowerSeries) (hD : taylorMapLaws S De)
    (K : generalKummerData S n0 actR De) : LeafData S where
  n0 := n0
  n0_T := hn0
  actR := actR
  actR_semi := hA.hsemi
  actR_X := hA.hX
  action_preserves_scalarMultiples := hA.hka
  De := De
  TaylorExpansion_constantCoeff := hD.hzero
  TaylorExpansion_coeff := hD.hcoeff
  TaylorExpansion_linear := hD.hlin
  pp := multiplicativePSeries S
  leafSeriesIntegral := multiplicativePSeries_int S
  leafSeriesConstantCoeff := multiplicativePSeries_const S
  linearity_property := multiplicativePSeries_lin S
  actA := ainfAction S
  actA_mono := ainfAction_mono₂ S
  ev := ainfConstantTermEval S
  ev_mono := constantEval_mono S
  j := K.j
  j_equiv := K.j_equiv
  j_lin := K.j_lin
  j_norm := K.j_norm
  j_ev := K.j_ev
  ev_le := fun n _ x hx => norm_constantEval_le_snorm S n x hx
  r := K.r
  r_pos := K.r_pos
  r_tend := K.r_tend
  tau := K.tau
  tau_mem := K.tau_mem
  tau_const := K.tau_const
  tau_bound := K.tau_bound
  tau_j := K.tau_j
  tau_i := K.tau_i

theorem formalActionOnIntegral_actionLaws (P : discreteValuedGaloisData p Cp G) : semilinearActionLaws (rankOneBase P) (formalActionOnIntegral P) where
  hsemi := formalActionOnIntegral_semilinear P
  hX := constantCoeff_formalActionOnIntegral_eq_zero P
  hka := exists_formalActionOnIntegral_eq_C_mul P

theorem baseTaylorMap_taylorMapLaws (P : discreteValuedGaloisData p Cp G) : taylorMapLaws (rankOneBase P) (baseTaylorMap P) where
  hzero := baseTaylorMap_zero P
  hcoeff := baseTaylorMap_coeff P
  hlin := baseTaylorMap_lin P

structure rankOneKummerData (P : discreteValuedGaloisData p Cp G) where
  j : (n : ℕ) → 0 ≤ n → ((rankOneBase P).integralPowerSeries →+* (rankOneBase P).A n ⊤)
  j_equiv : ∀ n (hn : 0 ≤ n) (σ : G) f,
    ainfAction (rankOneBase P) σ (j n hn f : (rankOneBase P).Ainf) =
      (j n hn (formalActionOnIntegral P σ f) : (rankOneBase P).Ainf)
  j_lin : ∀ n (hn : 0 ≤ n) (c : Cp) (f g : (rankOneBase P).integralPowerSeries), ‖c‖ ≤ 1 →
    (g : MvPowerSeries (Fin (rankOneBase P).g) Cp) = C c * (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) →
    (j n hn g : (rankOneBase P).Ainf) = (rankOneBase P).mono 0 (C c) * (j n hn f : (rankOneBase P).Ainf)
  j_norm : ∀ n (hn : 0 ≤ n) f, (rankOneBase P).snorm (j n hn f : (rankOneBase P).Ainf) ≤ 1
  j_ev : ∀ n (hn : 0 ≤ n) (f : (rankOneBase P).integralPowerSeries),
    ainfConstantTermEval (rankOneBase P) (j n hn f : (rankOneBase P).Ainf) =
      constantCoeff (f : MvPowerSeries (Fin (rankOneBase P).g) Cp)
  tau : (n : ℕ) → 0 ≤ n →
    ((rankOneBase P).A n ⊤ →+* MvPowerSeries (Fin (rankOneBase P).g) (rankOneBase P).Ainf)
  tau_mem : ∀ n (hn : 0 ≤ n) x I, coeff I (tau n hn x) ∈ (rankOneBase P).A n ⊤
  tau_const : ∀ n (hn : 0 ≤ n) x, constantCoeff (tau n hn x) = x
  tau_bound : ∀ n (hn : 0 ≤ n) x I,
    (rankOneBase P).snorm (coeff I (tau n hn x)) ≤ (levelRadius p n)⁻¹ ^ multiIndexTotalDegree I * (rankOneBase P).snorm x
  tau_j : ∀ n (hn : 0 ≤ n) f,
    tau n hn (j n hn f) =
      MvPowerSeries.map (((rankOneBase P).A n ⊤).subtype.comp (j n hn)) (baseTaylorMap P f)
  tau_i : ∀ m n (hm : 0 ≤ m) (hn : 0 ≤ n) (hmn : m ≤ n) (x : (rankOneBase P).A m ⊤),
    tau n hn ⟨x, (rankOneBase P).A_mono hmn ⊤ x.2⟩ =
      MvPowerSeries.subst
        (fun i => MvPowerSeries.map (algebraMap Cp (rankOneBase P).Ainf)
          ((rankOneBase P).powerSeriesFamilyIterate (multiplicativePSeries (rankOneBase P)) (n - m) i))
        (tau m hm x)

def rankOneKummerData.toG {P : discreteValuedGaloisData p Cp G} (K : rankOneKummerData P) :
    generalKummerData (rankOneBase P) 0 (formalActionOnIntegral P) (baseTaylorMap P) where
  j := K.j
  j_equiv := K.j_equiv
  j_lin := K.j_lin
  j_norm := K.j_norm
  j_ev := K.j_ev
  r := levelRadius p
  r_pos := levelRadius_pos₄ p
  r_tend := tendsto_levelRadius_one p
  tau := K.tau
  tau_mem := K.tau_mem
  tau_const := K.tau_const
  tau_bound := K.tau_bound
  tau_j := K.tau_j
  tau_i := K.tau_i

def rankOneLeafData (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) : LeafData (rankOneBase P) :=
  leafDataOfLaws (rankOneBase P) 0 (rankOneBase_T0 P) (formalActionOnIntegral P) (formalActionOnIntegral_actionLaws P) (baseTaylorMap P)
    (baseTaylorMap_taylorMapLaws P) K.toG

theorem rankOneLeafData_r (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) :
    (rankOneLeafData P K).r = levelRadius p := rfl

theorem rankOneLeafData_actR (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) :
    (rankOneLeafData P K).actR = formalActionOnIntegral P := rfl

theorem rankOneLeafData_De_eq_baseTaylorMap (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) :
    (rankOneLeafData P K).De = baseTaylorMap P := rfl

theorem rankOneLeafData_n0 (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) :
    (rankOneLeafData P K).n0 = 0 := rfl

theorem rankOneLeafData_pp_eq_multiplicativePSeries (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) :
    (rankOneLeafData P K).pp = multiplicativePSeries (rankOneBase P) := rfl

theorem rankOneLeafData_actA (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) :
    (rankOneLeafData P K).actA = ainfAction (rankOneBase P) := rfl

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
