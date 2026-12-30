import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.PolynomialSequences

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CoefficientSequences
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → HeckeSumsFiniteRepresentatives → SubgroupHeckeOperatorsCommute → St_hpR → St_Acv → St_Apo → HeckeSumOnWhittakerFunction → CompleteHomogeneousOnDeltaSequence → RecurrencesAndSeparation.CoefficientTranslationLinearity → GluedFunctionWhittakerValues := by
  intro kit hC hE hc _ hA hP hW hs hL k _ _ _ _ m X c P Φ₀ Φ' w _ hΦ
  obtain ⟨ν, o⟩ := ops (m := m + 1) hE hc X.v X.ϖ w.bas.unif
  have h0 : Continuous Φ₀ := w.bas.mg.choose_spec.1
  constructor
  · intro p hp0 hpm g hg
    obtain ⟨J₀, hJ⟩ := ev kit hA hP X w hΦ o g hg
    obtain ⟨a, h1, -, -⟩ := polynomialSequence_relation hL hW X w (y := 1) (map_one _) o J₀
    have cW : Continuous (co c p Φ₀) := (hC k (m + 1 + 1) c Φ₀ (m + 1 + 1) h0 w.bas.inv p (by omega)).1
    have e : ∀ x : Fin p → Ad k, co c p Φ' (RankinSelbergDefinitions.col p x * g) = ∑ z ∈ a.coeff.support, a.coeff z * co c p Φ₀ (RankinSelbergDefinitions.col p x * (g * io X.v z)) := fun x => by
      rw [coev kit c (hJ J₀ le_rfl) p _ (nn_col kit.mat (kit.ln k) (nn_self kit.mat (kit.ln k) g) p hpm x), h1, coT hL _ _ h0,
        T_apply]
      exact Finset.sum_congr rfl fun z _ => by
        show _ * co c p Φ₀ (RankinSelbergDefinitions.col p x * g * io X.v z) = _
        rw [mul_assoc (RankinSelbergDefinitions.col p x)]
    simp only [e]
    unfold avg
    have hi : ∀ z ∈ a.coeff.support, Integrable (fun x : Fin p → Ad k => a.coeff z * co c p Φ₀ (RankinSelbergDefinitions.col p x * (g * io X.v z)))
        ((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k)) := fun z _ =>
      Integrable.const_mul ((kit.avg k (Fin p)).int (fun x : Fin p → Ad k => co c p Φ₀ (RankinSelbergDefinitions.col p x * (g * io X.v z)))
        (cW.comp (GeneralLinearForms.Proofs₂.FourierCoefficientFourthPart.cont_col.mul continuous_const))) _
    show ∫ x in _, ∑ z ∈ a.coeff.support, a.coeff z * co c p Φ₀ (RankinSelbergDefinitions.col p x * (g * io X.v z)) ∂_ = 0
    rw [integral_finsetSum _ hi]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [integral_const_mul]
    have := w.z00 p hp0 hpm (g * io X.v z) (locallyCentreMirabolic_mul_local_blockEmbed kit.cmp hg X.v z)
    unfold avg at this
    rw [this, mul_zero]
  · intro y hy hy1 l
    have hg : y * pw X.v X.ϖ l ∈ CentreMirabolicLocus X.S := locallyCentreMirabolic_mul_local_blockEmbed kit.cmp hy X.v _
    obtain ⟨J₀, hJ⟩ := ev kit hA hP X w hΦ o _ hg
    obtain ⟨a, -, -, h3⟩ := polynomialSequence_relation hL hW X w hy1 o (max J₀ ((∑ i, l i).toNat + 1))
    have e0 : EigenvectorFromZeros.sq X.v X.ϖ c Φ₀ y = fun l => d0 l * co c 0 Φ₀ y := funext fun l => w.w0 y hy hy1 l
    have e1 := congrFun h3 l
    rw [e0, seqs hs X.α _ P _ l (by
      have : (∑ i, l i) < (((∑ i, l i).toNat + 1 : ℕ) : ℤ) := by omega
      exact lt_of_lt_of_le this (by exact_mod_cast le_max_right _ _))] at e1
    rw [e1, EigenvectorFromZeros.sq, EigenvectorFromZeros.sq, coev kit c (hJ _ (le_max_left _ _)) 0 _ (nn_self kit.mat (kit.ln k) _)]

end GeneralLinearForms.Proofs₂.CoefficientSequences
