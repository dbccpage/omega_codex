import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.Doubling.ProductOneForm
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.FormOperations.ContinuousOrbitVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantNormTwist
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound
open GeneralLinearForms.Proofs₂.FourierCoefficientTwist (coF_mul_of_col_invariant)

theorem core (htw : TwistsAndSmoothing.DetTwistPreservesCuspForms) (hht : GodementJacquet.St_ht) (hht2 : GodementJacquet.St_ht2) (hln : AdelicAnalysis.AllIdeleLogNormProperties) (hdif : AdelicAnalysis.St_dif) (hdat : AdelicAnalysis.TrivialExtensionDatumExists) (hcusp : AdelicAnalysis.St_cusp)
    (hm : ReductionTheory.St_mat) (hprep : RankinSelbergIntegrals.ExistsPreparedData) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (a : Sys k) (c : k) (x : ℝ)
    (hPa : Par f S a) (hU : IsUnramifiedCharacterOff c S) : ∃ φ : G k f.n → ℂ, InCuspidalClass f φ ∧
      AA c S (fun u => (a u).map (· * ((q u ^ (-x) : ℝ) : ℂ))) (fun g => φ g * Real.exp (-(-x) * lnd g)) := by
  obtain ⟨X, hXι, _, _⟩ := hdat k
  obtain ⟨D, hD⟩ := hdif k
  have hl := hln k
  have hB : Base c D (placesOver₉ k (S : Set (Pl k))) (fun _ : Fin f.n => (1 : (Ad k)ˣ)) := by
    intro i
    refine ⟨by simp, fun _ _ => by simp, fun _ u hu => ?_⟩
    have e : rt (fun _ : Fin f.n => (1 : (Ad k)ˣ)) i = 1 := by unfold rt; split_ifs <;> simp
    rw [e, Units.val_one, mul_one]
    exact hU.2 D hD u (by rwa [PairIntegralUnequalRank.placesOver_self_unequalRankBounds] at hu)
  obtain ⟨η, M, φ, hP, hne, hprod⟩ := hprep k k X f S a c D _ hU.1 hD (PairIntegralUnequalRank.parUp hPa) hB
  have hdg1 : (dg (fun _ : Fin f.n => (1 : (Ad k)ˣ)) : G k f.n) = 1 := TestFunctionSupport.diagonalGL_pi_one hm
  rw [hdg1] at hne
  have hmem := hP.mem
  rw [PairIntegralUnequalRank.placesOver_self_unequalRankBounds] at hmem
  have hlev : Lev Set.univ M φ := by have := hP.lev; rwa [PairIntegralUnequalRank.ideleEmbedding_eq_id X.toExt hXι] at this
  have T := htw k f.n φ (-x)
  have hlm : ∀ g h : G k f.n, lnd (g * h) = lnd g + lnd h := fun g h => by unfold lnd; rw [map_mul, hl.mul]
  have hl1 : ln (1 : (Ad k)ˣ) = 0 := by have := hl.mul 1 1; rw [mul_one] at this; linarith
  have hcol : ∀ p (y : Fin p → Ad k) (g : G k f.n), lnd (col p y * g) = lnd g := fun p y g => by
    have hu : Uni (col p y : G k f.n) := ((hm (Ad k) f.n).col p y 0).1.1
    rw [hlm]; unfold lnd; rw [((hm (Ad k) f.n).z0 _).2.2.2.2.2.2 hu, hl1, zero_add]
  obtain ⟨c₂, hc₂, _⟩ := hht2 k f.n
  have H := hht k f.n
  have hφ0 : (φ : G k f.n → ℂ) ≠ 0 := by
    intro h
    apply hne
    unfold co
    rw [h, GeneralLinearForms.Proofs₂.MatrixZetaZeroCoefficients.fourierCoefficient_zero]
    rfl
  have hCl : InCuspidalClass f φ := by
    have hcu : IsCuspForm (φ : G k f.n → ℂ) := (hcusp k f.n φ).2 φ.continuous hmem.1 (fun z => ⟨η z, hmem.2.1 z⟩)
      ⟨‖φ‖, fun g => φ.norm_coe_le_norm g⟩ hφ0
    refine ⟨hcu, ?_, M, ⟨hP.md.1, hP.md.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩, hlev⟩
    refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun u hu => ?_)
    by_contra hn
    exact hu ⟨a u, hPa u (by simpa using hn), hmem.2.2 u hn⟩
  refine ⟨φ, hCl, ⟨⌈|x| * c₂⌉₊, ?_, ‖φ‖ * Real.exp (|x| * c₂), fun g => ?_⟩, (T.1 hmem.1).1, fun z => ?_, ⟨M, hP.md, T.2.2.1 M hlev⟩, fun u hu => ⟨T.2.1 u (a u) (hmem.2.2 u hu), fun h0 => ?_⟩, ?_⟩
  · exact φ.continuous.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (hl.cont.comp Matrix.GeneralLinearGroup.continuous_det))))
  · have h1 := (H.one g).1
    have hpos : 0 < hh g := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    refine mul_le_mul (φ.norm_coe_le_norm g) ?_ (Real.exp_pos _).le (norm_nonneg _)
    have e1 : -(-x) * lnd g ≤ |x| * c₂ + |x| * c₂ * Real.log (hh g) := by
      have a1 : -(-x) * lnd g ≤ |x| * |lnd g| := by rw [neg_neg, ← abs_mul]; exact le_abs_self _
      have a2 : |x| * |lnd g| ≤ |x| * (c₂ * (1 + Real.log (hh g))) := mul_le_mul_of_nonneg_left (hc₂ g) (abs_nonneg _)
      linarith
    calc Real.exp (-(-x) * lnd g) ≤ Real.exp (|x| * c₂ + |x| * c₂ * Real.log (hh g)) := Real.exp_le_exp.2 e1
      _ = Real.exp (|x| * c₂) * hh g ^ (|x| * c₂) := by rw [Real.exp_add, Real.rpow_def_of_pos hpos, mul_comm (Real.log _)]
      _ ≤ Real.exp (|x| * c₂) * hh g ^ ((⌈|x| * c₂⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)) (Real.exp_pos _).le
      _ = _ := by rw [Real.rpow_natCast]
  · refine ⟨η z * Real.exp (-(-x) * lnd (blockScalarDiagonal f.n z : G k f.n)), fun g => ?_⟩
    rw [hmem.2.1, hlm, mul_add, Real.exp_add]; push_cast; ring
  · obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    have hq : ((q u ^ (-x) : ℝ) : ℂ) ≠ 0 := by
      have : 1 < q u := by unfold q; exact_mod_cast HeightOneSpectrum.one_lt_absNorm u
      exact_mod_cast (Real.rpow_pos_of_pos (by linarith) _).ne'
    have hz' : z = 0 := by
      rcases mul_eq_zero.1 hz0 with h | h
      · exact h
      · exact absurd h hq
    exact hprod u (by rwa [PairIntegralUnequalRank.placesOver_self_unequalRankBounds]) (Multiset.prod_eq_zero (hz' ▸ hz))
  · have := congrFun (coF_mul_of_col_invariant c φ (fun g => ((Real.exp (-(-x) * lnd g) : ℝ) : ℂ)) (fun p y g => by rw [hcol]) (f.n - 1 - 0)) 1
    show coF c _ (f.n - 1 - 0) 1 ≠ 0
    rw [this]
    exact mul_ne_zero hne (by exact_mod_cast (Real.exp_pos _).ne')

end GeneralLinearForms.Proofs₂.DeterminantNormTwist
