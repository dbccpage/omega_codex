import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Newforms.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.CompactOpen
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.CosetRepresentatives

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.LocalLevelNormalisedVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co
open GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.LocalZetaIntegral GeneralLinearForms.Proofs₂.RecurrenceEigenvector GeneralLinearForms.Proofs₂.NewformConstruction GeneralLinearForms.Proofs₂.ClassLocalFactorisation GeneralLinearForms.Proofs₂.NewformTheorem

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem key0 (Bs : AdeleComponentProperties k) (Cn : AdelicGLComponentProperties k n) (C : AdelicGLComponentProperties k (n + 1)) (hmat : ReductionTheory.St_mat) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    {l : Fin n → ℤ} {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) {B ηv : GL (Fin (n + 1)) (v.adicCompletion k)} (hB : Uni B) (hη : ηv ∈ KO v (n + 1))
    (h : up n.le_succ ((dg fun i => ϖ ^ l i) * κ) = B * ηv) : l = 0 ∧ ‖sup 0 B‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨funext fun i => i.elim0, ?_⟩
    have : sup 0 B = 0 := by
      unfold sup
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun e => ?_
      have := a.2; have := b.2; omega
    rw [this]; simp
  · obtain ⟨e, T, u, hT, he, hl, hu, hBu, hint⟩ := diagonal_support_exponent Bs Cn C hmat GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition.main hϖ hn hκ (fun a b _ hab => hB a b hab) hη h
    have T1 : T = 1 := Units.ext (by rw [hT, hB 0 0 le_rfl, if_pos rfl]; rfl)
    have e0 : e = 0 := by
      rw [T1, Units.val_one, map_one, ← WithZero.exp_zero] at he
      have := WithZero.exp_injective he
      omega
    have d1 : (blockScalarDiagonal 1 (1 : (v.adicCompletion k)ˣ) : GL (Fin (n + 1)) (v.adicCompletion k)) = 1 := by
      refine Units.ext ?_
      show Matrix.diagonal _ = (1 : Matrix _ _ _)
      rw [← Matrix.diagonal_one]; congr 1; funext a; split_ifs <;> simp
    rw [T1, d1, mul_one] at hBu
    refine ⟨by rw [hl, e0]; funext i; unfold le0; simp, ?_⟩
    rw [hBu]; exact hint e0.ge

theorem near_mono {S : Set (Pl k)} {M M₀ : (Ad k)ˣ} {m : ℕ} (h : ∀ w ∈ S, ‖pv w M₀.val‖ ≤ ‖pv w M.val‖) {y : G k m} (hy : Near S 0 M₀ y) : Near S 0 M y :=
  ⟨hy.1, hy.2.1, fun w => ⟨(hy.2.2 w).1, fun a b => by
    by_cases hw : w ∈ S
    · exact ((hy.2.2 w).2 a b).trans (h w hw)
    · rw [hy.2.1 w hw]; simp⟩⟩

theorem exM (modv : LocalZetaFunction.ModulusWithGivenComponent) (v : Pl k) (M : (Ad k)ˣ) : ∃ M₀ : (Ad k)ˣ, IsModulus₂ {v} M₀ ∧ ‖pv v M₀.val‖ ≤ ‖pv v M.val‖ := by
  by_cases h : ‖pv v M.val‖ ≤ 1
  · obtain ⟨M₀, h1, h2⟩ := modv k v (pv v M.val) (M.isUnit.map (pv v)).ne_zero h
    exact ⟨M₀, h1, by rw [h2]⟩
  · obtain ⟨M₀, h1, h2⟩ := modv k v 1 one_ne_zero (by simp)
    exact ⟨M₀, h1, by rw [h2, norm_one]; exact (not_le.1 h).le⟩

theorem lev_co [AdeleTopologyProperties k] (coL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {m : ℕ} {S : Set (Pl k)} {M : (Ad k)ˣ} (c : k) {Φ : G k m → ℂ} (cΦ : Continuous Φ) (h : Lev S M Φ) : Lev S M (co c 0 Φ) := fun y g hy => by
  have e := congrFun (coL k m c 0 (Finsupp.single y 1) Φ cΦ) g
  rw [act_single, one_mul] at e
  rw [← e]
  congr 1
  funext g'
  rw [act_single, one_mul, h y g' hy]

end GeneralLinearForms.Proofs₂.LocalLevelNormalisedVector
