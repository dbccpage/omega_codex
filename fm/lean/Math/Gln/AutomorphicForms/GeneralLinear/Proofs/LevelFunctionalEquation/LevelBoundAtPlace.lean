import Gln.AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.Generation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.ClosedSubspaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.Nonvanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.EulerProductLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.UnipotentDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelBoundOnSet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LocalLevelBound GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation
open GeneralLinearForms.Proofs₂.BigCellGeneration (act_act)
open GeneralLinearForms.Proofs₂.MultiplicityOneLocalData (localLevel_mono₃ act_mem_span_translates)
open GeneralLinearForms.Proofs₂.LocalGammaNonvanishing (eig)
open GeneralLinearForms.Proofs₂.IntegralEulerProduct (norm_unif)
open GeneralLinearForms.Proofs₂.ClosurePreservation (comm)
open GeneralLinearForms.Proofs₂.LocalLevelNormalisedVector (near_mono)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem on_mono {A B : Finset (Pl k)} (h : A ⊆ B) {y : G k n} (hy : IsTrivialOffPlaces A y) : IsTrivialOffPlaces B y :=
  ⟨hy.1, fun u hu => hy.2 u fun h' => hu (Finset.mem_coe.2 (h (Finset.mem_coe.1 h')))⟩

theorem on_mul {A : Finset (Pl k)} {x y : G k n} (hx : IsTrivialOffPlaces A x) (hy : IsTrivialOffPlaces A y) : IsTrivialOffPlaces A (x * y) :=
  ⟨by rw [map_mul, hx.1, hy.1, one_mul], fun u hu => by rw [map_mul, hx.2 u hu, hy.2 u hu, one_mul]⟩

theorem supp {H : Type} [Group H] (μ m : H →₀ ℂ) (z : H)
    (hz : z ∈ (μ.sum fun y c => m.sum fun x d => Finsupp.single (y * x) (c * d)).support) :
    ∃ y ∈ μ.support, ∃ x ∈ m.support, z = y * x := by
  obtain ⟨y, hy, h1⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hz)
  obtain ⟨x, hx, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h1)
  exact ⟨y, hy, x, hx, Finset.mem_singleton.1 (Finsupp.support_single_subset h2)⟩

theorem lev_comm (c : AdelicAnalysis.St_cmp) {w : Pl k} {N : (Ad k)ˣ} {ψ : G k n → ℂ} {ν : G k n →₀ ℂ} (T : Finset (Pl k))
    (hν : ∀ y ∈ ν.support, IsTrivialOffPlaces T y) (hw : w ∉ T) (h : Lev {w} N ψ) : Lev {w} N (act ν ψ) := by
  intro y g hy
  unfold act
  refine Finsupp.sum_congr fun x hx => ?_
  have e : y * x = x * y := comm c (Or.inr (hν x hx).1) fun u => by
    by_cases hu : u = w
    · subst hu; exact Or.inr ((hν x hx).2 u (by simpa using hw))
    · exact Or.inl (hy.2.1 u (by simpa using hu))
  rw [mul_assoc, e, ← mul_assoc, h y _ hy]

theorem num (t d Q : ℝ) (a m : ℕ) (t0 : 0 < t) (d0 : 0 < d) (Q0 : 0 < Q) (h : t * d < 1) (hu : Q ^ a ≤ (d / t) ^ m) :
    t ^ (2 * m) ≤ (Q⁻¹) ^ a := by
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos Q0 a)]
  calc t ^ (2 * m) * Q ^ a ≤ t ^ (2 * m) * (d / t) ^ m := by gcongr
    _ = (t * d) ^ m := by rw [pow_mul, ← mul_pow]; congr 1; field_simp
    _ ≤ 1 := pow_le_one₀ (by positivity) h.le

theorem atv [IsTotallyReal k] [AdeleTopologyProperties k] (hq1 : NumberFieldPlaces.St_q1) (hB : ConverseTheoremPreliminaries.St_base) (hlv : ConverseTheoremPreliminaries.ExistsLocalLevelsAndUniformisers) (hlc : GodementJacquet.AdicCompletionProperMeasure) (hlj : LocalZetaFunction.LevelIffLocalLevel)
    (g1 : LocalZetaFunction.St_gs1) (g2 : LocalZetaFunction.EigenvaluesScalarOnClass) (hjp : LocalLevelBound.OrderBoundsLevel) (hup : St_up) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hq : IsModulusBelowDifferent S M) (f : Form k) (ε : ℤ)
    (M₀ : (Ad k)ˣ) (hε : ε = 1 ∨ ε = -1) (hz : HasClassLevelOnPlaces S M f) (v : Pl k) (hv : v ∈ S) :
    ∃ ν : G k f.n →₀ ℂ, (∀ y ∈ ν.support, IsTrivialOffPlaces {v} y) ∧ ∀ φ, (φ ≠ 0 → InCuspidalClass f φ) → Lev {v} M₀ φ →
      Lev {v} (M ^ (2 * f.n)) (act ν φ) ∧ ∀ y, gv v y = 1 → co (ε : k) 0 (act ν φ) y = co (ε : k) 0 φ y := by
  obtain ⟨φ₀, c0, l0⟩ := hz v hv
  obtain ⟨_, ⟨μ, hμ⟩, _⟩ := hlc k v
  obtain ⟨ψ, c, cψ, hc⟩ := g1 k v μ f φ₀ c0
  have hG := g2 k v μ f ψ c cψ hc
  obtain ⟨δ, ϖ, hl⟩ := hlv k
  obtain ⟨a, oa, _, H⟩ := hjp k v μ f c (ϖ v) (eig c0) hG (hl v).2
  obtain ⟨D, hD⟩ := hB.dif k
  have t0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have d0 : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
  have td := hq.2.2 D hD v hv
  have d1 : 1 ≤ ‖pv v D.val‖ := by
    have h1 := hD.2.1 v
    have h2 : ‖pv v D.val‖ * ‖pv v (D⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
    nlinarith [norm_nonneg (pv v D.val)]
  have t1 : ‖pv v M.val‖ < 1 := by nlinarith [norm_nonneg (pv v M.val)]
  have up := hup k v μ f c a φ₀ (pv v M.val) D hD hG oa c0 l0 t0 t1
  obtain ⟨ν, sν, Hν⟩ := H ε M₀ hε
  refine ⟨ν, sν, fun φ hφ lφ => ?_⟩
  by_cases z : φ = 0
  · subst z
    have : act ν (0 : G k f.n → ℂ) = 0 := by funext g; simp [act]
    rw [this]; exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨h1, h2⟩ := Hν φ (hφ z) lφ
    refine ⟨(hlj k v f.n _ _).2 (localLevel_mono₃ ?_ h1), h2⟩
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, norm_pow, norm_unif (hB.bas k) v _ (hl v).2]
    exact num _ _ _ _ _ (norm_pos_iff.2 t0) (norm_pos_iff.2 d0) (by linarith [(hq1 k).1 v]) td up

end GeneralLinearForms.Proofs₂.LevelBoundOnSet
