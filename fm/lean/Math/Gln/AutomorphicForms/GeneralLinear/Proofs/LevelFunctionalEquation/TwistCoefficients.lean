import Gln.AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.TwistedSatakeParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Twists.TwistedForm
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.FiniteCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalCutoff.DeterminantNearOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelFunctionalEquationTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LocalLevelBound GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def tx (χ : (Ad k)ˣ →* ℂ) (φ : G k n → ℂ) : G k n → ℂ := fun g => φ g * χ (GeneralLinearGroup.det g)

theorem component_det_val (v : Pl k) (g : G k n) : pv v (GeneralLinearGroup.det g).val = (gv v g).val.det := by
  simp [gv, RingHom.map_det, RingHom.mapMatrix_apply]

theorem character_eq_one_of_congr_one (hB : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {N a : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hD : MatrixZetaIntegrals.TwistingDatum S N a χ) (z : (Ad k)ˣ)
    (h1 : ∀ v, ‖pv v z.val‖ = 1) (h2 : ∀ v, ‖pv v (z.val - 1)‖ ≤ ‖pv v (N ^ 2).val‖) : χ z = 1 := by
  have B := hB.bas k
  have n2 : ∀ v, ‖pv v (N ^ 2).val‖ ≤ ‖pv v N.val‖ := fun v => by
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, sq]
    exact mul_le_of_le_one_left (norm_nonneg _) (hD.md.2.1 v)
  rw [hD.val z fun v => ⟨h1 v, (h2 v).trans (n2 v)⟩]
  have p0 : pinf (MatrixZetaIntegrals.fn a.val * (z.val - 1)) = 0 := by
    rw [map_mul, MatrixZetaIntegrals.fn, map_sub, (B.infiniteEmbeddingComponents _).1, sub_self, zero_mul]
  have it : IsIntegralAdele₂ (MatrixZetaIntegrals.fn a.val * (z.val - 1)) := by
    intro v
    rw [map_mul, MatrixZetaIntegrals.fn, map_sub (pv v) a.val, (B.infiniteEmbeddingComponents _).2 v, sub_zero, norm_mul]
    have := hD.nm.2 v
    rw [Units.val_mul, map_mul, norm_mul] at this
    rw [← this]
    exact mul_le_mul_of_nonneg_left (h2 v) (norm_nonneg _)
  rw [(hB.psi k).2.2.2.2 _ it, p0]; simp [ee]

theorem character_det_archimedean_eq_one (hB : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {N a : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hD : MatrixZetaIntegrals.TwistingDatum S N a χ) (x : GL (Fin n) (EE k)) :
    χ (GeneralLinearGroup.det (jE x : G k n)) = 1 := by
  have e : ∀ v, pv v (GeneralLinearGroup.det (jE x : G k n)).val = 1 := fun v => by
    rw [component_det_val, ((hB.cmp k n).jE x).2 v]; simp
  refine character_eq_one_of_congr_one hB hD _ (fun v => by rw [e]; simp) fun v => ?_
  rw [map_sub, e, map_one, sub_self, norm_zero]; exact norm_nonneg _

theorem chi_near (hB : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {N a : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hD : MatrixZetaIntegrals.TwistingDatum S N a χ) (y : G k n) (hy : Near Set.univ 0 (N ^ 2) y) :
    χ (GeneralLinearGroup.det y) = 1 := by
  have B := hB.bas k
  refine character_eq_one_of_congr_one hB hD _ (fun v => ?_) fun v => ?_
  · rw [component_det_val]
    have := GeneralLinearForms.Proofs₂.IwahoriTwistedForm.valued_det_eq_one_of_mem_maximalCompact₂ v _ (hy.2.2 v).1
    have h := ((B.nrm v (gv v y).val.det).2.1 0).1 (by simpa using this)
    simpa using h
  · rw [map_sub, component_det_val, map_one]
    refine GeneralLinearForms.Proofs₂.CutoffVectorConstruction.det_near B _ (norm_nonneg _) ?_ (hy.2.2 v).2
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hD.md.2.1 v)

theorem near_up {S : Set (Pl k)} {N M : (Ad k)ˣ} {y : G k n} (h : Near S 0 N y) (le : ∀ v, ‖pv v N.val‖ ≤ ‖pv v M.val‖) : Near Set.univ 0 M y :=
  ⟨h.1, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨(h.2.2 v).1, fun a b => ((h.2.2 v).2 a b).trans (le v)⟩⟩

theorem char_det_mul_jE (hB : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {N a : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hD : MatrixZetaIntegrals.TwistingDatum S N a χ) (g : G k n) (x : GL (Fin n) (EE k)) :
    χ (GeneralLinearGroup.det (g * jE x)) = χ (GeneralLinearGroup.det g) := by
  rw [map_mul, map_mul, character_det_archimedean_eq_one hB hD, mul_one]

variable [AdeleTopologyProperties k]

theorem step_twist (χ : (Ad k)ˣ →* ℂ) (c : k) (p : ℕ) (φ : G k n → ℂ) : step c p (tx χ φ) = tx χ (step c p φ) := by
  funext g
  simp only [step, tx, avg]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, RankinSelbergDefinitions.col, GeneralLinearForms.Proofs₂.TwistsOfForms.det_uni, map_one, mul_one]
  ring

theorem fourierCoefficient_twist (χ : (Ad k)ˣ →* ℂ) (c : k) (p : ℕ) (φ : G k n → ℂ) : co c p (tx χ φ) = tx χ (co c p φ) := by
  have : ∀ j, coF c (tx χ φ) j = tx χ (coF c φ j) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp only [coF]; rw [ih, step_twist]
  exact this _

end GeneralLinearForms.Proofs₂.LevelFunctionalEquationTwist
