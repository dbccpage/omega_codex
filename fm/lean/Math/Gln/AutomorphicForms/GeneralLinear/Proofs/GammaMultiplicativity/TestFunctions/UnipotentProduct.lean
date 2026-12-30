import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FactorOffPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.TranslateSums.CoefficientGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.TestFunctionConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (sup_one)
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (unipotent_archEmbed superdiagonal_archEmbed)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem moderateGrowth_mono₃ (ht : St_ht) {r r' : ℕ} (h : r ≤ r') {Φ : G k n → ℂ} (hΦ : HasModerateGrowthOfOrder r Φ) : HasModerateGrowthOfOrder r' Φ := by
  obtain ⟨hc, C, hC⟩ := hΦ
  refine ⟨hc, C, fun g => (hC g).trans ?_⟩
  have h1 := ((ht k n).one g).1
  have h2 := ((ht k n).one (1 : G k n)).1
  have C0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 1)
    have h3 : 0 < hh (1 : G k n) ^ r := pow_pos (lt_of_lt_of_le one_pos h2) r
    exact nonneg_of_mul_nonneg_left this h3
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 h) C0

theorem cont_up : Continuous (up m.le_succ : G k m → G k (m + 1)) := Continuous.units_map _ (by
  show Continuous fun g : Matrix (Fin m) (Fin m) (Ad k) =>
    (1 + inc (Ad k) (m + 1) m * (g - 1) * (inc (Ad k) (m + 1) m)ᵀ : Matrix (Fin (m + 1)) (Fin (m + 1)) (Ad k))
  fun_prop)

theorem localComponent_upperBlock (hm : St_mat) (u : Pl k) (h : G k m) : gv u (up m.le_succ h) = up m.le_succ (gv u h) := ((hm (Ad k) (m + 1)).map _ (pv u)).2.1 m m.le_succ h
theorem archComponent_upperBlock_eq (hm : St_mat) (h : G k m) : glInfiniteComponent (up m.le_succ h) = up m.le_succ (glInfiniteComponent h) := ((hm (Ad k) (m + 1)).map _ pinf).2.1 m m.le_succ h

theorem upperBlock_archEmbedding (hc : St_cmp) (hm : St_mat) (σ : GL (Fin m) (EE k)) : up m.le_succ (jE σ : G k m) = jE (up m.le_succ σ) := by
  refine (hc k (m + 1)).ext _ _ ?_ fun u => ?_
  · rw [archComponent_upperBlock_eq hm, ((hc k m).jE σ).1, ((hc k (m + 1)).jE _).1]
  · rw [localComponent_upperBlock hm, ((hc k m).jE σ).2 u, ((hc k (m + 1)).jE _).2 u, map_one]

theorem archEmbedding_mul_comm (hc : St_cmp) {z : G k n} (hz : glInfiniteComponent z = 1) (σ : GL (Fin n) (EE k)) : jE σ * z = z * jE σ := by
  refine (hc k n).ext _ _ ?_ fun u => ?_
  · rw [map_mul, map_mul, hz, one_mul, mul_one]
  · rw [map_mul, map_mul, ((hc k n).jE σ).2 u, one_mul, mul_one]

theorem pv_sup_eq_zero_of_localComponent_eq_one (hm : St_mat) (v : Pl k) {y : G k n} (h : gv v y = 1) : pv v (sup 0 y) = 0 := by
  have := (((hm (Ad k) n).map _ (pv v)).2.2.2 y).2.1 0
  rw [← this]
  show sup 0 (gv v y) = 0
  rw [h, sup_one hm]

theorem ev_zero (v : Pl k) : ev v (0 : v.adicCompletion k) = 0 := Prod.ext rfl (RestrictedProduct.single_zero ..)

theorem psi_neg (hp : St_psi) (c : k) (z : Ad k) : psi (algebraMap k _ c * z) * psi (algebraMap k _ (-c) * z) = 1 := by
  rw [← (hp k).1, map_neg, neg_mul, add_neg_cancel]
  have := (hp k).2.2.2.1 0
  rwa [map_zero] at this

theorem near_mono {S' : Finset (Pl k)} {M₀ M : (Ad k)ˣ} {y : G k n} (h : Near (S' : Set (Pl k)) 0 M₀ y) (hM : ∀ u ∈ S', ‖pv u M₀.val‖ ≤ ‖pv u M.val‖) : Near Set.univ 0 M y := by
  refine ⟨h.1, fun w hw => absurd (Set.mem_univ w) hw, fun u => ⟨(h.2.2 u).1, fun a b => ?_⟩⟩
  by_cases hu : u ∈ S'
  · exact ((h.2.2 u).2 a b).trans (hM u hu)
  · rw [h.2.1 u (by simpa using hu)]; simp

theorem nb {A B : ℂ} {a b : ℝ} (hA : ‖A - 1‖ ≤ a) (hB : ‖B - 1‖ ≤ b) : ‖A * B - 1‖ ≤ a * b + a + b := by
  have e : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hA)) hB)
  rw [norm_mul]; exact mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)

theorem re_ge {Z : ℂ} {d : ℝ} (h : ‖Z - 1‖ ≤ d) : 1 - d ≤ Z.re := by
  have h1 := (abs_le.1 ((abs_re_le_norm (Z - 1)).trans h)).1
  simp only [sub_re, one_re] at h1
  linarith

theorem uni_mul (hm : St_mat) {R : Type} [CommRing R] {y y' : GL (Fin n) R} (h : Uni y) (h' : Uni y') : Uni (y * y') := by
  have z := (hm R n).z0
  rw [(z _).2.1] at h h' ⊢
  exact ((hm R n).zs 0).2.1 y y' h h'

end GeneralLinearForms.Proofs₂.TestFunctionConstruction
