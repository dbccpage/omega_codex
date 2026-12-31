import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.TraceFormulaStatement
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacters.Conductor
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.CompleteHomogeneous
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.NormBounds
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.SL2Traces
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.RootComparison
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.TraceCongruence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def satakeDivisorCoeff {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
    (bx : B.HPlace ka K → EllAdicAlgClosure l) (E : B.HDiv ka K) : EllAdicAlgClosure l :=
  ∏ x ∈ E.support, hC ({bx x, (bx x)⁻¹} : Multiset (EllAdicAlgClosure l)) (E x).toNat

def trivialSatakeDivisorCoeff {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
    (E : B.HDiv ka K) : EllAdicAlgClosure l :=
  ∏ x ∈ E.support, hC ({1, 1} : Multiset (EllAdicAlgClosure l)) (E x).toNat

theorem norm_satakeDivisorCoeff_sub_trivial_le {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime]
    (bx : B.HPlace ka K → EllAdicAlgClosure l) (hbx0 : ∀ x, bx x ≠ 0)
    (hnear : ∀ x, ‖bx x + (bx x)⁻¹ - 2‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) (E : B.HDiv ka K) :
    ‖satakeDivisorCoeff bx E - trivialSatakeDivisorCoeff E‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
  have hr1 : ‖(l : EllAdicAlgClosure l)‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (ellAdicAlgClosure_norm_prime_lt_one l) (by norm_num)
  have h2 : ‖(2 : EllAdicAlgClosure l)‖ ≤ 1 := by exact_mod_cast ellAdicAlgClosure_norm_natCast_le_one l 2
  apply norm_prod_sub_prod_le_of_norm_le_one₂ _ _ _ _ (by positivity)
  · intro x _
    exact (norm_completeHomogeneous_pair_sub_succ_le (bx x) (bx x)⁻¹ _ (mul_inv_cancel₀ (hbx0 x)) (hnear x) hr1.le h2 _).1
  · intro x _
    rw [completeHomogeneous_one_one]; exact_mod_cast ellAdicAlgClosure_norm_natCast_le_one l ((E x).toNat + 1)
  · intro x _
    rw [completeHomogeneous_one_one]
    exact (norm_completeHomogeneous_pair_sub_succ_le (bx x) (bx x)⁻¹ _ (mul_inv_cancel₀ (hbx0 x)) (hnear x) hr1.le h2 _).2

theorem twistedLFunctionPolynomial_of_twistedTraceFormula (hX : TwistedTraceFormula₂) (hCF : HeckeCharacterHasGaloisCharacter) (hHKr : HeckeLFunctionRoots) (hEul : EulerProductCoefficientIdentity) : TwistedLFunctionPolynomial := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv E _ _ _ _ _ j W hG hnD s hsc hs2 hs1 M x0 ch
    hx0 hdeg hH hTr
  have hFun : B.IsFunField ka K := hEnv.1
  have hUnif : ∀ V, B.IsUnif V (pi V : K) := hEnv.2.2.2
  have hHf : IsHecke (HeckeConductorPlaces M ch) ch := bCond_holds ka K M ch hH
  have hx0f : x0 ∉ HeckeConductorPlaces M ch := fun h => hx0 (Finset.mem_filter.1 h).1
  obtain ⟨et, -, -, hGal, -⟩ := hCF l p hp hlp ka K hFun pi hUnif (HeckeConductorPlaces M ch) x0 ch hx0f hdeg hHf hTr
  obtain ⟨A, hA1, hAt⟩ := hX l p hp hlp ka K hFun pi hUnif E j W hG hnD s hsc hs2 hs1 (HeckeConductorPlaces M ch) ch et
    hHf hGal
  obtain ⟨Bp, Bm, hBt, hBn, hBc, hBp, -⟩ := hHKr l p hp hlp ka K g K0 om ψ pi hEnv M ch hH
  have hFin : DivisorPlaceFiniteness ka K := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hFun
  have hb : ∀ x : B.HPlace ka K, ∃ b : EllAdicAlgClosure l, b ≠ 0 ∧ ∀ k : ℕ, y0 j W s (frX x ^ k) = b ^ k + b⁻¹ ^ k :=
    fun x => exists_normalisedTrace_pow_eq_pow_add_inv_pow TrPow_holds j W s hs2 (frX x)
  choose bx hbx0 hbx using hb
  have hr1 : ‖(l : EllAdicAlgClosure l)‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (ellAdicAlgClosure_norm_prime_lt_one l) (by norm_num)
  have hr0 : (0 : ℝ) ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by positivity
  have hnear : ∀ x, ‖bx x + (bx x)⁻¹ - 2‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
    intro x
    have := hbx x 1
    rw [pow_one, pow_one, pow_one] at this
    rw [← this]; exact norm_normalisedTrace_sub_two_le j W s hG hs1 _
  have hE0 : PowerSeries.mk (fun n : ℕ => cf pi (satakeDivisorCoeff bx) ch (HeckeConductorPlaces M ch) (n : ℤ)) *
      ((0 : Multiset (EllAdicAlgClosure l)).map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod =
      (A.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod :=
    (hEul ka K hFun hFin l pi (HeckeConductorPlaces M ch) (satakeDivisorCoeff bx) (y0 j W s) ch
      (fun x => {bx x, (bx x)⁻¹}) (fun E _ _ => rfl)
      (fun x _ k _ => by rw [hbx x k]; simp [ps]) A 0).1 (fun m hm => by rw [hAt m hm]; simp [ps])
  have hE1 : PowerSeries.mk (fun n : ℕ => cf pi (trivialSatakeDivisorCoeff (ka := ka) (K := K) (l := l)) ch (HeckeConductorPlaces M ch) (n : ℤ)) *
      ((Bm + Bm).map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod =
      ((Bp + Bp).map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod :=
    (hEul ka K hFun hFin l pi (HeckeConductorPlaces M ch) trivialSatakeDivisorCoeff (fun _ => (2 : EllAdicAlgClosure l)) ch
      (fun _ => {1, 1}) (fun E _ _ => rfl)
      (fun x _ k _ => by simp [ps]; norm_num) (Bp + Bp) (Bm + Bm)).1 (fun m hm => by
        rw [tS_const_eq_mul, (hBt m hm).1]; simp only [ps, Multiset.map_add, Multiset.sum_add]; ring)
  simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at hE0
  have hS : ∀ n : ℕ, ‖PowerSeries.coeff n (PowerSeries.mk (fun n : ℕ => cf pi (satakeDivisorCoeff bx) ch (HeckeConductorPlaces M ch) (n : ℤ))) -
      PowerSeries.coeff n (PowerSeries.mk (fun n : ℕ => cf pi (trivialSatakeDivisorCoeff (ka := ka) (K := K) (l := l)) ch (HeckeConductorPlaces M ch) (n : ℤ)))‖ ≤
      ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact norm_dirichletCoeff_sub_le pi _ _ ch (HeckeConductorPlaces M ch) (n : ℤ) (hFin.1 n) _ hr0 (norm_heckeCharacter_apply_eq_one M ch hH)
      (fun E _ => norm_satakeDivisorCoeff_sub_trivial_le bx hbx0 hnear E)
  obtain ⟨hcard, hprod⟩ := card_and_prod_of_powerSeries_close A Bp Bm _ _ _ hr0 hr1 hA1
    (fun b hb => hBn b (Multiset.mem_add.2 (Or.inl hb))) (fun b hb => hBn b (Multiset.mem_add.2 (Or.inr hb)))
    hE0 hE1 hS
  refine ⟨A, hA1, ?_, hAt, ?_⟩
  · have : (A.card : ℤ) + 2 * Bm.card = 2 * Bp.card := by exact_mod_cast hcard
    rw [← hBc]; linarith
  · have hBm1 : ‖Bm.prod‖ = 1 :=
      norm_multiset_prod_eq_one Bm (fun b hb => hBn b (Multiset.mem_add.2 (Or.inr hb)))
    have hsq : Bp.prod * Bp.prod = epC g K0 om ψ pi M ch ^ 2 * (Bm.prod * Bm.prod) := by
      rcases hBp with h | h <;> rw [h] <;> ring
    rw [hsq] at hprod
    have e : A.prod * (Bm.prod * Bm.prod) - epC g K0 om ψ pi M ch ^ 2 * (Bm.prod * Bm.prod) =
        (A.prod - epC g K0 om ψ pi M ch ^ 2) * (Bm.prod * Bm.prod) := by ring
    rw [e, norm_mul, norm_mul, hBm1, mul_one, mul_one] at hprod
    exact hprod

end FunctionFieldLFunctionRoots
end G
end PadicSections
