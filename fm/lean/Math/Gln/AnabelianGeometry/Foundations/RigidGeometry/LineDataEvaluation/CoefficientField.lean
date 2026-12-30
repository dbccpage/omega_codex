import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LineDataEvaluation.GeneratorModules
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S')

theorem series_eval_zero_on_disc (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : S.C.ev 0 j z = 0 :=
  (discEvalAddHom_apply S.C.toLr j hz 0).symm.trans (map_zero _)

theorem h_doubleSeries_eval_of_fixed (x : W.K) (hx : W.C.h x = x) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    S'.C.h (PT_ev W x j z) = PT_ev W x j z := by
  obtain ⟨h1, h2⟩ := (W.C.ft x).2.2.2.1 hx
  refine (S'.C.ft _).2.2.2.2 ⟨fun j' i hi => ?_, fun p hp => ?_⟩
  · rw [co_partialEval W _ j hz, h1 j' i hi, series_eval_zero_on_disc j hz]
  · have h3 := h2 p hp
    unfold po at h3 ⊢
    rw [co_partialEval W _ j hz, h3, series_eval_zero_on_disc j hz]

theorem doubleSeries_eval_monomial (ν : Fin (r' + 1) → ℤ) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    PT_ev W (mo W.C ν) j z = mo S'.C ν := by
  unfold mo PT_ev
  rw [co_of_eq_of_bounded_of_tendsto W.C.toLr ⟨‖(1 : S.K)‖, fun j i => ?_⟩ fun j => ?_]
  · congr 1
    funext j' n
    rcases eq_or_ne n (ν j') with h | h
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, ← map_one S.C.c, laurentEval_const]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, series_eval_zero_on_disc j hz]
  · rcases eq_or_ne i (ν j) with h | h
    · subst h; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, norm_zero]; exact norm_nonneg _
  · exact tendsto_const_nhds.congr' ((eventually_lt_atBot (ν j)).mono fun i hi => by rw [Pi.single_eq_of_ne (ne_of_lt hi)])

end D

section E
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S')

theorem term_g_mem_rational_doubleSeries (T : Tm E S S') (hG : TermHasIntegralCoeffs T W) (i : Fin 3) (hi : i ≠ 0) :
    T.g W i ∈ CoeffSubringSeries W.C (CoeffSubringSeries S.C k.1.toSubalgebra.toSubring (isClosed_field_toSubring k))
      (isClosed_coeffSubringSeries S.C _ (isClosed_field_toSubring k)) := by
  obtain ⟨-, -, hi1, hi2, -, -, -, hyB, -, -, -, -⟩ := hG
  have hinv : ∀ j n, ∀ j' n', S.C.co (W.C.co (Ring.inverse (TermDenominator T W i)) j n) j' n' ∈ k.1 := by
    rcases (show i = 1 ∨ i = 2 by fin_cases i <;> simp_all) with h | h <;> subst h
    · exact fun j n => (hi1 j n).2.2
    · exact fun j n => (hi2 j n).2.2
  refine mul_mem (add_mem (fun j n => (hyB j n).2.2) fun j n => ?_) (fun j n => hinv j n)
  rw [W.C.cs]
  split_ifs
  · exact fun j' n' => (T.on i).2.1.2 j' n'
  · exact zero_mem _

theorem factorProducts_mem_subring {n : ℕ} (N : ℕ) (F : Fin n → Fin 4 → W.K) {U : Subring W.K} (hF : ∀ i q, F i q ∈ U)
    (q : Fin (Fintype.card (Fin n × Fin N → Fin 4) + 1)) : FactorProducts N F q ∈ U := by
  refine Fin.cases ?_ (fun q => ?_) q
  · simp only [FactorProducts, Fin.cons_zero]; exact U.one_mem
  · simp only [FactorProducts, Fin.cons_succ]; exact U.prod_mem fun p _ => hF _ _

theorem sourceFactorsQuadruple_mem_rational {n : ℕ} (T : Fin n → Tm E S S') (hG : ∀ i, TermHasIntegralCoeffs (T i) W) (i : Fin n) (q : Fin 4) :
    SourceFactorsQuadruple T W i q ∈ CoeffSubringSeries W.C (CoeffSubringSeries S.C k.1.toSubalgebra.toSubring (isClosed_field_toSubring k))
      (isClosed_coeffSubringSeries S.C _ (isClosed_field_toSubring k)) := by
  fin_cases q
  · exact one_mem _
  · exact term_g_mem_rational_doubleSeries W (T i) (hG i) 1 (by decide)
  · exact term_g_mem_rational_doubleSeries W (T i) (hG i) 2 (by decide)
  · exact mul_mem (term_g_mem_rational_doubleSeries W (T i) (hG i) 1 (by decide)) (term_g_mem_rational_doubleSeries W (T i) (hG i) 2 (by decide))

theorem coeff_doubleSeries_eval_mem_field (k' : FinitePadicSubfield l) (hk : k.1 ≤ k'.1) {x : W.K} (hx : ∀ j n, ∀ j' n', S.C.co (W.C.co x j n) j' n' ∈ k.1)
    (j : Fin (r + 1)) {w : ℂ_[l]} (hw : ‖w‖ < 1) (hwk : w ∈ k'.1) (j' : Fin (r' + 1)) (m : ℤ) :
    S'.C.co (PT_ev W x j w) j' m ∈ k'.1 := by
  rw [co_partialEval W _ j hw]
  exact laurent_eval_mem_finiteExtension S.C.toLr k' (fun a b => hk (hx j' m a b)) hwk hw j

theorem const_mem_rational_series (k' : FinitePadicSubfield l) {s : ℂ_[l]} (hs : s ∈ k'.1) :
    S'.C.c s ∈ CoeffSubringSeries S'.C k'.1.toSubalgebra.toSubring (isClosed_field_toSubring k') := by
  intro j n
  rw [S'.C.cs]
  split_ifs
  · exact hs
  · exact zero_mem _

end E
end PadicSections.G.LocalCurveModels.Q
