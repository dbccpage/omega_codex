import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Monomials
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S : Sv P r} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem coeff_ex_sv_mul_eq_sum (q : ℕ) (v : PoleGeneratorIndex S'.D q → Ω) (x : S'.K) (j : Fin (r' + 1)) (m : ℤ) :
    S'.C.co (X'.ex (GeneratorCombination X' q v) * x) j m = ∑ p, b.j (v p) * S'.C.co (X'.ex (PoleGenerator X' q p) * x) j m := by
  simp only [GeneratorCombination, map_sum, expansion_smul, Finset.sum_mul, mul_assoc, Finset.sum_apply, coeff_const_mul_section]

theorem coeff_ex_sv_mul_sub_a_eq_sum (hL3 : L3) (q : ℕ) (v : PoleGeneratorIndex S'.D q → Ω) (x : S'.K) (j : Fin (r' + 1)) (m : ℤ) :
    S'.C.co (X'.ex (GeneratorCombination X' q v) * x - S'.C.a (X'.ex (GeneratorCombination X' q v) * x)) j m =
      ∑ p, b.j (v p) * S'.C.co (X'.ex (PoleGenerator X' q p) * x - S'.C.a (X'.ex (PoleGenerator X' q p) * x)) j m := by
  simp only [GeneratorCombination, map_sum, expansion_smul, Finset.sum_mul, mul_assoc, a_const_mul_eq_const_mul_a hL3, ← Finset.sum_sub_distrib, ← mul_sub,
    Finset.sum_apply, coeff_const_mul_section]

theorem generatorSourceSeries_mem_coeffSubring (hL3 : L3) (W : DoubleSeries S S') (q : ℕ) (p : PoleGeneratorIndex S'.D q) : GeneratorSourceSeries X' W q p ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 := by
  rw [mem_coeffSubringSeries]; intro j n
  simp only [GeneratorSourceSeries]; rw [W.ok.2]
  exact ((hL3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C).2.1 _ 1).2.1

theorem eval_coeff_row (hL1 : L1) (hL3 : L3) (W : DoubleSeries S S') (q : ℕ) (p : PoleGeneratorIndex S'.D q) (x : W.K) (hx : x ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2)
    (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) (j' : Fin (r' + 1)) (m : ℤ) :
    S.C.ev (W.C.co (GeneratorSourceSeries X' W q p * x - W.C.a (GeneratorSourceSeries X' W q p * x)) j' m) j z =
      S'.C.co (X'.ex (PoleGenerator X' q p) * PT_ev W x j z - S'.C.a (X'.ex (PoleGenerator X' q p) * PT_ev W x j z)) j' m := by
  rw [← co_partialEval W _ j hz, doubleSeries_eval_sub W _ _ j hz, (pointEval_a_and_pointEval_h W hL3 X'.pl.2.1 _ j hz).1,
    partialEval_mul_of_coeff_mem_B W hL1 ((mem_coeffSubringSeries _ _ _).mp (generatorSourceSeries_mem_coeffSubring X' hL3 W q p)) ((mem_coeffSubringSeries _ _ _).mp hx) j hz]
  simp only [GeneratorSourceSeries, partialEval_psi W _ j hz]

theorem eval_polar_row (hL1 : L1) (hL3 : L3) (W : DoubleSeries S S') (q : ℕ) (p : PoleGeneratorIndex S'.D q) (x : W.K) (hx : x ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2)
    (n : ℕ) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) (j' : Fin (r' + 1)) (m : ℕ) :
    S.C.ev (po (W.C.co (GeneratorSourceSeries X' W q p * x * mo W.C (fun _ => (n : ℤ)))) (j', m)) j z =
      po (S'.C.co (X'.ex (PoleGenerator X' q p) * PT_ev W x j z * mo S'.C (fun _ => (n : ℤ)))) (j', m) := by
  have hyx := (CoeffSubringSeries W.C S.C.B S.C.um.2.2.2).mul_mem (generatorSourceSeries_mem_coeffSubring X' hL3 W q p) hx
  simp only [po]
  rw [← co_partialEval W _ j hz, partialEval_mul_of_coeff_mem_B W hL1 ((mem_coeffSubringSeries _ _ _).mp hyx) ((mem_coeffSubringSeries _ _ _).mp (monomial_mem_coeffSubring W _)) j hz,
    partialEval_mul_of_coeff_mem_B W hL1 ((mem_coeffSubringSeries _ _ _).mp (generatorSourceSeries_mem_coeffSubring X' hL3 W q p)) ((mem_coeffSubringSeries _ _ _).mp hx) j hz,
    pointEval_monomial W _ j hz]
  simp only [GeneratorSourceSeries, partialEval_psi W _ j hz]
theorem poleBounded_of_section_at_point (hL1 : L1) (hL3 : L3) (W : DoubleSeries S S') (T : Set S.K) (hT : T ⊆ RationalOnDiscSubring S) {d : ℕ} (t : Fin (d + 1) → W.K) (u : W.K)
    (ν : Fin (r' + 1) → ℤ) (hL : IsLineDatum W.C T ρ t u ν) (n q G0 : ℕ) (hG : ∀ p ∈ S'.D.Γ, p.2 < G0) (hq : ∀ j', (n : ℤ) + ν j' + G0 ≤ q)
    (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) (s : F')
    (hS : IsTwistedSectionAtLevel S'.C (fun i => PT_ev W (t i) j z) (PT_ev W u j z) n (X'.ex s)) : ExpansionIsSectionAtLevel X' q s := by
  obtain ⟨ht0, vl, yl, hh, -, huv, -, -, hc⟩ := hL
  have hKB : ∀ x, (∀ j n, W.C.co x j n ∈ T) → x ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 :=
    fun x hx => (mem_coeffSubringSeries _ _ _).mpr (fun j n => (Subring.mem_inf.mp (hT (hx j n))).1)
  have huB := hKB u (fun j n => (hc j n).1)
  have hvB := hKB vl (fun j n => (hc j n).2.1)
  have hA : X'.ex s ∈ S'.C.A := by
    have := hS.1 0
    simp only at this
    rwa [ht0, partialEval_one W j hz, mul_one] at this
  have hB := hS.2
  have hprod : PT_ev W u j z * PT_ev W vl j z = mo S'.C ν := by
    rw [← partialEval_mul_of_coeff_mem_B W hL1 ((mem_coeffSubringSeries _ _ _).mp huB) ((mem_coeffSubringSeries _ _ _).mp hvB) j hz, huv, pointEval_monomial W _ j hz]
  have hw : PT_ev W vl j z - 1 = S'.C.h (PT_ev W (vl - 1) j z) := by
    rw [← (pointEval_a_and_pointEval_h W hL3 X'.pl.2.1 _ j hz).2, hh, doubleSeries_eval_sub W _ _ j hz, partialEval_one W j hz]
  have hvl : ∀ j' (i : ℤ), i < -(G0 : ℤ) → S'.C.co (PT_ev W vl j z) j' i = 0 := by
    intro j' i hi
    have e1 : PT_ev W vl j z = 1 + S'.C.h (PT_ev W (vl - 1) j z) := by rw [← hw]; ring
    rw [e1, map_add, Pi.add_apply, Pi.add_apply, co_one_apply_eq_ite, if_neg (by omega), zero_add]
    have hp : ((j', (-i - 1).toNat) : PolarIndex r') ∉ S'.D.Γ := fun h => by
      have := hG _ h
      have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -i - 1 by omega)
      simp only at *; omega
    have h2 := (coeff_h_eq_zero_and_po_eq_zero S'.C (PT_ev W (vl - 1) j z)).2 _ hp
    simp only [po] at h2
    have e : (-(((-i - 1).toNat : ℕ) + 1 : ℤ)) = i := by
      have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -i - 1 by omega)
      omega
    rwa [e] at h2
  have key : X'.ex s * mo S'.C (fun _ => (n : ℤ)) * mo S'.C ν =
      (X'.ex s * PT_ev W u j z * mo S'.C (fun _ => (n : ℤ))) * PT_ev W vl j z := by
    rw [← hprod]; ring
  rw [poleBounded_iff_mem_A_and_coeff_eq_zero]
  refine ⟨hA, fun j' n' => ?_⟩
  have hzero : ∀ i : ℤ, i < -(G0 : ℤ) →
      S'.C.co ((X'.ex s * PT_ev W u j z * mo S'.C (fun _ => (n : ℤ))) * PT_ev W vl j z) j' i = 0 := by
    intro i hi
    refine (S'.C.mu _ _ j' i).unique ?_
    convert hasSum_zero with kk
    by_cases hk : kk < 0
    · rw [coeff_neg_eq_zero_of_mem_B S'.C _ hB j' kk hk, zero_mul]
    · rw [hvl j' (i - kk) (by omega), mul_zero]
  have := hzero (-((n' + q + 1 : ℕ) : ℤ) + n + ν j') (by have := hq j'; push_cast; omega)
  rw [← key, coeff_mul_monomial_eq_coeff_sub, coeff_mul_monomial_eq_coeff_sub] at this
  convert this using 2
  ring

end G
end PadicSections.G.LocalCurveModels.Q
