import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.MonomialCoefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem ev_const_mul_eq_mul_ev {r : ℕ} {K : Type} [NormedCommRing K] {l : ℕ} [Fact l.Prime] (L : Lr r ℂ_[l] K) (s : ℂ_[l]) (x : K) (j : Fin (r + 1)) (z : ℂ_[l]) :
    L.ev (L.c s * x) j z = s * L.ev x j z := by
  simp only [Lr.ev, coeff_const_mul_section, mul_assoc]
  exact tsum_mul_left

theorem mem_A_iff_coeff_sub_eq_zero {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K) (x : K) :
    x ∈ C.A ↔ ∀ j m, C.co (x - C.a x) j m = 0 := by
  rw [(C.toCe.sp x).2.2.2.1]
  constructor
  · intro h j m; rw [h, sub_self, map_zero]; rfl
  · intro h
    have : x - C.a x = 0 := laurent_ext_coeff C.toLr (fun j m => by rw [h j m, map_zero]; rfl)
    exact (sub_eq_zero.mp this).symm

theorem coeff_mul_monomial_eq_coeff_sub {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
    (x : K) (ν : Fin (r + 1) → ℤ) (j : Fin (r + 1)) (i : ℤ) : C.co (x * mo C ν) j i = C.co x j (i - ν j) := by
  have h := C.mu x (mo C ν) j i
  refine h.unique ?_
  convert hasSum_single (i - ν j) (fun k hk => ?_) using 1
  · rw [coeff_monomial_eq_ite]; simp
  · rw [coeff_monomial_eq_ite]
    have : i - k ≠ ν j := fun h' => hk (by omega)
    simp [this]

theorem coeff_neg_eq_zero_of_mem_B {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
    (x : K) (hx : x ∈ C.B) (j : Fin (r + 1)) (i : ℤ) (hi : i < 0) : C.co x j i = 0 := by
  have h := congrFun ((C.ft x).2.1.mp hx) (j, (-i - 1).toNat)
  simp only [po, Pi.zero_apply] at h
  have e : (-(((-i - 1).toNat : ℕ) + 1 : ℤ)) = i := by
    have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -i - 1 by omega)
    omega
  rwa [e] at h

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S')

theorem pointEval_a_and_pointEval_h (hL3 : L3) (hι' : S'.C.ι = (IntegerSubring₃ k).subtype) (x : W.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    PT_ev W (W.C.a x) j z = S'.C.a (PT_ev W x j z) ∧ PT_ev W (W.C.h x) j z = S'.C.h (PT_ev W x j z) := by
  refine (hL3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C).2.2.2 ℂ_[l] S'.K S'.C (DiscEvalAddHom S.C.toLr j hz) (fun x => PT_ev W x j z)
    (discEvalAddHom_cont S.C.toLr j hz) (fun c s => ?_) (fun x j' i => co_partialEval W x j hz j' i) x
  rw [W.ok.1, hι', discEvalAddHom_apply, discEvalAddHom_apply, RingHom.comp_apply]
  exact ev_const_mul_eq_mul_ev S.C.toLr _ s j z

theorem doubleSeries_eval_sub (x y : W.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : PT_ev W (x - y) j z = PT_ev W x j z - PT_ev W y j z := by
  have := partialEval_add W (x - y) y j hz
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

theorem pointEval_monomial (ν : Fin (r' + 1) → ℤ) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : PT_ev W (mo W.C ν) j z = mo S'.C ν := by
  refine laurent_ext_coeff S'.C.toLr fun j' i => ?_
  rw [co_partialEval W _ j hz, coeff_monomial_eq_ite, coeff_monomial_eq_ite]
  split_ifs
  · rw [← map_one S.C.c, laurentEval_const]
  · exact map_zero (DiscEvalAddHom S.C.toLr j hz)

theorem monomial_mem_coeffSubring (ν : Fin (r' + 1) → ℤ) : mo W.C ν ∈ CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 := by
  rw [mem_coeffSubringSeries]; intro j i; rw [coeff_monomial_eq_ite]
  split_ifs
  · exact S.C.B.one_mem
  · exact S.C.B.zero_mem
end D
end PadicSections.G.LocalCurveModels.Q
