import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.DualTraceFormula.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem trunc_cancel {k : Type} [Field k] (n : ℕ) (f g u : PowerSeries k)
    (hu : PowerSeries.constantCoeff u ≠ 0)
    (h : PowerSeries.trunc n (f * u) = PowerSeries.trunc n (g * u)) :
    PowerSeries.trunc n f = PowerSeries.trunc n g := by
  have e : ∀ x : PowerSeries k,
      PowerSeries.trunc n x = PowerSeries.trunc n (((PowerSeries.trunc n (x * u) : Polynomial k) : PowerSeries k) * u⁻¹) := by
    intro x
    rw [PowerSeries.trunc_trunc_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one]
  rw [e f, e g, h]

theorem constantCoeff_one_sub_C_mul_X_pow_ne_zero {k : Type} [Field k] (c : k) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.constantCoeff (1 - PowerSeries.C c * PowerSeries.X ^ n : PowerSeries k) ≠ 0 := by
  have : n ≠ 0 := by omega
  simp [this]

theorem orb_nonneg {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (P : HPlace k F) (n : ℕ) (V : HPlace k F) : 0 ≤ grdOrb s P n V := by
  classical
  unfold grdOrb
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun j _ => by
    rw [Finsupp.single_apply]; split_ifs <;> omega

theorem one_le_grdOrb_self {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (P : HPlace k F) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ grdOrb s P n P := by
  classical
  unfold grdOrb
  rw [Finsupp.finsetSum_apply]
  have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.2 (by omega)
  have := Finset.single_le_sum (f := fun j => Finsupp.single ((HPlace.push s)^[j] P) (1 : ℤ) P)
    (fun j _ => by
      change 0 ≤ Finsupp.single ((HPlace.push s)^[j] P) (1 : ℤ) P
      rw [Finsupp.single_apply]; split_ifs <;> omega) h0
  simpa using this

def shortPeriodPlaces {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (S : HDiv k F)
    (M : ℕ) : Set (HPlace k F) :=
  {P | S P = 0 ∧ ∃ r, 1 ≤ r ∧ r ≤ M ∧ (HPlace.push s)^[r] P = P}

theorem finite_shortPeriodPlaces {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F)
    (hfix : ∀ r : ℕ, 1 ≤ r → {P : HPlace k F | (HPlace.push s)^[r] P = P}.Finite)
    (S : HDiv k F) (M : ℕ) : (shortPeriodPlaces s S M).Finite := by
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.Icc 1 M).finite_toSet
    fun r hr => hfix r (Finset.mem_Icc.1 hr).1) ?_
  rintro P ⟨_, r, h1, h2, h3⟩
  exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨h1, h2⟩)) h3

theorem trunc_det_eq_trunc_zeta_key (hO : AddOrbitPreservesAdmissible) (hZO : ZetaAddOrbit)
    (hZT : ZetaTrivialOfNoFixedPlace) (hDO : DeterminantAddOrbit) (hT : DeterminantTrivialOfNoFixedPlace)
    (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)) (hset : DualTraceFormulaSetting k F p a s C) (H : F) (M : ℕ) :
    ∀ N : ℕ, ∀ S D : HDiv k F, CartierTraceAdmissible p a s S D H → 0 < D.deg →
      (shortPeriodPlaces s S M).ncard = N →
      PowerSeries.trunc (M + 1) (grdDet2 C D (grdFr s (p ^ a) H)) =
        PowerSeries.trunc (M + 1) (grdZeta s S H) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S D hadm hdeg hN
  by_cases hE : ∀ P : HPlace k F, S P = 0 → ∀ r, 1 ≤ r → r ≤ M → (HPlace.push s)^[r] P ≠ P
  · rw [hT k F p a s C hset S D H hadm hdeg M hE, hZT k F p a s C hset S D H hadm M hE]
  push_neg at hE
  obtain ⟨P, hSP, r, hr1, hrM, hrP⟩ := hE
  have ex : ∃ r, 1 ≤ r ∧ (HPlace.push s)^[r] P = P := ⟨r, hr1, hrP⟩
  classical
  set n := Nat.find ex with hn
  have hspec := Nat.find_spec ex
  have horb : GrdIsOrb s S P n :=
    ⟨hspec.1, hspec.2, fun j hj hjn heq => Nat.find_min ex hjn ⟨hj, heq⟩, hSP⟩
  obtain ⟨hadm', hdeg'⟩ := hO k F p a s C hset S D H hadm P n horb
  have hSnn : ∀ V, 0 ≤ S V := fun V => by rcases hadm.1 V with h | h <;> omega
  have hsub : shortPeriodPlaces s (S + grdOrb s P n) M ⊆ shortPeriodPlaces s S M := by
    rintro V ⟨hV, rest⟩
    refine ⟨?_, rest⟩
    have h1 := orb_nonneg s P n V
    have h2 := hSnn V
    rw [Finsupp.add_apply] at hV
    omega
  have hPnot : P ∉ shortPeriodPlaces s (S + grdOrb s P n) M := by
    rintro ⟨hV, _⟩
    have h1 := one_le_grdOrb_self s P n hspec.1
    rw [Finsupp.add_apply, hSP] at hV
    omega
  have hPin : P ∈ shortPeriodPlaces s S M := ⟨hSP, r, hr1, hrM, hrP⟩
  have hlt : (shortPeriodPlaces s (S + grdOrb s P n) M).ncard < N := by
    rw [← hN]
    exact Set.ncard_lt_ncard ⟨hsub, fun h => hPnot (h hPin)⟩
      (finite_shortPeriodPlaces s hset.2.2.2.2.2.1 S M)
  have hdeg2 : 0 < (D + grdOrb s P n).deg := by rw [hdeg']; omega
  have h := ih _ hlt (S + grdOrb s P n) (D + grdOrb s P n) hadm' hdeg2 rfl
  rw [hDO k F p a s C hset S D H hadm hdeg P n horb,
    ← hZO k F p a s C hset S D H hadm P n horb] at h
  exact trunc_cancel _ _ _ _ (constantCoeff_one_sub_C_mul_X_pow_ne_zero _ n hspec.1) h

end G
end PadicSections
