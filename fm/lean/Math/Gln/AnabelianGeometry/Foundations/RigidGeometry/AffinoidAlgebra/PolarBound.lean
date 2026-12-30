import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.QuotientOnDisc
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.RiemannRochPolarBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section X
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]
  {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C)

theorem co_ex_polynomial_on_disc (j : Fin (r + 1)) (ω : ℕ → Ω) (d : ℕ) (n : ℤ) :
    C.co (X.ex (∑ i ∈ Finset.range d, algebraMap Ω F (ω i) * X.ta j ^ i)) j n =
      ∑ i ∈ Finset.range d, if (i : ℤ) = n then b.j (ω i) else 0 := by
  rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, X.xp.1 (ω i), co_const_mul C.toLr]
  have h1 := Q.PoleBoundCriterion.coeff_mul_expansion_discParameter_pow X j 1 i n
  rw [one_mul, laurent_co_one] at h1
  rw [h1]
  by_cases h : (i : ℤ) = n
  · rw [if_pos (by omega), if_pos h, mul_one]
  · rw [if_neg (by omega), if_neg h, mul_zero]

theorem const_mem_B (s : ℂ_[l]) : C.c s ∈ C.B :=
  Q.mem_of_coeff_neg_eq_zero fun j i hi => by rw [C.cs, if_neg (by omega)]

theorem exists_regular_mk_co_eq_polynomial (P : Polynomial ℂ_[l]) (hP : ∀ i, ∃ ω : Ω, b.j ω = P.coeff i) (j : Fin (r + 1)) :
    ∃ g : F, X.ex g ∈ C.B ∧ (∀ n : ℤ, n < 0 → C.co (X.ex g) j n = 0) ∧
      PowerSeries.mk (fun n : ℕ => C.co (X.ex g) j n) = (P : PowerSeries ℂ_[l]) := by
  choose ω hω using hP
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), algebraMap Ω F (ω i) * X.ta j ^ i, ?_, ?_, ?_⟩
  · rw [map_sum]
    refine C.B.sum_mem fun i _ => ?_
    rw [map_mul, map_pow]
    refine C.B.mul_mem ?_ (C.B.pow_mem (Q.expansion_parameter_mem X j) _)
    rw [X.xp.1]; exact const_mem_B _
  · intro n hn
    rw [co_ex_polynomial_on_disc]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  · ext m
    rw [PowerSeries.coeff_mk, co_ex_polynomial_on_disc, Polynomial.coeff_coe]
    simp only [Nat.cast_inj, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · exact hω m
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
end X

theorem exists_mul_polar_bound_of_ne_zero : ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (r : ℕ) (D : PolarGapData r (IntegerSubring₃ k)) (K : Type) [NormedCommRing K] τ (C : PolarGapLaurentChart D ℂ_[l] K) (X : ModelInDiscsAtInfinity M τ C) (w : F), w ≠ 0 →
    ∃ h : F, h ≠ 0 ∧ X.ex h ∈ C.A ∧ X.ex (h * w) ∈ C.A ∧ ∃ N : ℕ, (∀ j n, n < -(N : ℤ) → C.co (X.ex h) j n = 0) ∧
      ∀ j n, n < -(N : ℤ) → C.co (X.ex (h * w)) j n = 0 := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X w hw
  have : IsAlgClosed Ω := b.ok.1.1
  have hF : IsFunField Ω F := M.ff.1
  obtain ⟨-, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨g, hg, -⟩ := riemannRoch_exists_section_basePointFree (K := Ω) hF
  obtain ⟨Ew, hEw⟩ := hdiv w hw
  set D0 : HDiv Ω F := ∑ j, Finsupp.single (X.Q j 0) (1 : ℤ) with hD0
  set En : HDiv Ω F := Finsupp.mapRange (fun n : ℤ => min n 0) (by simp) Ew with hEn
  have hEn0 : ∀ P, En P ≤ 0 := fun P => by simp [hEn]
  have hEn1 : ∀ P, En P ≤ Ew P := fun P => by simp [hEn]
  set N : ℕ := g + (-En.deg).toNat with hN
  have hdegD0 : D0.deg = ((r + 1 : ℕ) : ℤ) := by
    change degHom Ω F D0 = _
    rw [hD0, map_sum]
    change ∑ j : Fin (r + 1), HDiv.deg (Finsupp.single (X.Q j 0) (1 : ℤ)) = _
    simp [divisor_deg_single₃, hdeg1]
  have hdeg : (g : ℤ) ≤ (En + N • D0).deg := by
    rw [divisor_deg_add₄]
    change (g : ℤ) ≤ En.deg + degHom Ω F (N • D0)
    rw [map_nsmul]
    change (g : ℤ) ≤ En.deg + N • D0.deg
    rw [hdegD0, nsmul_eq_mul]
    have h1 : (N : ℤ) ≤ (N : ℤ) * ((r + 1 : ℕ) : ℤ) := by
      have : (1 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by omega
      nlinarith
    have h2 : (g : ℤ) ≤ En.deg + N := by rw [hN]; push_cast; omega
    linarith
  obtain ⟨h, Eh, ⟨hh0, hEh⟩, hge⟩ := hg (En + N • D0) hdeg
  rw [Finsupp.le_def] at hge
  have hle : 0 ≤ Eh + N • D0 := by
    rw [Finsupp.le_def]
    intro P
    have := hge P
    rw [Finsupp.add_apply, Finsupp.add_apply] at this
    rw [Finsupp.add_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith [hEn0 P]
  have h1 := (Q.PoleBoundCriterion.mem_A_and_mul_monomial_mem_B_iff X N ⟨hh0, hEh⟩).2 hle
  have hEhw : IsDivOf Ω F (h * w) (Eh + Ew) := fun V t ht => by
    rw [map_mul, hEh V t ht, hEw V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]
  have hle2 : 0 ≤ (Eh + Ew) + N • D0 := by
    rw [Finsupp.le_def]
    intro P
    have := hge P
    rw [Finsupp.add_apply, Finsupp.add_apply] at this
    rw [Finsupp.add_apply, Finsupp.add_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith [hEn1 P]
  have h2 := (Q.PoleBoundCriterion.mem_A_and_mul_monomial_mem_B_iff X N ⟨mul_ne_zero hh0 hw, hEhw⟩).2 hle2
  exact ⟨h, hh0, h1.1, h2.1, N, fun j n hn => (Q.PoleBoundCriterion.mul_monomial_mem_B_iff (X.ex h) N).1 h1.2 j n hn,
    fun j n hn => (Q.PoleBoundCriterion.mul_monomial_mem_B_iff (X.ex (h * w)) N).1 h2.2 j n hn⟩
end PadicSections.G.LocalCurveModels
