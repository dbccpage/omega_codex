import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.OfExactDivision
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.DiscPlacesInjective
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory

section O
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem coeff_mul_eq_zero_of_lt_add {x y : K} {j : Fin (r + 1)} {a b : ℤ} (hx : ∀ i < a, L.co x j i = 0)
    (hy : ∀ i < b, L.co y j i = 0) : ∀ n < a + b, L.co (x * y) j n = 0 := by
  intro n hn
  have h := L.mu x y j n
  have h0 : (fun i => L.co x j i * L.co y j (n - i)) = fun _ => 0 := by
    funext i
    by_cases hi : i < a
    · rw [hx i hi, zero_mul]
    · rw [hy (n - i) (by omega), mul_zero]
  rw [h0] at h
  exact h.unique hasSum_zero

theorem coeff_one_eq_zero_of_neg (j : Fin (r + 1)) : ∀ n < (0 : ℤ), L.co 1 j n = 0 := by
  intro n hn
  rw [← map_one L.c, L.cs, if_neg (by omega)]

theorem coeff_pow_eq_zero_of_lt_mul {x : K} {j : Fin (r + 1)} {a : ℤ} (hx : ∀ i < a, L.co x j i = 0) :
    ∀ N : ℕ, ∀ n < (N : ℤ) * a, L.co (x ^ N) j n = 0 := by
  intro N
  induction N with
  | zero => intro n hn; rw [pow_zero]; exact coeff_one_eq_zero_of_neg L j n (by simpa using hn)
  | succ N ih =>
    intro n hn
    rw [pow_succ]
    exact coeff_mul_eq_zero_of_lt_add L ih hx n (by push_cast at hn; linarith)

theorem coeff_prod_eq_zero_of_lt_sum {ι : Type} [DecidableEq ι] (f : ι → K) (j : Fin (r + 1)) (o : ι → ℤ)
    (hf : ∀ i, ∀ n < o i, L.co (f i) j n = 0) (s : Finset ι) :
    ∀ n < ∑ i ∈ s, o i, L.co (∏ i ∈ s, f i) j n = 0 := by
  induction s using Finset.induction_on with
  | empty => intro n hn; rw [Finset.prod_empty]; exact coeff_one_eq_zero_of_neg L j n (by simpa using hn)
  | insert a s ha ih =>
    intro n hn
    rw [Finset.prod_insert ha]
    rw [Finset.sum_insert ha] at hn
    exact coeff_mul_eq_zero_of_lt_add L (hf a) ih n hn

end O

section V
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem co_eq_zero_of_neg {x : K} (hx : x ∈ C.B) (j : Fin (r + 1)) : ∀ i < (0 : ℤ), C.co x j i = 0 := by
  intro i hi
  have h := congrFun ((C.ft x).2.1.1 hx) (j, (-i - 1).toNat)
  simp only [po, Pi.zero_apply] at h
  have e2 : -((((-i - 1).toNat : ℕ) : ℤ) + 1) = i := by omega
  rwa [e2] at h

theorem mem_of_coeff_neg_eq_zero {x : K} (hx : ∀ j, ∀ i < (0 : ℤ), C.co x j i = 0) : x ∈ C.B := by
  rw [(C.ft x).2.1]
  funext p
  simp only [po, Pi.zero_apply]
  exact hx p.1 _ (by omega)

theorem expansion_parameter_mem (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) : X.ex (X.ta j) ∈ C.B := by
  refine mem_of_coeff_neg_eq_zero fun j' => ?_
  rw [← ((X.xp.2.2 (X.ta j)).2.2.2 j').2.1]
  intro P hP
  obtain ⟨c, hc1, -⟩ := hP (X.ta j) (by rw [DeL.chart_disc_point_eq_inv X j']; exact (X.pl.2.2.2.2 j).2.1)
  have h1 : X.ta j - algebraMap Ω F c.1 ∈ P.1 := (P.1.valuation_le_one_iff _).1 (le_of_lt hc1)
  simpa using P.1.add_mem _ _ h1 (P.2.1 c.1)

end V

section W
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}

theorem co_prod_pow_eq_zero_of_lt (X : ModelInDiscsAtInfinity M τ C) (N : ℕ) (j : Fin (r + 1)) :
    ∀ n < (N : ℤ), C.co (∏ j', X.ex (X.ta j') ^ N) j n = 0 := by
  have h := coeff_prod_eq_zero_of_lt_sum C.toLr (fun j' => X.ex (X.ta j') ^ N) j (fun j' => if j' = j then (N : ℤ) else 0) ?_ Finset.univ
  · intro n hn
    have e : ∑ j' : Fin (r + 1), (if j' = j then (N : ℤ) else 0) = N := by simp
    exact h n (by rw [e]; exact hn)
  · intro j' n hn
    by_cases hj : j' = j
    · subst hj
      rw [if_pos rfl] at hn
      refine coeff_pow_eq_zero_of_lt_mul C.toLr (a := 1) ?_ N n (by simpa using hn)
      intro i hi
      rw [(X.pl.2.2.2.2 j').2.2.2, Pi.single_apply, if_neg (by omega)]
    · rw [if_neg hj] at hn
      exact coeff_pow_eq_zero_of_lt_mul C.toLr (a := 0) (co_eq_zero_of_neg (expansion_parameter_mem X j') j) N n (by simpa using hn)

theorem gapPart_mul_prod_parameter_pow_mem (X : ModelInDiscsAtInfinity M τ C) (w : K) :
    C.h w * ∏ j', X.ex (X.ta j') ^ ((D.Γ.sup fun p => p.2) + 1) ∈ C.B := by
  set N := (D.Γ.sup fun p => p.2) + 1 with hN
  refine mem_of_coeff_neg_eq_zero fun j n hn => ?_
  have h := C.mu (C.h w) (∏ j', X.ex (X.ta j') ^ N) j n
  have hco := coeff_h_eq_zero_and_po_eq_zero C w
  have h0 : (fun i => C.co (C.h w) j i * C.co (∏ j', X.ex (X.ta j') ^ N) j (n - i)) = fun _ => 0 := by
    funext i
    by_cases hi : 0 ≤ i
    · rw [hco.1 j i hi, zero_mul]
    · by_cases hg : (j, (-i - 1).toNat) ∈ D.Γ
      · have hle : (-i - 1).toNat ≤ D.Γ.sup fun p => p.2 := Finset.le_sup (f := fun p : PolarIndex r => p.2) hg
        rw [co_prod_pow_eq_zero_of_lt X N j (n - i) (by rw [hN]; push_cast; omega), mul_zero]
      · have h2 := hco.2 _ hg
        simp only [po] at h2
        have e2 : -((((-i - 1).toNat : ℕ) : ℤ) + 1) = i := by omega
        rw [e2] at h2
        rw [h2, zero_mul]
  rw [h0] at h
  exact h.unique hasSum_zero

end W
end PadicSections.G.LocalCurveModels.Q
