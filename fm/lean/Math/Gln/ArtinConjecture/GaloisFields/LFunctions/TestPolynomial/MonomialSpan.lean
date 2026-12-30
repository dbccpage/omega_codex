import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomial
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open ArtinGalois.AW ArtinGalois.AW.Places

section alg
variable {B : Places} {R : Type} [CommRing R] [Algebra ℂ R]

def finsuppMonomial (x : B.P → R) (ν : B.P →₀ ℕ) : R := ν.prod fun p k => x p ^ k

def LowerMonomialSpan (x : B.P → R) (μ : B.P →₀ ℕ) : Submodule ℂ R :=
  Submodule.span ℂ {f | ∃ ν ≤ μ, f = finsuppMonomial x ν}

theorem finsuppMonomial_add (x : B.P → R) (a b : B.P →₀ ℕ) : finsuppMonomial x (a + b) = finsuppMonomial x a * finsuppMonomial x b := by
  unfold finsuppMonomial
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem one_mem_monomialSpan (x : B.P → R) (μ : B.P →₀ ℕ) : (1 : R) ∈ LowerMonomialSpan x μ :=
  Submodule.subset_span ⟨0, zero_le, by simp [finsuppMonomial]⟩

theorem monomialSpan_mul_le (x : B.P → R) (a b : B.P →₀ ℕ) : LowerMonomialSpan x a * LowerMonomialSpan x b ≤ LowerMonomialSpan x (a + b) := by
  unfold LowerMonomialSpan
  rw [Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro f ⟨f1, ⟨ν1, h1, rfl⟩, f2, ⟨ν2, h2, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨ν1 + ν2, add_le_add h1 h2, (finsuppMonomial_add x ν1 ν2).symm⟩

theorem coeffL_mem (x : B.P → R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (lin x - (1 / 2 : ℂ) • quad : MvPowerSeries B.P R) ∈ LowerMonomialSpan x μ := by
  have h1 : (lin x : MvPowerSeries B.P R) μ ∈ LowerMonomialSpan x μ := by
    show (∑ p ∈ μ.support, if μ = Finsupp.single p 1 then x p else 0) ∈ LowerMonomialSpan x μ
    refine Submodule.sum_mem _ fun p _ => ?_
    split_ifs with h
    · exact Submodule.subset_span ⟨μ, le_rfl, by subst h; simp [finsuppMonomial]⟩
    · exact zero_mem _
  have h2 : (quad : MvPowerSeries B.P R) μ ∈ LowerMonomialSpan x μ := by
    show (∑ p ∈ μ.support, if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then (1 : R) else 0) ∈ LowerMonomialSpan x μ
    refine Submodule.sum_mem _ fun p _ => ?_
    split_ifs
    · exact one_mem_monomialSpan x μ
    · exact zero_mem _
  show (lin x : MvPowerSeries B.P R) μ - (1 / 2 : ℂ) • (quad : MvPowerSeries B.P R) μ ∈ LowerMonomialSpan x μ
  exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)

theorem coeff_pow_mem (x : B.P → R) (L : MvPowerSeries B.P R) (hL : ∀ μ, MvPowerSeries.coeff μ L ∈ LowerMonomialSpan x μ) :
    ∀ (k : ℕ) (μ : B.P →₀ ℕ), MvPowerSeries.coeff μ (L ^ k) ∈ LowerMonomialSpan x μ
  | 0, μ => by
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs
    · exact one_mem_monomialSpan x μ
    · exact zero_mem _
  | k + 1, μ => by
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    have e : q.1 + q.2 = μ := by simpa using hq
    rw [← e]
    exact monomialSpan_mul_le x _ _ (Submodule.mul_mem_mul (coeff_pow_mem x L hL k q.1) (hL q.2))

theorem coeff_quadraticExpSeries_mem₂ (x : B.P → R) (μ : B.P →₀ ℕ) : MvPowerSeries.coeff μ (QuadraticExpSeries x) ∈ LowerMonomialSpan x μ := by
  show (∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) •
    MvPowerSeries.coeff μ ((lin x - (1 / 2 : ℂ) • quad : MvPowerSeries B.P R) ^ k)) ∈ LowerMonomialSpan x μ
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (coeff_pow_mem x _ (coeffL_mem x) k μ)
end alg

theorem len_mono {B : Places} (hq : ∀ p : B.P, 1 ≤ nm p) {ν μ : B.P →₀ ℕ} (h : ν ≤ μ) : len ν ≤ len μ := by
  obtain ⟨δ, rfl⟩ : ∃ δ, μ = ν + δ := ⟨μ - ν, (add_tsub_cancel_of_le h).symm⟩
  unfold len
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Nat.le_mul_of_pos_right _ ?_
  unfold Finsupp.prod
  exact Finset.prod_pos fun p _ => pow_pos (hq p) _

theorem monomialSpan_le_LenK {Bs : Base} (W : TowerWithFamilies Bs) (i : W.Fam) (hq : ∀ p : Bs.P, 1 ≤ nm p) (μ : Bs.P →₀ ℕ)
    (hS : ∀ p ∈ μ.support, pl p ∉ W.S) (l : ℝ) (hl : (len μ : ℝ) ≤ l) :
    LowerMonomialSpan (fun p => fun g => W.x i p g) μ ≤ W.LenK i l := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨ν, hν, rfl⟩
  refine Submodule.subset_span ⟨ν, fun p hp => hS p (Finsupp.support_mono hν hp),
    le_trans (by exact_mod_cast len_mono hq hν) hl, ?_⟩
  funext g
  simp [finsuppMonomial, mono, Finsupp.prod, Finset.prod_apply]

end ArtinGaloisProofs.a12_s12
