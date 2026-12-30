import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalSupport.EigenvalueSplitting
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
theorem itg_eq_mul_itg_of_eq_mul (N : B.HDiv ka K) (d : ℤ) (c : Om) {f f' : Fam ka K k → Om} (h : ∀ g, IsAdelicFamily g → f g = c * f' g) :
    DegreeClassIntegral N d f = c * DegreeClassIntegral N d f' := by
  unfold DegreeClassIntegral
  rw [mul_finsum]
  refine finsum_congr fun x => ?_
  rw [finsum_eq_if, finsum_eq_if]
  split_ifs with hx
  · rw [h _ hx.1, mul_div_assoc]
  · rw [mul_zero]
theorem sum_range_add_nat_of_periodic {p : ℤ → Om} {e : ℕ} (h : ∀ d : ℤ, p (d + e) = p d) (m : ℕ) :
    ∑ d ∈ Finset.range e, p ((d : ℤ) + m) = ∑ d ∈ Finset.range e, p d := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := Finset.sum_range_succ (fun d : ℕ => p ((d : ℤ) + m)) e
    rw [Finset.sum_range_succ', add_comm (e : ℤ), h, ih] at a
    simp only [Nat.cast_zero, zero_add, add_left_inj] at a
    rw [← a]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    push_cast
    ring
theorem cuspForm_lemma_of_twist : CuspFormTwistsAndAdjoints → CuspFormOrthogonalUnlessDual := by
  intro tw ka K Om _ _ _ _ gen K0 om ψ k fr sq N e φ φ' V A A' hsq c0 au hN eA eA' pe hs
  have nz : ∃ g, IsAdelicFamily g ∧ φ g * φ' g ≠ 0 := by
    by_contra hn
    refine hs (Finset.sum_eq_zero fun d _ => ?_)
    rw [itg_eq_mul_itg_of_eq_mul N d 0 (f' := φ) fun g hg => ?_, zero_mul]
    rw [zero_mul]
    by_contra h
    exact hn ⟨g, hg, h⟩
  obtain ⟨g, hg, h0⟩ := nz
  have au0 : IsLeftRightInvariantOfLevel ⊤ N φ := ⟨c0.1, fun g hg γ _ h hh => by
    have : IsAdelicFamily (g * h) := hg.subset fun W hW hW' => hW ((Kx k W).mul_mem hW' (hh W).1)
    rw [mul_assoc, c0.2.1 _ this, c0.2.2.1 g h hg hh]⟩
  have t1 := tw ka K Om gen K0 om ψ k fr sq N φ φ V A hsq au0 hN eA
  have t2 := tw ka K Om gen K0 om ψ k fr sq N φ' φ V A' hsq au hN eA'
  have z' := (t2.2.1 A' ⟨g, hg, right_ne_zero_of_mul h0⟩ eA').2
  obtain ⟨t, ht⟩ := exists_units_isUnif fr V
  have key : ∀ n, sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC A n = sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC (A'.map (·⁻¹)) n := by
    intro n
    refine mul_right_cancel₀ hs ?_
    conv_rhs => rw [← sum_range_add_nat_of_periodic (p := fun d => DegreeClassIntegral N d (φ * φ')) pe.2.2 (n * V.deg)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.cast_mul, ← ((t2.2.2.1 t ht).2 n d c0 z').2]
    refine (itg_eq_mul_itg_of_eq_mul N d _ fun g hg => ?_).symm
    have := eA.2 n t ht g hg
    simp only [Pi.mul_apply, IntegralCosetSum]
    rw [this, mul_assoc]
  have eB : EigAt sq φ V (A'.map (·⁻¹)) := ⟨by rw [Multiset.card_map, eA'.1], fun n t ht g hg => by rw [← key, eA.2 n t ht g hg]⟩
  rw [← (t1.2.1 _ ⟨g, hg, left_ne_zero_of_mul h0⟩ eB).1]
  simp
end PadicSections.G.FunctionFieldLanglands.B2
