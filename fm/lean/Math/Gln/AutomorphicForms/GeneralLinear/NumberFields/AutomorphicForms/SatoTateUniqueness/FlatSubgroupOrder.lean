import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.PerfectGroupsFactor

open Subgroup Matrix
open ModelCorollaries.Statement (Rep)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Unique.Image
open FactorP

theorem split {e : ℕ} (h : 0 < e) : ∃ e₁ e₂, e = e₁ * e₂ ∧ (∀ l : ℕ, l.Prime → l ∣ e₁ → ¬l ^ 2 ∣ e) ∧ ∀ l : ℕ, l.Prime → l ∣ e₂ → l ^ 2 ∣ e := by
  have k (P : ℕ → Prop) [DecidablePred P] (l : ℕ) (p : l.Prime) (d : l ∣ ∏ q ∈ e.primeFactors with P q, q ^ e.factorization q) : P l := by
    obtain ⟨q, m, d⟩ := (p.prime.dvd_finsetProd_iff _).1 d
    rw [Finset.mem_filter] at m
    exact (Nat.prime_dvd_prime_iff_eq p (Nat.prime_of_mem_primeFactors m.1)).1 (p.dvd_of_dvd_pow d) ▸ m.2
  refine ⟨_, _, ?_, k _, k _⟩
  rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_factorization_pow_eq_self h.ne').symm

theorem re_le {d : ℕ} (U : unitaryGroup (Fin d) ℂ) (c : Circle) : ((c⁻¹ : Circle) * U.1.trace).re ≤ d ∧ (((c⁻¹ : Circle) * U.1.trace).re = d → U.1 = (c : ℂ) • 1) := by
  let V : unitaryGroup (Fin d) ℂ := ⟨((c⁻¹ : Circle) : ℂ) • U.1, mem_unitaryGroup_iff.2 (by
    rw [star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 U.2, Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul])⟩
  rw [show (c⁻¹ : Circle) * U.1.trace = V.1.trace from (trace_smul ((c⁻¹ : Circle) : ℂ) U.1).symm]
  have n : ‖V.1.trace‖ ≤ d := (norm_sum_le _ _).trans (by simpa using Finset.sum_le_card_nsmul Finset.univ _ 1 fun i _ => entry_norm_bound_of_unitary V.2 i i)
  refine ⟨(Complex.re_le_norm _).trans n, fun h => ?_⟩
  have : V = 1 := eq_one_of_trace V (Complex.ext (by simpa using h) (by
    simpa using Complex.abs_re_eq_norm.1 (le_antisymm (Complex.abs_re_le_norm _) (n.trans (h.ge.trans (le_abs_self _))))))
  have : ((c⁻¹ : Circle) : ℂ) • U.1 = 1 := congrArg Subtype.val this
  rw [← this, smul_smul]; simp

theorem s_order (h1 : St_char) (h45 : St_centre) (h72 : St_square) : St_order := fun e e0 => by
  obtain ⟨e₁, e₂, ee, p₁, p₂⟩ := split e0
  refine ⟨e₁, e₂, ee, Nat.coprime_of_dvd fun l p a b => p₁ l p a (p₂ l p b), p₂, fun G χ ⟨τ, t⟩ => ?_⟩
  have one (a) : χ a ^ e = 1 := by
    let D := detMonoidHom.comp (mats τ)
    have : D ⟨a, a.2.2⟩ = 1 := (pf h45 D.ker (isClosed_singleton.preimage (continuous_mats τ).matrix_det) fun x y => by
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, mul_right_comm (D x), ← map_mul, ← map_mul, ← map_mul]; simp).ge (mem_top _)
    have : (τ ⟨a, a.2.2⟩).1.det = 1 := this
    rw [t a _ rfl] at this
    exact Subtype.ext (by simpa using this)
  refine ⟨MonoidHom.ext one, fun a m => orderOf_dvd_iff_pow_eq_one.1 ((Nat.coprime_of_dvd fun l p d k => p₁ l p k ?_).dvd_of_dvd_mul_left (ee ▸ orderOf_dvd_of_pow_eq_one (one a)))⟩
  have o := orderOf_pow_orderOf_div (ne_zero_of_dvd_ne_zero e0.ne' (orderOf_dvd_of_pow_eq_one (one a))) d
  rw [← map_pow] at o
  replace m : (a ^ (orderOf (χ a) / l)).1 ∈ CentralIsogenyKernel G := pow_mem m _
  generalize a ^ (orderOf (χ a) / l) = z at o m
  have r : IsPrimitiveRoot (χ z : ℂ) l := (o ▸ IsPrimitiveRoot.orderOf (χ z)).map_of_injective (f := Circle.coeHom) Subtype.val_injective
  have all (f : DerivedCompactGroup G → ℂ) (c : IsUnitaryRepCharacter f) : ∃ n : ℕ, f 1 = n ∧ (((χ z)⁻¹ : Circle) * f ⟨z, z.2.2⟩).re ≤ n ∧ ((((χ z)⁻¹ : Circle) * f ⟨z, z.2.2⟩).re = n → l ^ 2 ∣ n) := by
    replace c := ((h1 (DerivedCompactGroup G)).1 f).1 c
    induction c using AddSubmonoid.closure_induction with
    | mem _ h =>
      obtain ⟨n, σ, i, rfl⟩ := h
      exact ⟨n, tr_one σ, (re_le _ _).1, fun h => h72 G n l σ ⟨z, z.2.2⟩ _ i m ((re_le _ _).2 h) p r⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨n, a, a', a''⟩ := a
      obtain ⟨k, b, b', b''⟩ := b
      refine ⟨n + k, by simp [a, b], ?_⟩
      rw [Pi.add_apply, mul_add, Complex.add_re, Nat.cast_add]
      exact ⟨add_le_add a' b', fun h => dvd_add (a'' (by linarith)) (b'' (by linarith))⟩
  obtain ⟨n, a, -, b⟩ := all _ (isCh_tr_rep τ)
  obtain rfl : e = n := Nat.cast_injective ((tr_one τ).symm.trans a)
  exact b (by rw [tr, t z _ rfl]; simp)

end GeneralLinearForms.Unique.Image
