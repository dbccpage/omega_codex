import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.LiftReduction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace IntegralClosureSubalgebra
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
lemma mem_integralOverChart_of_mem_closure {u y : F} (h : y ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) : y ∈ IntegralOverChart b u :=
  isIntegral_algebraMap (R := Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) (A := F) (x := ⟨y, h⟩)
abbrev I (b : ConstantFieldWithResidueMap l Ω κ) (u : F) := integralClosure (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) F
lemma mem_It_iff_mem_I {u a : F} : a ∈ IntegralOverChart b u ↔ a ∈ I b u := Iff.rfl
lemma mem_u (u : F) : u ∈ IntegralOverChart b u := mem_integralOverChart_of_mem_closure (Subring.subset_closure (Set.mem_insert _ _))
lemma mem_c (u : F) (c : b.O) : algebraMap Ω F c.1 ∈ IntegralOverChart b u :=
  mem_integralOverChart_of_mem_closure (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c.1, c.2, rfl⟩))
lemma mem_eval (u : F) (q : Polynomial b.O) : q.eval₂ (ArtinSchreierPicard.up b.O) u ∈ IntegralOverChart b u := by
  rw [mem_It_iff_mem_I, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Subalgebra.sum_mem _ (fun k _ => Subalgebra.mul_mem _ (mem_c u (q.coeff k)) (Subalgebra.pow_mem _ (mem_u u) k))
lemma mem_rev {v : F} (hv : v ≠ 0) (q : Polynomial b.O) (n : ℕ) (hq : q.natDegree < n) :
    v⁻¹ ^ n * q.eval₂ (ArtinSchreierPicard.up b.O) v ∈ IntegralOverChart b v⁻¹ := by
  rw [Polynomial.eval₂_eq_sum_range' _ hq, Finset.mul_sum, mem_It_iff_mem_I]
  refine Subalgebra.sum_mem _ (fun k hk => ?_)
  have hk' : k ≤ n := le_of_lt (Finset.mem_range.1 hk)
  have e : v⁻¹ ^ n * (ArtinSchreierPicard.up b.O (q.coeff k) * v ^ k) = ArtinSchreierPicard.up b.O (q.coeff k) * v⁻¹ ^ (n - k) := by
    rw [show n = (n - k) + k from (Nat.sub_add_cancel hk').symm, pow_add]
    rw [Nat.add_sub_cancel]
    have : v⁻¹ ^ k * v ^ k = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hv)]
    calc v⁻¹ ^ (n - k) * v⁻¹ ^ k * (ArtinSchreierPicard.up b.O (q.coeff k) * v ^ k)
        = ArtinSchreierPicard.up b.O (q.coeff k) * v⁻¹ ^ (n - k) * (v⁻¹ ^ k * v ^ k) := by ring
      _ = _ := by rw [this, mul_one]
  rw [e]
  exact Subalgebra.mul_mem _ (mem_c _ _) (Subalgebra.pow_mem _ (mem_u _) _)
variable {M : GaussModel b F}
lemma red_of {i : Fin M.n} {a : F} (h : a ∈ M.V i) : M.red i a = M.R i ⟨a, h⟩ := by
  unfold GaussModel.red; rw [dif_pos h]
lemma red_mul {i : Fin M.n} {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) : M.red i (a * c) = M.red i a * M.red i c := by
  rw [red_of (mul_mem ha hc), red_of ha, red_of hc, ← map_mul]; rfl
lemma red_sub {i : Fin M.n} {a c : F} (ha : a ∈ M.V i) (hc : c ∈ M.V i) : M.red i (a - c) = M.red i a - M.red i c := by
  rw [red_of (sub_mem ha hc), red_of ha, red_of hc, ← map_sub]; rfl
lemma red_one (i : Fin M.n) : M.red i 1 = 1 := by
  rw [red_of (one_mem _), ← map_one (M.R i)]; rfl
lemma red_pow {i : Fin M.n} {a : F} (ha : a ∈ M.V i) (k : ℕ) : M.red i (a ^ k) = M.red i a ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact red_one i
  | succ k ih => rw [pow_succ, red_mul (pow_mem ha k) ha, ih, pow_succ]
lemma gs (M : GaussModel b F) (i : Fin M.n) : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
lemma alg_mem (i : Fin M.n) (c : b.O) : algebraMap Ω F c.1 ∈ M.V i := ((gs M i).1 c.1).2 c.2
lemma t_val (i : Fin M.n) : (M.V i).valuation M.t = 1 := by
  have h := (gs M i).2 0 b.O.zero_mem
  rwa [map_zero, sub_zero] at h
lemma t_mem (i : Fin M.n) : M.t ∈ M.V i := (ValuationSubring.valuation_le_one_iff _ _).1 (le_of_eq (t_val i))
lemma u_mem (i : Fin M.n) : M.t⁻¹ ∈ M.V i :=
  (ValuationSubring.valuation_le_one_iff _ _).1 (le_of_eq (by rw [map_inv₀, t_val i, inv_one]))
lemma t_ne (M : GaussModel b F) : M.t ≠ 0 := fun h => M.ff.2.1 (by rw [h]; exact isAlgebraic_zero)
end IntegralClosureSubalgebra
end PadicSections.G.LocalCurveModels
