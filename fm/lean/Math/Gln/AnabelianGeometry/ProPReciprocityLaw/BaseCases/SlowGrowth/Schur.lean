import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.SlowGrowth.Steps
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.RingsAndSystems

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
open Matrix Complex MumfordTateTateForms MumfordTateTateForms.LG Comparison

namespace Schur

theorem sum_trace_smul {V J : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype J] [DecidableEq J] {A B : J → Module.End ℂ V} {c : ℂ} (hc : c ≠ 0)
    (hJ : Fintype.card J = Module.finrank ℂ V * Module.finrank ℂ V)
    (h : ∀ i j, LinearMap.trace ℂ V (B i * A j) = if i = j then c else 0) (T : Module.End ℂ V) :
    ∑ i, LinearMap.trace ℂ V (B i * T) • A i = c • T := by
  have key (a : J → ℂ) (i : J) : LinearMap.trace ℂ V (B i * ∑ j, a j • A j) = c * a i := by
    simp [Finset.mul_sum, h, mul_comm]
  have hA : LinearIndependent ℂ A := Fintype.linearIndependent_iff.2 fun a ha i => by
    simpa [ha, hc] using key a i
  have hT : T ∈ Submodule.span ℂ (Set.range A) := by
    rw [hA.span_eq_top_of_card_eq_finrank' (hJ.trans (Module.finrank_linearMap ℂ ℂ V V).symm)]
    trivial
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hT
  simp only [key, Finset.smul_sum, mul_smul]

variable {K₀ : IntermediateField ℚ ℂ} {n g l d : ℕ} {Φ : Raw K₀ n g} {y : Fin n → ℂ}

variable (Φ y d) in
def operator (m : Fin (g + g) → ℤ) : Module.End ℂ ((Fin g → ℂ) → ℂ) where
  toFun := heisenberg Φ y d (rq (4 * d) m)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem operator_apply (m : Fin (g + g) → ℤ) (s : (Fin g → ℂ) → ℂ) :
    operator d Φ y m s = heisenberg Φ y d (rq (4 * d) m) s := rfl

theorem rationalVector_neg (N : ℕ) (m : Fin n → ℤ) : rq N (-m) = -rq N m :=
  funext fun i => by simp [rq, neg_div]

theorem operator_neg_operator (m : Fin (g + g) → ℤ) (s : (Fin g → ℂ) → ℂ) :
    operator d Φ y (-m) (operator d Φ y m s) = s := by
  ext u
  simp only [operator_apply, heisenberg, rationalVector_neg, mulVec_neg, add_neg_cancel_left]
  rw [← mul_assoc, ← mul_pow, ← exp_add]
  convert (by simp : exp 0 ^ d * s u = s u) using 4
  simp only [dotProduct_add, dotProduct_smul, neg_dotProduct, dotProduct_neg, smul_eq_mul]
  ring

theorem operator_comm (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) (hd : d ≠ 0) (m k : Fin (g + g) → ℤ)
    (s : (Fin g → ℂ) → ℂ) : operator d Φ y m (operator d Φ y k s) =
      exp (2 * Real.pi * I / (16 * d : ℕ)) ^ (k ⬝ᵥ Φ.E *ᵥ m) •
        operator d Φ y k (operator d Φ y m s) := by
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := hΦ.klein y hy
  have legendre := Θ.leg (rq (4 * d) k) (rq (4 * d) m)
  rw [hE, hP, hη] at legendre
  have pairing : d * IntMatrixBilinearForm Φ.E (rq (4 * d) k) (rq (4 * d) m) = (k ⬝ᵥ Φ.E *ᵥ m : ℤ) / (16 * d : ℕ) := by
    simp only [IntMatrixBilinearForm, rq, dotProduct, mulVec, Finset.mul_sum, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
    ring
  ext u
  simp only [operator_apply, heisenberg, Pi.smul_apply, smul_eq_mul, ← exp_nat_mul, ← exp_int_mul,
    ← mul_assoc, ← exp_add]
  congr 2
  · simp only [dotProduct_add]
    linear_combination d * legendre + 2 * Real.pi * I * pairing
  · exact add_left_comm _ _ _

theorem mem_th_iff (hd : d ≠ 0) {s : (Fin g → ℂ) → ℂ} :
    s ∈ LevelRing.Th Φ y d ↔ Differentiable ℂ s ∧ ∀ m, operator d Φ y ((16 * d) • m) s = s := by
  refine and_congr_right fun _ => forall_congr' fun m => ?_
  have h4 : rq (4 * d) ((16 * d) • m) = zc (4 • m) := funext fun i => by
    simp only [rq, zc, Pi.smul_apply]
    push_cast [nsmul_eq_mul]
    field_simp
    ring
  have h2 : (1 / 2 : ℂ) • zc (4 • m) = zc (2 • m) := funext fun i => by
    simp only [zc, Pi.smul_apply]
    push_cast [nsmul_eq_mul, smul_eq_mul]
    ring
  rw [funext_iff]
  refine forall_congr' fun v => ?_
  rw [operator_apply, heisenberg, h4, ← mulVec_smul, h2, ← exp_nat_mul, mul_neg, exp_neg,
    inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _), add_comm v, add_comm v]

variable (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) (hd : d ≠ 0)
include hΦ hy hd

theorem operator_mem (m : Fin (g + g) → ℤ) {s : (Fin g → ℂ) → ℂ} (hs : s ∈ LevelRing.Th Φ y d) :
    operator d Φ y m s ∈ LevelRing.Th Φ y d := by
  obtain ⟨hs, fixed⟩ := (mem_th_iff hd).1 hs
  refine (mem_th_iff hd).2 ⟨?_, fun k => ?_⟩
  · rw [operator_apply]
    unfold heisenberg dotProduct
    fun_prop
  · rw [operator_comm hΦ hy hd, fixed,
      ((isPrimitiveRoot_exp (16 * d) (by omega)).zpow_eq_one_iff_dvd _).2, one_smul]
    rw [mulVec_smul, dotProduct_smul, nsmul_eq_mul]
    exact dvd_mul_right _ _

def action (m : Fin (g + g) → ℤ) : Module.End ℂ (Submodule.span ℂ (LevelRing.Th Φ y d)) :=
  (operator d Φ y m).restrict fun _ hs =>
    (Submodule.span_le (p := (Submodule.span ℂ (LevelRing.Th Φ y d)).comap (operator d Φ y m))).2
      (fun _ h => Submodule.subset_span (operator_mem hΦ hy hd m h)) hs

theorem action_neg_mul (m : Fin (g + g) → ℤ) : action hΦ hy hd (-m) * action hΦ hy hd m = 1 :=
  LinearMap.ext fun s => Subtype.ext (operator_neg_operator m s.1)

theorem trace_eq_zero {m m' : Fin (g + g) → ℤ} {a : Fin (g + g)}
    (ha : ¬((16 * d : ℕ) : ℤ) ∣ m' a - m a) :
    LinearMap.trace ℂ _ (action hΦ hy hd (-m) * action hΦ hy hd m') = 0 := by
  obtain ⟨Θ, -, hE, -⟩ := hΦ.klein y hy
  obtain ⟨E', hE'⟩ := (hE ▸ Θ.unit).exists_left_inv
  have dual (m : Fin (g + g) → ℤ) : E' a ⬝ᵥ Φ.E *ᵥ m = m a := by
    change (E' *ᵥ Φ.E *ᵥ m) a = _
    rw [mulVec_mulVec, hE', one_mulVec]
  set ζ := exp (2 * Real.pi * I / (16 * d : ℕ))
  have comm (m : Fin (g + g) → ℤ) : action hΦ hy hd m * action hΦ hy hd (E' a) =
      ζ ^ m a • (action hΦ hy hd (E' a) * action hΦ hy hd m) :=
    LinearMap.ext fun s => Subtype.ext (dual m ▸ operator_comm hΦ hy hd m (E' a) s.1)
  have conj : action hΦ hy hd (-E' a) *
      (action hΦ hy hd (-m) * action hΦ hy hd m' * action hΦ hy hd (E' a)) =
      ζ ^ (m' a - m a) • (action hΦ hy hd (-m) * action hΦ hy hd m') := by
    rw [mul_assoc, comm, mul_smul_comm, ← mul_assoc, comm, smul_mul_assoc, smul_smul,
      mul_smul_comm, ← mul_assoc, ← mul_assoc, action_neg_mul, one_mul, ← zpow_add₀ (exp_ne_zero _)]
    rfl
  have inv := action_neg_mul hΦ hy hd (-E' a)
  rw [neg_neg] at inv
  have h := congrArg (LinearMap.trace ℂ _) conj
  rw [LinearMap.trace_mul_comm, mul_assoc, inv, mul_one, map_smul, smul_eq_mul] at h
  exact eq_zero_of_mul_eq_self_left
    (mt ((isPrimitiveRoot_exp (16 * d) (by omega)).zpow_eq_one_iff_dvd _).1 ha) h.symm

end Schur

open Schur in
theorem schurRelation (p : ℕ) [Fact p.Prime] : SchurRelation p := by
  intro K₀ n g Φ ι r y Z G d hd s hs s' hs' u v
  obtain ⟨l, hl, hΦ⟩ := G.fam
  have := Fact.mk hl
  have hy := G.integral.mem
  have dim := PeriodBoundSiegelFamilies.dim K₀ n g Φ Z 0 l G.std hΦ y hy d hd
  have : FiniteDimensional ℂ (Submodule.span ℂ (LevelRing.Th Φ y d)) :=
    Module.finite_of_finrank_pos (by rw [dim]; positivity)
  have orthogonal (m m' : Fin (g + g) → Fin (16 * d)) :
      LinearMap.trace ℂ _ (action hΦ hy hd (-LevelRing.iz m) * action hΦ hy hd (LevelRing.iz m')) =
        if m = m' then (16 * d : ℂ) ^ g else 0 := by
    split_ifs with h
    · simp [h, action_neg_mul, dim]
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 h
      exact trace_eq_zero hΦ hy hd (a := a) fun k =>
        ha (Fin.ext ((Nat.modEq_of_dvd k).eq_of_lt_of_lt (m a).2 (m' a).2))
  let value (v : Fin g → ℂ) : Submodule.span ℂ (LevelRing.Th Φ y d) →ₗ[ℂ] ℂ :=
    LinearMap.proj v ∘ₗ Submodule.subtype _
  have rankOne (B : Module.End ℂ (Submodule.span ℂ (LevelRing.Th Φ y d))) (x) :
      LinearMap.trace ℂ _ (B * (value v).smulRight x) = value v (B x) := by
    have h : B * (value v).smulRight x = (value v).smulRight (B x) :=
      LinearMap.ext fun w => B.map_smul (value v w) x
    rw [h, LinearMap.trace_smulRight]
  have h := sum_trace_smul (by simp [hd]) (by simp [dim, pow_add]) orthogonal
    ((value v).smulRight ⟨s', Submodule.subset_span hs'⟩)
  replace h := congrArg (value u) (LinearMap.congr_fun h ⟨s, Submodule.subset_span hs⟩)
  simp only [rankOne, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, map_sum,
    map_smul, smul_eq_mul] at h
  rw [mul_comm (s' u)]
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h
  rw [mul_comm, ← Schur.rationalVector_neg]
  rfl

end MainClauses.AnabelianReciprocity.ProP.Seeds.Slow
