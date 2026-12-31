import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.NonconstantHasPlace

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open B

section
variable {k L : Type} [Field k] [Finite k] [Field L] [Algebra k L] (hL : IsFunField k L)

open Classical in
def UniformizerOfValuationSubring (v : ValuationSubring L) : L :=
  if hv : v ≠ ⊤ then Classical.choose (exists_valuation_eq_zpow₃ hL v hv) else 1

theorem uniformizerOfValuationSubring_spec (v : ValuationSubring L) (hv : v ≠ ⊤) :
    v.valuation (UniformizerOfValuationSubring hL v) < 1 ∧ v.valuation (UniformizerOfValuationSubring hL v) ≠ 0 ∧
      ∀ c : L, c ≠ 0 → ∃ m : ℤ, v.valuation c = (v.valuation (UniformizerOfValuationSubring hL v)) ^ m := by
  unfold UniformizerOfValuationSubring; rw [dif_pos hv]; exact Classical.choose_spec (exists_valuation_eq_zpow₃ hL v hv)

open Classical in
def OrderAtValuationSubring (v : ValuationSubring L) (c : L) : ℤ :=
  if h : v ≠ ⊤ ∧ c ≠ 0 then Classical.choose ((uniformizerOfValuationSubring_spec hL v h.1).2.2 c h.2) else 0

theorem orderAtValuationSubring_spec (v : ValuationSubring L) (hv : v ≠ ⊤) (c : L) (hc : c ≠ 0) :
    v.valuation c = (v.valuation (UniformizerOfValuationSubring hL v)) ^ (OrderAtValuationSubring hL v c) := by
  unfold OrderAtValuationSubring; rw [dif_pos ⟨hv, hc⟩]
  exact Classical.choose_spec ((uniformizerOfValuationSubring_spec hL v hv).2.2 c hc)

theorem valuation_placeUniformizer_zpow_inj (v : ValuationSubring L) (hv : v ≠ ⊤) (m m' : ℤ)
    (h : (v.valuation (UniformizerOfValuationSubring hL v)) ^ m = (v.valuation (UniformizerOfValuationSubring hL v)) ^ m') : m = m' := by
  obtain ⟨h1, h0, -⟩ := uniformizerOfValuationSubring_spec hL v hv
  exact (zpow_right_inj₀ (zero_lt_iff.2 h0) (ne_of_lt h1)).1 h

theorem orderAtValuationSubring_mul (v : ValuationSubring L) (hv : v ≠ ⊤) (a b : L) (ha : a ≠ 0) (hb : b ≠ 0) :
    OrderAtValuationSubring hL v (a * b) = OrderAtValuationSubring hL v a + OrderAtValuationSubring hL v b := by
  apply valuation_placeUniformizer_zpow_inj hL v hv
  have h0 := (uniformizerOfValuationSubring_spec hL v hv).2.1
  rw [← orderAtValuationSubring_spec hL v hv _ (mul_ne_zero ha hb), zpow_add₀ h0, ← orderAtValuationSubring_spec hL v hv _ ha,
    ← orderAtValuationSubring_spec hL v hv _ hb, map_mul]

theorem orderAtValuationSubring_pow (v : ValuationSubring L) (hv : v ≠ ⊤) (a : L) (ha : a ≠ 0) (n : ℕ) :
    OrderAtValuationSubring hL v (a ^ n) = n * OrderAtValuationSubring hL v a := by
  apply valuation_placeUniformizer_zpow_inj hL v hv
  rw [← orderAtValuationSubring_spec hL v hv _ (pow_ne_zero _ ha), map_pow, orderAtValuationSubring_spec hL v hv a ha,
    ← zpow_natCast, ← zpow_mul, mul_comm]

theorem orderAtValuationSubring_prod {ι : Type} [Fintype ι] (v : ValuationSubring L) (hv : v ≠ ⊤) (f : ι → L)
    (hf : ∀ i, f i ≠ 0) (x : ι → ℕ) :
    OrderAtValuationSubring hL v (∏ i, f i ^ x i) = ∑ i, (x i : ℤ) * OrderAtValuationSubring hL v (f i) := by
  classical
  have key : ∀ s : Finset ι, OrderAtValuationSubring hL v (∏ i ∈ s, f i ^ x i) = ∑ i ∈ s, (x i : ℤ) * OrderAtValuationSubring hL v (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      apply valuation_placeUniformizer_zpow_inj hL v hv
      rw [← orderAtValuationSubring_spec hL v hv _ one_ne_zero, map_one, zpow_zero]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, orderAtValuationSubring_mul hL v hv _ _ (pow_ne_zero _ (hf a))
        (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hf i)), ih, orderAtValuationSubring_pow hL v hv _ (hf a)]
  exact key Finset.univ

theorem orderAtValuationSubring_one (v : ValuationSubring L) (hv : v ≠ ⊤) (c : L) (hc : c ≠ 0)
    (h : v.valuation c ≠ 1) : OrderAtValuationSubring hL v c ≠ 0 := by
  intro h0
  rw [orderAtValuationSubring_spec hL v hv c hc, h0, zpow_zero] at h
  exact h rfl

end

end Hzk
end G
end PadicSections
