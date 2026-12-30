import Gln.AnabelianGeometry.PadicSection.Excision.Cartan
import Gln.AnabelianGeometry.PadicSection.Excision.Circle

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p}

namespace Patching
variable {n : ℕ} [NeZero n] {ζ a b : X.Ω} {i j : ZMod n} (x : BerkovichPoint X) (hζ : IsPrimitiveRoot ζ n)

theorem sub_lt_trans {c : X.Ω} (h : x (a - b) < 1) (h' : x (b - c) < 1) : x (a - c) < 1 := by
  simpa using (x.map_add_le _ _).trans_lt (max_lt h h')

include hζ

theorem valuation_root : x.ring.valuation ζ = 1 :=
  (pow_eq_one_iff_left (NeZero.ne n)).1 (by rw [← map_pow, hζ.pow_eq_one, map_one])

theorem valuation_eq_one (h : x (a - ζ ^ i.val) < 1) : x.ring.valuation a = 1 := by
  have unit : x.ring.valuation (ζ ^ i.val) = 1 := by simp [valuation_root x hζ]
  exact (Valuation.map_eq_of_sub_lt _ (unit ▸ x.valuation_lt_one_iff.2 h)).trans unit

theorem reduction_unique (hn : ¬ p ∣ n) (hi : x (a - ζ ^ i.val) < 1) (hj : x (a - ζ ^ j.val) < 1) :
    i = j := by
  refine ZMod.val_injective n (hζ.pow_inj i.val_lt j.val_lt
    (eq_of_pow_eq_of_valuation_lt x.isPadic_ring hn (by simp [pow_right_comm _ _ n, hζ.pow_eq_one]) ?_))
  rw [map_pow, valuation_root x hζ, one_pow, x.valuation_lt_one_iff]
  exact sub_lt_trans x (x.map_sub_comm .. ▸ hi) hj

theorem reduction_mul (hi : x (a - ζ ^ i.val) < 1) (hj : x (b - ζ ^ j.val) < 1) :
    x (a * b - ζ ^ (i + j).val) < 1 := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add]
  refine sub_lt_trans x (b := a * ζ ^ j.val) ?_ ?_
  · simpa [← x.valuation_lt_one_iff, ← mul_sub, valuation_eq_one x hζ hi] using hj
  · simpa [← x.valuation_lt_one_iff, ← sub_mul, valuation_root x hζ] using hi

theorem pow_sub_one_lt_iff : x (a ^ n - 1) < 1 ↔ ∃ i : ZMod n, x (a - ζ ^ i.val) < 1 := by
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => ?_⟩
  · have prod : a ^ n - 1 = ∏ i ∈ Finset.range n, (a - ζ ^ i) := by
      simpa [Polynomial.eval_prod] using
        congrArg (Polynomial.eval a) (X_pow_sub_C_eq_prod hζ (NeZero.pos n) (one_pow n))
    simp only [← x.valuation_lt_one_iff, prod, map_prod] at h ⊢
    contrapose! h
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul) le_rfl fun i hi =>
      ZMod.val_cast_of_lt (Finset.mem_range.1 hi) ▸ h i
  · have pow (k : ℕ) : x (a ^ k - ζ ^ (k • i).val) < 1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, succ_nsmul]; exact reduction_mul x hζ ih hi
    simpa using pow n

theorem exists_continuousOn_reduction (hn : ¬ p ∣ n) {S : Set (BerkovichPoint X)}
    (h : ∀ x ∈ S, x (a ^ n - 1) < 1) :
    ∃ α : BerkovichPoint X → ZMod n, ContinuousOn α S ∧ ∀ x ∈ S, x (a - ζ ^ (α x).val) < 1 := by
  choose! α hα using fun x hx => (pow_sub_one_lt_iff x hζ).1 (h x hx)
  refine ⟨α, fun x hx => tendsto_nhds_of_eventually_eq (eventually_nhdsWithin_iff.2 ?_), hα⟩
  filter_upwards [((BerkovichPoint.continuous_apply _).tendsto x).eventually_lt_const (hα x hx)] with y h hy
  exact reduction_unique y hζ hn (hα y hy) h

end Patching

open Patching in
variable (X) in
theorem hasPatching_zmod {n : ℕ} (hn : ¬ p ∣ n) : HasPatching (BerkovichPoint X) (ZMod n) := by
  have : NeZero n := ⟨fun h => hn (h ▸ dvd_zero p)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω n
  refine hasPatching_of_cuts fun x y hxy => ?_
  obtain ⟨t, hx, hy⟩ := Circle.exists_separating hxy
  obtain ⟨r, hr, hx, hy⟩ := Circle.exists_irrational_between p (hx.trans_lt hy)
  refine ⟨{z | z t ≤ r}, {z | r ≤ z t}, isClosed_Iic.preimage (BerkovichPoint.continuous_apply t),
    isClosed_Ici.preimage (BerkovichPoint.continuous_apply t), hy.not_ge, hx.not_ge,
    Set.eq_univ_of_forall fun z => le_total (z t) r, fun K hK closed φ hφ => ?_⟩
  obtain ⟨ρ, hρ⟩ := Circle.exists_reduction_eq hr t (c := fun i : ZMod n => ζ ^ i.val)
    (fun z _ => pow_mem (z.ring.mem_of_valuation_le_one _ (valuation_root z hζ).le) _) closed hφ
  obtain ⟨a, b, h⟩ := exists_factorisation hr hn t ρ fun z hz =>
    (pow_sub_one_lt_iff z hζ).2 ((hρ z hz).imp fun _ h => h.1)
  obtain ⟨α, hα, ha⟩ := exists_continuousOn_reduction hζ hn (S := {z | z t ≤ r}) fun z => (h z).1
  obtain ⟨β, hβ, hb⟩ := exists_continuousOn_reduction hζ hn (S := {z | r ≤ z t}) fun z => (h z).2.1
  refine ⟨α, β, hα, hβ, fun z hz => ?_⟩
  have circle : z t = r := le_antisymm (hK hz).1 (hK hz).2
  obtain ⟨i, hi, e⟩ := hρ z circle
  rw [e hz]
  exact reduction_unique z hζ hn (ha z circle.le)
    (sub_lt_trans z ((h z).2.2 circle) (reduction_mul z hζ hi (hb z circle.ge)))

variable (X) in
theorem hasPatching_padic {l : ℕ} [Fact l.Prime] (hl : l ≠ p) : HasPatching (BerkovichPoint X) ℚ_[l] :=
  (hasPatching_zmod X fun h => hl ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h).symm).padic

end MainClauses.AnabelianReciprocity.PadicSection.Excision
