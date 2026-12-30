import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.MinimalIdempotentFamily

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open IdempotentCornerMaps

section
variable {Sg : Type} {M : ℕ → Type} [∀ κ, Monoid (M κ)]
  {ph : ∀ κ, List Sg → M κ} {Sl : Set Sg} {e : ∀ κ, M κ}

theorem idempotent_mul_eq_of_corner_level (hG : IsMinimalIdempotentFamily ph Sl e) {κ : ℕ} {y : M κ} (hy : e κ * y * e κ = y) :
    e κ * y = y := by
  conv_lhs => rw [← hy]
  rw [← mul_assoc, ← mul_assoc, hG.2.2.1 κ, hy]

theorem mul_idempotent_eq_of_corner_level (hG : IsMinimalIdempotentFamily ph Sl e) {κ : ℕ} {y : M κ} (hy : e κ * y * e κ = y) :
    y * e κ = y := by
  conv_lhs => rw [← hy]
  rw [mul_assoc, hG.2.2.1 κ, hy]

theorem idempotent_mul_pow_succ_mul_idempotent (hG : IsMinimalIdempotentFamily ph Sl e) {κ : ℕ} {y : M κ} (hy : e κ * y * e κ = y) :
    ∀ n : ℕ, e κ * y ^ (n + 1) * e κ = y ^ (n + 1) := by
  intro n
  have h1 : e κ * y ^ (n + 1) = y ^ (n + 1) := by
    rw [pow_succ', ← mul_assoc, idempotent_mul_eq_of_corner_level hG hy]
  rw [h1, pow_succ, mul_assoc, mul_idempotent_eq_of_corner_level hG hy]

theorem corner_inverse_unique₂ (hG : IsMinimalIdempotentFamily ph Sl e) {κ : ℕ} {x y y' : M κ}
    (hy : e κ * y * e κ = y ∧ y * x = e κ ∧ x * y = e κ)
    (hy' : e κ * y' * e κ = y' ∧ y' * x = e κ ∧ x * y' = e κ) : y = y' := by
  calc y = y * e κ := (mul_idempotent_eq_of_corner_level hG hy.1).symm
    _ = y * (x * y') := by rw [hy'.2.2]
    _ = (y * x) * y' := (mul_assoc _ _ _).symm
    _ = y' := by rw [hy.2.1, idempotent_mul_eq_of_corner_level hG hy'.1]

variable [∀ κ, Finite (M κ)]

theorem eventually_pow_factorial_eq_minimalIdempotent (hG : IsMinimalIdempotentFamily ph Sl e) (g : ∀ κ, M κ) (hS : FFa ph Sl g)
    (hg : ∀ κ, e κ * g κ * e κ = g κ) :
    ∀ κ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → g κ ^ (Nat.factorial N) = e κ := by
  obtain ⟨f, hf, hfi, hfN⟩ := (FinitePowFactorialPeriod.idempotent_periodic_powers Sg M ph hG.1 Sl).2.2.2 g hS
  have hfe : f = e := by
    refine hG.2.2.2 f hf hfi (fun κ => ?_)
    obtain ⟨N₀, hN⟩ := hfN κ
    rw [hN N₀ le_rfl]
    have hpos := Nat.factorial_pos N₀
    obtain ⟨n, hn⟩ : ∃ n, Nat.factorial N₀ = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hn]
    exact idempotent_mul_pow_succ_mul_idempotent hG (hg κ) n
  intro κ
  obtain ⟨N₀, hN⟩ := hfN κ
  exact ⟨N₀, fun N h => by rw [← hN N h, hfe]⟩

def CornerInverse (e : ∀ κ, M κ) (κ : ℕ) (x : M κ) : M κ := by
  classical
  exact if h : ∃ y : M κ, e κ * y * e κ = y ∧ y * x = e κ ∧ x * y = e κ then h.choose else 1

theorem cornerInverse_eq (hG : IsMinimalIdempotentFamily ph Sl e) {κ : ℕ} {x : M κ} (hx : e κ * x * e κ = x)
    (N : ℕ) (h2 : 2 ≤ N) (hN : x ^ (Nat.factorial N) = e κ) :
    (e κ * CornerInverse e κ x * e κ = CornerInverse e κ x ∧ CornerInverse e κ x * x = e κ ∧
      x * CornerInverse e κ x = e κ) ∧ CornerInverse e κ x = x ^ (Nat.factorial N - 1) := by
  have hF : 2 ≤ Nat.factorial N := le_trans h2 (Nat.self_le_factorial N)
  have hs : Nat.factorial N - 1 = (Nat.factorial N - 2) + 1 := by omega
  have hy0 : e κ * x ^ (Nat.factorial N - 1) * e κ = x ^ (Nat.factorial N - 1) ∧
      x ^ (Nat.factorial N - 1) * x = e κ ∧ x * x ^ (Nat.factorial N - 1) = e κ := by
    refine ⟨by rw [hs]; exact idempotent_mul_pow_succ_mul_idempotent hG hx _, ?_, ?_⟩
    · rw [← pow_succ, show Nat.factorial N - 1 + 1 = Nat.factorial N by omega, hN]
    · rw [← pow_succ', show Nat.factorial N - 1 + 1 = Nat.factorial N by omega, hN]
  have hex : ∃ y : M κ, e κ * y * e κ = y ∧ y * x = e κ ∧ x * y = e κ := ⟨_, hy0⟩
  have hspec : e κ * CornerInverse e κ x * e κ = CornerInverse e κ x ∧
      CornerInverse e κ x * x = e κ ∧ x * CornerInverse e κ x = e κ := by
    unfold CornerInverse
    rw [dif_pos hex]
    exact hex.choose_spec
  exact ⟨hspec, corner_inverse_unique₂ hG hspec hy0⟩

theorem cornerInverse_spec (hG : IsMinimalIdempotentFamily ph Sl e) (g : ∀ κ, M κ) (hS : FFa ph Sl g)
    (hg : ∀ κ, e κ * g κ * e κ = g κ) (κ : ℕ) :
    e κ * CornerInverse e κ (g κ) * e κ = CornerInverse e κ (g κ) ∧
      CornerInverse e κ (g κ) * g κ = e κ ∧ g κ * CornerInverse e κ (g κ) = e κ := by
  obtain ⟨N₀, hN⟩ := eventually_pow_factorial_eq_minimalIdempotent hG g hS hg κ
  exact (cornerInverse_eq hG (hg κ) (max N₀ 2) (le_max_right _ _) (hN _ (le_max_left _ _))).1

theorem wordClosure_cornerInverse (hG : IsMinimalIdempotentFamily ph Sl e) (g : ∀ κ, M κ) (hS : FFa ph Sl g)
    (hg : ∀ κ, e κ * g κ * e κ = g κ) : FFa ph Sl (fun κ => CornerInverse e κ (g κ)) := by
  intro κ₀
  choose N₀ hN₀ using eventually_pow_factorial_eq_minimalIdempotent hG g hS hg
  set N := 2 + ∑ κ ∈ Finset.range (κ₀ + 1), N₀ κ with hNdef
  have hle : ∀ κ ≤ κ₀, N₀ κ ≤ N := by
    intro κ hκ
    have := Finset.single_le_sum (f := N₀) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega : κ < κ₀ + 1))
    omega
  have hF : 2 ≤ Nat.factorial N := le_trans (by omega) (Nat.self_le_factorial N)
  obtain ⟨u, hu, hSu, hE⟩ := FinitePowFactorialPeriod.FFa_pow_succ ph Sl hG.1 g hS (Nat.factorial N - 2) κ₀
  refine ⟨u, hu, hSu, fun κ hκ => ?_⟩
  have hE' : g κ ^ (Nat.factorial N - 2 + 1) = ph κ u := hE κ hκ
  show CornerInverse e κ (g κ) = ph κ u
  rw [(cornerInverse_eq hG (hg κ) N (by omega) (hN₀ κ N (hle κ hκ))).2, ← hE']
  congr 1
  omega

@[ext]
structure CornerGroup (ph : ∀ κ, List Sg → M κ) (Sl : Set Sg) (e : ∀ κ, M κ) where
  val : CornerMonoid ph Sl e
  ff : FFa ph Sl val.val

instance cornerGroup_group [hG : Fact (IsMinimalIdempotentFamily ph Sl e)] : Group (CornerGroup ph Sl e) where
  mul a b := ⟨a.val * b.val, FinitePowFactorialPeriod.FFa_mul_of_FFa ph Sl hG.out.1 _ _ a.ff b.ff⟩
  one := ⟨1, hG.out.2.1⟩
  inv a := ⟨⟨fun κ => CornerInverse e κ (a.val.val κ),
    wordClosure_mono ph (Set.subset_univ _) _ (wordClosure_cornerInverse hG.out _ a.ff a.val.und),
    fun κ => (cornerInverse_spec hG.out _ a.ff a.val.und κ).1⟩,
    wordClosure_cornerInverse hG.out _ a.ff a.val.und⟩
  mul_assoc a b c := CornerGroup.ext (mul_assoc _ _ _)
  one_mul a := CornerGroup.ext (one_mul _)
  mul_one a := CornerGroup.ext (mul_one _)
  inv_mul_cancel a := CornerGroup.ext (CornerMonoid.ext (funext fun κ =>
    (cornerInverse_spec hG.out _ a.ff a.val.und κ).2.1))

theorem cornerGroup_mul_val [Fact (IsMinimalIdempotentFamily ph Sl e)] (a b : CornerGroup ph Sl e) :
    (a * b).val = a.val * b.val := rfl

theorem cornerGroup_one_val [Fact (IsMinimalIdempotentFamily ph Sl e)] :
    (1 : CornerGroup ph Sl e).val = 1 := rfl

theorem cornerGroup_inv_val [Fact (IsMinimalIdempotentFamily ph Sl e)] (a : CornerGroup ph Sl e) (κ : ℕ) :
    (a⁻¹).val.val κ = CornerInverse e κ (a.val.val κ) := rfl

def CornerGroupInclusion [Fact (IsMinimalIdempotentFamily ph Sl e)] : CornerGroup ph Sl e →* CornerMonoid ph Sl e where
  toFun a := a.val
  map_one' := rfl
  map_mul' _ _ := rfl

end

end Hzk
end G
end PadicSections
