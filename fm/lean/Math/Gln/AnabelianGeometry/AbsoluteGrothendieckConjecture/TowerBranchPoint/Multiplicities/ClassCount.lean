import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CuspClasses.LatticeFibres
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.Counting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex

namespace AbsoluteGrothendieck.W82.Mu
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem mu_cnt (hC : ClassesOfPoint p) {X : Ctx p} {M : Mod X} (z : Pt M) (k c : ℕ) (hc : 0 < c)
    (m1 : z.G.CC → ℕ) (hm1 : ∀ x, m1 x = c * z.m x) (XX : Finset z.G.CC)
    (hX2 : ∀ x ∈ XX, ∀ x' ∈ XX, Eqv (fun a => z.β ((p : ℤ_[p]) ^ k • a)) x x' → x = x')
    (hX3 : ∀ x, 0 < m1 x → ∃ x0 ∈ XX, Eqv (fun a => z.β ((p : ℤ_[p]) ^ k • a)) x0 x) (κ : z.G.CC) :
    ∑ x ∈ XX.filter (fun x => ∃ a, x = κ + z.β a), m1 x = p ^ (k * M.h) * c * z.m κ := by
  obtain ⟨c0, hc0, hc0'⟩ := (hC X M z).2.1
  have hinj := et_inj z hc0 hc0'
  have hm : ∀ x a, z.m (x + z.β a) = z.m x := fun x a =>
    (((hC X M z).2.2.2.2.2.2.1 x).2.2.2.1 _ ⟨a, rfl⟩).1
  by_cases hκ : z.m κ = 0
  · rw [hκ, mul_zero]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨-, a, rfl⟩ := Finset.mem_filter.mp hx
    rw [hm1, hm, hκ, mul_zero]
  obtain ⟨Ξ, x1, x2, x3⟩ := AbsoluteGrothendieck.W80.Ind.fib_card k (0 : M.B →ₗ[ℤ_[p]] (Fin 0 → ℤ_[p]))
    (fun b => ⟨0, funext fun i => i.elim0⟩)
  have hcard : Ξ.card = p ^ (k * M.h) := by
    have := x3 0
    rwa [Finset.filter_true_of_mem (fun ξ _ i => i.elim0), Nat.sub_zero] at this
  have hpos : ∀ ξ : M.B, 0 < m1 (κ + z.β ξ) := fun ξ => by
    rw [hm1, hm]
    exact Nat.mul_pos hc (Nat.pos_of_ne_zero hκ)
  choose r hr1 hr2 using fun ξ => hX3 _ (hpos ξ)
  choose t ht using hr2
  have ht' : ∀ ξ, κ + z.β ξ = r ξ + z.β ((p : ℤ_[p]) ^ k • t ξ) := ht
  have hS : ∀ ξ, r ξ = κ + z.β (ξ - (p : ℤ_[p]) ^ k • t ξ) := fun ξ => by
    rw [et_sub]
    linear_combination -(ht' ξ)
  calc ∑ x ∈ XX.filter (fun x => ∃ a, x = κ + z.β a), m1 x = ∑ _ξ ∈ Ξ, c * z.m κ := by
        refine (Finset.sum_bij (fun ξ _ => r ξ) (fun ξ _ => Finset.mem_filter.mpr ⟨hr1 ξ, _, hS ξ⟩)
          (fun ξ hξ ξ' hξ' e => ?_) (fun x hx => ?_) (fun ξ _ => ?_)).symm
        · refine x2 ξ hξ ξ' hξ' (AbsoluteGrothendieck.W80.Mu.cong_iff_exists_add_prime_pow_smul.mpr ⟨t ξ - t ξ', hinj ?_⟩)
          rw [et_add, smul_sub, et_sub]
          linear_combination ht' ξ - ht' ξ' + e
        · obtain ⟨hx, a, rfl⟩ := Finset.mem_filter.mp hx
          obtain ⟨ξ, hξ, e⟩ := x1 a
          obtain ⟨u, rfl⟩ := AbsoluteGrothendieck.W80.Mu.cong_iff_exists_add_prime_pow_smul.mp e
          refine ⟨ξ, hξ, hX2 _ (hr1 ξ) _ hx ⟨t ξ + u, ?_⟩⟩
          show κ + z.β (ξ + (p : ℤ_[p]) ^ k • u) = r ξ + z.β ((p : ℤ_[p]) ^ k • (t ξ + u))
          rw [et_add, smul_add, et_add]
          linear_combination ht' ξ
        · rw [hm1, hS, hm]
    _ = p ^ (k * M.h) * c * z.m κ := by
        rw [Finset.sum_const, hcard, smul_eq_mul, mul_assoc]

end
end AbsoluteGrothendieck.W82.Mu
