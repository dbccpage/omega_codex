import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.IntermediateStatements

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

theorem cyclotomicWittRootSubOne_eq : cyclotomicWittRootSubOne p k = cyclotomicWittRoot p k - 1 := rfl

theorem reduction_rootSubOne_of_mapValues (hB : cyclotomicWittMapValues p k) : cyclotomicWittReduction p k (cyclotomicWittRootSubOne p k) = 0 := by
  rw [cyclotomicWittRootSubOne_eq, map_sub, hB.red_z, map_one, sub_self]

theorem cyclotomicWittFrobenius_rootSubOne (hB : cyclotomicWittMapValues p k) : cyclotomicWittFrobenius p k (cyclotomicWittRootSubOne p k) = cyclotomicWittRootSubOne p k := by
  rw [cyclotomicWittRootSubOne_eq, map_sub, hB.phi_z, map_one]

theorem cyclotomicWittReduction_xi (hB : cyclotomicWittMapValues p k) (α : TiltIntegers p) :
    cyclotomicWittReduction p k (cyclotomicWittXi k α) = α ^ (p - 1) := by
  rw [cyclotomicWittXi, map_sub, hB.reduction_teichmuller₃, reduction_rootSubOne_of_mapValues hB, sub_zero]

theorem exists_eq_teichmuller_reduction_add_rootSubOne_mul (hB : cyclotomicWittMapValues p k) (hD : cyclotomicWittAdicComplete p k) (a : cyclotomicWittRing p k) :
    ∃ a' : cyclotomicWittRing p k, a = cyclotomicWittTeichmuller p k (cyclotomicWittReduction p k a) + cyclotomicWittRootSubOne p k * a' := by
  obtain ⟨b, hb⟩ := hD.ker (a - cyclotomicWittTeichmuller p k (cyclotomicWittReduction p k a)) (by rw [map_sub, hB.reduction_teichmuller₃, sub_self])
  exact ⟨b, sub_eq_iff_eq_add'.mp hb⟩

theorem map_pi_pow_mul (T : cyclotomicWittRing p k →+ cyclotomicWittRing p k)
    (hT : ∀ a : cyclotomicWittRing p k, T (cyclotomicWittRootSubOne p k * a) = cyclotomicWittRootSubOne p k * T a) (n : ℕ) (a : cyclotomicWittRing p k) :
    T (cyclotomicWittRootSubOne p k ^ n * a) = cyclotomicWittRootSubOne p k ^ n * T a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' (cyclotomicWittRootSubOne p k) n, mul_assoc, hT, ih, mul_assoc]

theorem exists_eq_of_successive_approximation (hD : cyclotomicWittAdicComplete p k) (T : cyclotomicWittRing p k →+ cyclotomicWittRing p k)
    (hT : ∀ a : cyclotomicWittRing p k, T (cyclotomicWittRootSubOne p k * a) = cyclotomicWittRootSubOne p k * T a) (S : cyclotomicWittRing p k → Prop)
    (hS : ∀ a : cyclotomicWittRing p k, S a → ∃ b a' : cyclotomicWittRing p k, a = T b + cyclotomicWittRootSubOne p k * a' ∧ S a')
    (a : cyclotomicWittRing p k) (ha : S a) : ∃ b : cyclotomicWittRing p k, a = T b := by
  choose B A' hBA hS' using hS
  let s : ℕ → {x : cyclotomicWittRing p k // S x} := fun n =>
    Nat.rec (motive := fun _ => {x : cyclotomicWittRing p k // S x}) ⟨a, ha⟩
      (fun _ x => ⟨A' x.1 x.2, hS' x.1 x.2⟩) n
  have hs : ∀ n : ℕ, (s (n + 1)).1 = A' (s n).1 (s n).2 := fun n => rfl
  have hexp : ∀ N : ℕ, a = ∑ i ∈ Finset.range N, cyclotomicWittRootSubOne p k ^ i * T (B (s i).1 (s i).2) +
      cyclotomicWittRootSubOne p k ^ N * (s N).1 := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
      rfl
    | succ N ih =>
      have e : cyclotomicWittRootSubOne p k ^ N * (s N).1 = cyclotomicWittRootSubOne p k ^ N * T (B (s N).1 (s N).2) +
          cyclotomicWittRootSubOne p k ^ (N + 1) * A' (s N).1 (s N).2 := by
        rw [pow_succ (cyclotomicWittRootSubOne p k) N, mul_assoc, ← mul_add, ← hBA]
      rw [Finset.sum_range_succ, hs, add_assoc, ← e]
      exact ih
  obtain ⟨t, ht⟩ := hD.sum (fun i => B (s i).1 (s i).2)
  refine ⟨t, sub_eq_zero.mp (hD.sep _ fun N => ?_)⟩
  obtain ⟨r, hr⟩ := ht N
  refine ⟨(s N).1 - T r, ?_⟩
  have hTt : T t = ∑ i ∈ Finset.range N, cyclotomicWittRootSubOne p k ^ i * T (B (s i).1 (s i).2) +
      cyclotomicWittRootSubOne p k ^ N * T r := by
    rw [hr, map_add, map_sum, map_pi_pow_mul T hT]
    simp only [map_pi_pow_mul T hT]
  rw [hTt, mul_sub]
  rw [hexp N]
  ring

theorem exists_approx_solution_mod_pi (hD : cyclotomicWittAdicComplete p k) (T : cyclotomicWittRing p k →+ cyclotomicWittRing p k)
    (h : ∀ x : TiltIntegers p, ∃ y : TiltIntegers p, cyclotomicWittReduction p k (T (cyclotomicWittTeichmuller p k y)) = x) (a : cyclotomicWittRing p k) :
    ∃ b a' : cyclotomicWittRing p k, a = T b + cyclotomicWittRootSubOne p k * a' := by
  obtain ⟨y, hy⟩ := h (cyclotomicWittReduction p k a)
  obtain ⟨a', ha'⟩ := hD.ker (a - T (cyclotomicWittTeichmuller p k y)) (by rw [map_sub, hy, sub_self])
  exact ⟨_, a', sub_eq_iff_eq_add'.mp ha'⟩

theorem surjective_of_reduction_surjective (hD : cyclotomicWittAdicComplete p k) (T : cyclotomicWittRing p k →+ cyclotomicWittRing p k)
    (hT : ∀ a : cyclotomicWittRing p k, T (cyclotomicWittRootSubOne p k * a) = cyclotomicWittRootSubOne p k * T a)
    (h : ∀ x : TiltIntegers p, ∃ y : TiltIntegers p, cyclotomicWittReduction p k (T (cyclotomicWittTeichmuller p k y)) = x) :
    Function.Surjective T := fun a =>
  (exists_eq_of_successive_approximation hD T hT (fun _ => True)
    (fun a _ => (exists_approx_solution_mod_pi hD T h a).imp fun _ hb => hb.imp fun _ h' => ⟨h', trivial⟩) a
    trivial).imp fun _ hb => hb.symm

theorem injective_of_reduction_injective (hD : cyclotomicWittAdicComplete p k) (T : cyclotomicWittRing p k →+ cyclotomicWittRing p k)
    (hT : ∀ a : cyclotomicWittRing p k, T (cyclotomicWittRootSubOne p k * a) = cyclotomicWittRootSubOne p k * T a)
    (hr : ∀ a : cyclotomicWittRing p k, cyclotomicWittReduction p k (T a) = 0 → cyclotomicWittReduction p k a = 0) :
    Function.Injective T := by
  have key : ∀ N : ℕ, ∀ a : cyclotomicWittRing p k, T a = 0 →
      ∃ b : cyclotomicWittRing p k, a = cyclotomicWittRootSubOne p k ^ N * b ∧ T b = 0 := by
    intro N
    induction N with
    | zero => intro a ha; exact ⟨a, by simp, ha⟩
    | succ N ih =>
      intro a ha
      obtain ⟨b, rfl, hb⟩ := ih a ha
      obtain ⟨c, rfl⟩ := hD.ker b (hr b (by rw [hb, map_zero]))
      exact ⟨c, by ring, hD.nzd _ (by rw [← hT]; exact hb)⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact hD.sep a fun N => (key N a ha).imp fun b hb => hb.1

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
