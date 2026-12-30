import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.CrossedHomProP.Lift
open AbsoluteGrothendieck.SecondMomentDistributions Topology
open scoped commutatorElement
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem padicHomOn_one (R : Subgroup G) (l : G → ℤ_[p]) (hl : IsHom p R l) : l 1 = 0 := by
  have h := hl.2 1 R.one_mem 1 R.one_mem
  rw [mul_one] at h
  linear_combination -h

theorem padicHomOn_inv (R : Subgroup G) (l : G → ℤ_[p]) (hl : IsHom p R l) (x : G) (hx : x ∈ R) :
    l x⁻¹ = -l x := by
  have h := hl.2 x hx x⁻¹ (R.inv_mem hx)
  rw [mul_inv_cancel, padicHomOn_one p R l hl] at h
  linear_combination -h

theorem padicHomOn_eq_zero_of_mem_closure_commutator (R : Subgroup G) (hRc : IsClosed (R : Set G)) (l : G → ℤ_[p])
    (hl : IsHom p R l) : ∀ z ∈ (⁅R, R⁆ : Subgroup G).topologicalClosure, l z = 0 := by
  let K : Subgroup G :=
    { carrier := {x | x ∈ R ∧ l x = 0}
      one_mem' := ⟨R.one_mem, padicHomOn_one p R l hl⟩
      mul_mem' := by
        rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
        exact ⟨R.mul_mem hx hy, by rw [hl.2 x hx y hy, hx0, hy0, add_zero]⟩
      inv_mem' := by
        rintro x ⟨hx, hx0⟩
        exact ⟨R.inv_mem hx, by rw [padicHomOn_inv p R l hl x hx, hx0, neg_zero]⟩ }
  have hKc : IsClosed (K : Set G) :=
    hl.1.preimage_isClosed_of_isClosed hRc (isClosed_singleton (x := (0 : ℤ_[p])))
  have hle : ⁅R, R⁆ ≤ K := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    have h2 : x * y ∈ R := R.mul_mem hx hy
    have h1 : x * y * x⁻¹ ∈ R := R.mul_mem h2 (R.inv_mem hx)
    refine ⟨?_, ?_⟩
    · rw [commutatorElement_def]
      exact R.mul_mem h1 (R.inv_mem hy)
    · rw [commutatorElement_def, hl.2 _ h1 _ (R.inv_mem hy), hl.2 _ h2 _ (R.inv_mem hx),
        hl.2 x hx y hy, padicHomOn_inv p R l hl x hx, padicHomOn_inv p R l hl y hy]
      ring
  intro z hz
  exact (Subgroup.topologicalClosure_minimal _ hle hKc hz).2

theorem padicHomOn_pow (R : Subgroup G) (l : G → ℤ_[p]) (hl : IsHom p R l) (r : G) (hr : r ∈ R)
    (n : ℕ) : l (r ^ n) = n * l r := by
  induction n with
  | zero => simp [padicHomOn_one p R l hl]
  | succ n ih =>
    rw [pow_succ, hl.2 _ (R.pow_mem hr n) r hr, ih]
    push_cast
    ring

theorem padicHomOn_padic_power (R : Subgroup G) (l : G → ℤ_[p]) (hl : IsHom p R l)
    (e : Multiplicative ℤ_[p] →* G) (hec : Continuous e) (he : ∀ t, e t ∈ R) (t : ℤ_[p]) :
    l (e (Multiplicative.ofAdd t)) = t * l (e (Multiplicative.ofAdd 1)) := by
  have hc1 : Continuous fun z : ℤ_[p] => l (e (Multiplicative.ofAdd z)) :=
    hl.1.comp_continuous (hec.comp continuous_ofAdd) (fun z => he _)
  have hc2 : Continuous fun z : ℤ_[p] => z * l (e (Multiplicative.ofAdd 1)) :=
    continuous_id.mul continuous_const
  refine (PadicInt.denseRange_natCast (p := p)).induction_on
    (p := fun z => l (e (Multiplicative.ofAdd z)) = z * l (e (Multiplicative.ofAdd 1))) t
    (isClosed_eq hc1 hc2) ?_
  intro n
  have e1 : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
    rw [← ofAdd_nsmul, nsmul_one]
  rw [e1, map_pow, padicHomOn_pow p R l hl _ (he _) n]
end
end
end AbsoluteGrothendieck.CrossedHomProP.Lift
