import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces

noncomputable section

open Classical

namespace PadicSections.G.ExactPoleOrder₂

open PadicSections.B PadicSections.G.DefinableFunctionsPart1 PadicSections.G.OnePlaceRiemannRochSpace

variable {k Fk : Type} [Field k] [Field Fk] [Algebra k Fk]

theorem unif_ne_zero {v : HPlace k Fk} {π : Fk} (h : IsUnif v π) : π ≠ 0 := by
  rintro rfl
  apply v.2.2
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]; exact zero_mem _
  rcases v.1.mem_or_inv_mem x with hx' | hx'
  · exact hx'
  · have h1 : v.1.valuation x⁻¹ ≤ 1 := (v.1.valuation_le_one_iff _).2 hx'
    rcases lt_or_eq_of_le h1 with hlt | heq
    · have h2 := h.2 _ hlt
      rw [map_zero] at h2
      exact absurd ((Valuation.zero_iff _).1 (le_antisymm h2 zero_le)) (inv_ne_zero hx)
    · rw [map_inv₀] at heq
      exact (v.1.valuation_le_one_iff _).1 (inv_eq_one.1 heq).le

theorem val_unif_ne_zero {v : HPlace k Fk} {π : Fk} (h : IsUnif v π) : v.1.valuation π ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (unif_ne_zero h)

theorem unif_val_eq {v : HPlace k Fk} {π t : Fk} (h : IsUnif v π) (ht : IsUnif v t) :
    v.1.valuation t = v.1.valuation π :=
  le_antisymm (h.2 t ht.1) (ht.2 π h.1)

def HasExactPoleOrder (v : HPlace k Fk) (π f : Fk) (m : ℕ) : Prop :=
  (∀ (W : HPlace k Fk) (t : Fk), IsUnif W t → W ≠ v → W.1.valuation f ≤ 1) ∧
    v.1.valuation f = v.1.valuation π ^ (-(m : ℤ))

variable {v : HPlace k Fk} {π : Fk}

theorem ex_iff (hK : IsAlgClosed k) (hF : IsFunField k Fk) (hπ : IsUnif v π) (f : Fk) (m : ℕ) :
    HasExactPoleOrder v π f m ↔ f ∈ LSp ((m : ℤ) • Finsupp.single v (1 : ℤ) : HDiv k Fk) ∧
      f ∉ LSp (((m : ℤ) - 1) • Finsupp.single v (1 : ℤ) : HDiv k Fk) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(mem_L_iff _ _ _).2 ⟨h1, fun t ht => by rw [h2, unif_val_eq hπ ht]⟩, fun hm => ?_⟩
    have h3 := ((mem_L_iff _ _ _).1 hm).2 π hπ
    rw [h2, zpow_le_iff hπ] at h3
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨((mem_L_iff _ _ _).1 h1).1, (ordIs_iff hπ _ _).1 (ordIs_of_mem hK hF h1 h2)⟩

theorem ex_ne_zero (hπ : IsUnif v π) {f : Fk} {m : ℕ} (h : HasExactPoleOrder v π f m) : f ≠ 0 := by
  rintro rfl
  have h2 := h.2
  rw [map_zero] at h2
  exact zpow_ne_zero _ (val_unif_ne_zero hπ) h2.symm

theorem ex_one : HasExactPoleOrder v π (1 : Fk) 0 :=
  ⟨fun W t _ _ => by rw [map_one], by rw [map_one]; simp⟩

theorem ex_mul (hπ : IsUnif v π) {f f' : Fk} {m m' : ℕ} (h : HasExactPoleOrder v π f m) (h' : HasExactPoleOrder v π f' m') :
    HasExactPoleOrder v π (f * f') (m + m') := by
  refine ⟨fun W t ht hW => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' (h.1 W t ht hW) (h'.1 W t ht hW)
  · rw [map_mul, h.2, h'.2, ← zpow_add₀ (val_unif_ne_zero hπ)]
    congr 1
    push_cast
    ring

theorem ex_pow (hπ : IsUnif v π) {f : Fk} {m : ℕ} (h : HasExactPoleOrder v π f m) (a : ℕ) :
    HasExactPoleOrder v π (f ^ a) (m * a) := by
  induction a with
  | zero => simpa using (ex_one : HasExactPoleOrder v π (1 : Fk) 0)
  | succ a ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ex_mul hπ ih h

end PadicSections.G.ExactPoleOrder₂
