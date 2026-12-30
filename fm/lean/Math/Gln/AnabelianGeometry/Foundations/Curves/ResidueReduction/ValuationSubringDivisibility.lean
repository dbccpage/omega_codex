import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section

open Classical

namespace PadicSections.G.FunctionReductionAdditive

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {u : ValuationSubring C.F}
  (rd : u →+* C.F)

def Red (x y : C.F) : Prop := ∃ h : x ∈ u, rd ⟨x, h⟩ = y

variable {rd}

theorem red_add {x y x' y' : C.F} (h : Red rd x y) (h' : Red rd x' y') : Red rd (x + x') (y + y') := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hx', rfl⟩ := h'
  exact ⟨u.add_mem _ _ hx hx', by rw [← map_add]; rfl⟩

theorem red_mul {x y x' y' : C.F} (h : Red rd x y) (h' : Red rd x' y') : Red rd (x * x') (y * y') := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hx', rfl⟩ := h'
  exact ⟨u.mul_mem _ _ hx hx', by rw [← map_mul]; rfl⟩

theorem red_neg {x y : C.F} (h : Red rd x y) : Red rd (-x) (-y) := by
  obtain ⟨hx, rfl⟩ := h
  exact ⟨u.neg_mem _ hx, by rw [← map_neg]; rfl⟩

theorem red_sub {x y x' y' : C.F} (h : Red rd x y) (h' : Red rd x' y') : Red rd (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact red_add h (red_neg h')

theorem red_zero : Red rd (0 : C.F) 0 := ⟨u.zero_mem, map_zero rd⟩

theorem red_one : Red rd (1 : C.F) 1 := ⟨u.one_mem, map_one rd⟩

theorem red_unique {x y y' : C.F} (h : Red rd x y) (h' : Red rd x y') : y = y' := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hx', rfl⟩ := h'
  rfl

theorem red_inv [IsLocalHom rd] {x y : C.F} (h : Red rd x y) (hy : y ≠ 0) : Red rd x⁻¹ y⁻¹ := by
  obtain ⟨hx, rfl⟩ := h
  have hu : IsUnit (⟨x, hx⟩ : u) := IsLocalHom.map_nonunit _ (Ne.isUnit hy)
  obtain ⟨v, hv⟩ := hu
  have hx0 : x ≠ 0 := by
    intro h0; apply hy; have : (⟨x, hx⟩ : u) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hvi : ((v⁻¹ : uˣ) : u).1 = x⁻¹ := by
    have h1 : ((v : u) : C.F) * ((v⁻¹ : uˣ) : u) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    rw [hv] at h1
    exact (eq_inv_of_mul_eq_one_right h1)
  have hxi : x⁻¹ ∈ u := hvi ▸ ((v⁻¹ : uˣ) : u).2
  refine ⟨hxi, ?_⟩
  have h2 : rd (v : u) * rd ((v⁻¹ : uˣ) : u) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [hv] at h2
  have : (⟨x⁻¹, hxi⟩ : u) = ((v⁻¹ : uˣ) : u) := Subtype.ext hvi.symm
  rw [this]
  exact (eq_inv_of_mul_eq_one_right h2)

theorem red_sum {n : ℕ} {x y : Fin n → C.F} (h : ∀ i, Red rd (x i) (y i)) :
    Red rd (∑ i, x i) (∑ i, y i) := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact red_zero
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact red_add (h 0) (ih fun i => h i.succ)

theorem exists_max {w : ValuationSubring Ω} {n : ℕ} (d : Fin n → Ω) (hd : ∃ i, d i ≠ 0) :
    ∃ j, d j ≠ 0 ∧ ∀ i, d i / d j ∈ w := by
  obtain ⟨i₀, hi₀⟩ := hd
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => w.valuation (d i))
    ⟨i₀, Finset.mem_univ _⟩
  have hj0 : d j ≠ 0 := by
    intro h0
    have := hj i₀ (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hi₀ ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  refine ⟨j, hj0, fun i => ?_⟩
  rw [← w.valuation_le_one_iff, map_div₀]
  have hv : w.valuation (d j) ≠ 0 := (Valuation.ne_zero_iff _).2 hj0
  exact (div_le_one₀ (zero_lt_iff.2 hv)).2 (hj i (Finset.mem_univ _))

end PadicSections.G.FunctionReductionAdditive
