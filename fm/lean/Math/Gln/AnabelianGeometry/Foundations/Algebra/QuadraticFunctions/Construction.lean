import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section
open Classical

namespace PadicSections.G.ThetaVarieties

namespace QuadraticFromBilinear

variable {ι Ω : Type} [Field Ω]

def lin (f : ι → Ωˣ) (Z : ι →₀ ℤ) : Ωˣ := Z.prod fun W m => f W ^ m

theorem lin_add (f : ι → Ωˣ) (Z Z' : ι →₀ ℤ) : lin f (Z + Z') = lin f Z * lin f Z' :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem lin_single (f : ι → Ωˣ) (V : ι) (k : ℤ) : lin f (Finsupp.single V k) = f V ^ k :=
  Finsupp.prod_single_index (zpow_zero _)

theorem lin_mul (f g : ι → Ωˣ) (Z : ι →₀ ℤ) :
    lin (fun W => f W * g W) Z = lin f Z * lin g Z := by
  unfold lin; simp only [mul_zpow]; exact Finsupp.prod_mul

theorem lin_ite (u : Ωˣ) (V : ι) (Z : ι →₀ ℤ) :
    lin (fun W => if W = V then u else 1) Z = u ^ Z V := by
  unfold lin
  rw [Finsupp.prod_of_support_subset Z (Finset.subset_insert V Z.support) _
    (fun _ _ => zpow_zero _)]
  rw [Finset.prod_eq_single V]
  · simp
  · intro W _ hW; simp [hW]
  · intro h; exact absurd (Finset.mem_insert_self V _) h

def bil (c : ι → ι → Ωˣ) (Z Z' : ι →₀ ℤ) : Ωˣ := lin (fun V => lin (c V) Z') Z

theorem bil_add_left₂ (c : ι → ι → Ωˣ) (Z₁ Z₂ Y : ι →₀ ℤ) :
    bil c (Z₁ + Z₂) Y = bil c Z₁ Y * bil c Z₂ Y := lin_add _ _ _

theorem bil_addr (c : ι → ι → Ωˣ) (Z Y₁ Y₂ : ι →₀ ℤ) :
    bil c Z (Y₁ + Y₂) = bil c Z Y₁ * bil c Z Y₂ := by
  unfold bil; simp only [lin_add]; exact lin_mul _ _ _

theorem isQuadraticUnitsFunction_pointwise_mul {M : Type} [AddCommGroup M] {F G : M → Ωˣ} (hF : IsQuadraticUnitsFunction F) (hG : IsQuadraticUnitsFunction G) :
    IsQuadraticUnitsFunction (fun Z => F Z * G Z) := by
  intro x a b c
  have h := congrArg₂ (· * ·) (hF x a b c) (hG x a b c)
  calc _ = (F (x+a+b+c) * F (x+a) * F (x+b) * F (x+c)) *
        (G (x+a+b+c) * G (x+a) * G (x+b) * G (x+c)) := by
          ext; simp only [Units.val_mul]; ring
    _ = _ := h
    _ = _ := by ext; simp only [Units.val_mul]; ring

theorem qd_diagonal_of_biadditive {M : Type} [AddCommGroup M] (F : M → M → Ωˣ)
    (hl : ∀ Z Z' Y, F (Z + Z') Y = F Z Y * F Z' Y) (hr : ∀ Z Y Y', F Z (Y + Y') = F Z Y * F Z Y') :
    IsQuadraticUnitsFunction (fun Z => F Z Z) := by
  intro x a b c
  simp only [hl, hr]
  ext; simp only [Units.val_mul]; ring

def T (m : ℤ) : ℤ := m * (m + 1) / 2

theorem two_T (m : ℤ) : 2 * T m = m * (m + 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_succ_self m).two_dvd

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_sub_one (m : ℤ) : T m = T (m - 1) + m := by
  have h1 := two_T m; have h2 := two_T (m - 1); linarith

theorem exponent_third_difference_eq (X A B C : ℤ) : T (X+A+B+C) + T (X+A) + T (X+B) + T (X+C) =
    T (X+A+B) + T (X+A+C) + T (X+B+C) + T X := by
  have := two_T (X+A+B+C); have := two_T (X+A); have := two_T (X+B); have := two_T (X+C)
  have := two_T (X+A+B); have := two_T (X+A+C); have := two_T (X+B+C); have := two_T X
  linarith

def dg (d : ι → Ωˣ) (Z : ι →₀ ℤ) : Ωˣ := Z.prod fun W m => d W ^ T m

theorem diagonalFactor_eq_prod (d : ι → Ωˣ) (Z : ι →₀ ℤ) (s : Finset ι) (hs : ∀ W ∉ s, Z W = 0) :
    dg d Z = ∏ W ∈ s, d W ^ T (Z W) := by
  unfold dg
  refine Finsupp.prod_of_support_subset Z (fun W hW => ?_) _ (fun W _ => by rw [T_zero, zpow_zero])
  by_contra h; exact Finsupp.mem_support_iff.1 hW (hs W h)

theorem qd_dg (d : ι → Ωˣ) : IsQuadraticUnitsFunction (dg d) := by
  intro x a b c
  set s := x.support ∪ a.support ∪ b.support ∪ c.support
  have hz : ∀ W ∉ s, x W = 0 ∧ a W = 0 ∧ b W = 0 ∧ c W = 0 := by
    intro W hW
    simp only [s, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hW
    tauto
  have e : ∀ Y : ι →₀ ℤ, (∀ W ∉ s, Y W = 0) → dg d Y = ∏ W ∈ s, d W ^ T (Y W) :=
    fun Y h => diagonalFactor_eq_prod d Y s h
  rw [e (x+a+b+c) (by intro W hW; obtain ⟨h1, h2, h3, h4⟩ := hz W hW; simp [h1, h2, h3, h4]), e (x+a) (by intro W hW; obtain ⟨h1, h2, h3, h4⟩ := hz W hW; simp [h1, h2]), e (x+b) (by intro W hW; obtain ⟨h1, h2, h3, h4⟩ := hz W hW; simp [h1, h3]), e (x+c) (by intro W hW; obtain ⟨h1, h2, h3, h4⟩ := hz W hW; simp [h1, h4]),
    e (x+a+b) (by intro W hW; obtain ⟨h1, h2, h3, h4⟩ := hz W hW; simp [h1, h2, h3]), e (x+a+c) (by intro W hW; obtain ⟨h1, h2, h3, h4⟩ := hz W hW; simp [h1, h2, h4]), e (x+b+c) (by intro W hW; obtain ⟨h1, h2, h3, h4⟩ := hz W hW; simp [h1, h3, h4]), e (x) (by intro W hW; obtain ⟨h1, h2, h3, h4⟩ := hz W hW; simp [h1])]
  simp only [← Finset.prod_mul_distrib, ← zpow_add]
  refine Finset.prod_congr rfl fun W _ => ?_
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [exponent_third_difference_eq]

theorem diagonalFactor_eq_sub_single_mul (d : ι → Ωˣ) (Z : ι →₀ ℤ) (V : ι) :
    dg d Z = dg d (Z - Finsupp.single V 1) * d V ^ (Z V) := by
  set s := insert V Z.support
  have hs : ∀ W ∉ s, Z W = 0 := fun W hW => by
    simp only [s, Finset.mem_insert, Finsupp.mem_support_iff, not_or, not_not] at hW; exact hW.2
  have hs' : ∀ W ∉ s, (Z - Finsupp.single V (1 : ℤ)) W = 0 := fun W hW => by
    have hWV : W ≠ V := fun h => hW (h ▸ Finset.mem_insert_self _ _)
    simp [hs W hW, Ne.symm hWV]
  rw [diagonalFactor_eq_prod d Z s hs, diagonalFactor_eq_prod d _ s hs', ← Finset.mul_prod_erase s _ (Finset.mem_insert_self V _),
    ← Finset.mul_prod_erase s (fun W => d W ^ T ((Z - Finsupp.single V (1 : ℤ)) W))
      (Finset.mem_insert_self V _)]
  have : ∀ W ∈ s.erase V, d W ^ T (Z W) = d W ^ T ((Z - Finsupp.single V (1 : ℤ)) W) := by
    intro W hW
    rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm (Finset.ne_of_mem_erase hW)),
      sub_zero]
  rw [Finset.prod_congr rfl this]
  simp only [Finsupp.sub_apply, Finsupp.single_eq_same]
  rw [T_sub_one (Z V), zpow_add]
  ext; simp only [Units.val_mul]; ring

end QuadraticFromBilinear

end PadicSections.G.ThetaVarieties
