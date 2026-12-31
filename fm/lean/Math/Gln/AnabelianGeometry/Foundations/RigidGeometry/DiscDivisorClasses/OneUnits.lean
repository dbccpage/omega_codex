import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
namespace OneUnitCoefficients
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]
theorem coeff_mul_congr₂ (L : Lr r S K) (j : Fin (r + 1)) {x x' y y' : K} (hx : L.co x j = L.co x' j) (hy : L.co y j = L.co y' j) :
    L.co (x * y) j = L.co (x' * y') j := by
  funext n
  have h1 := L.mu x y j n
  have h2 := L.mu x' y' j n
  rw [hx, hy] at h1
  exact h1.unique h2
theorem coeff_inv_congr (L : Lr r S K) (j : Fin (r + 1)) (u u' : Kˣ) (h : L.co (u : K) j = L.co (u' : K) j) :
    L.co ((u⁻¹ : Kˣ) : K) j = L.co ((u'⁻¹ : Kˣ) : K) j := by
  have e1 : ((u⁻¹ : Kˣ) : K) = ((u⁻¹ : Kˣ) : K) * (u' : K) * ((u'⁻¹ : Kˣ) : K) := by simp [mul_assoc]
  have e2 : L.co (((u⁻¹ : Kˣ) : K) * (u' : K)) j = L.co (1 : K) j := by
    rw [← Units.inv_mul u]
    exact coeff_mul_congr₂ L j rfl h.symm
  rw [e1, coeff_mul_congr₂ L j e2 rfl, one_mul]
theorem coeff_zpow_congr (L : Lr r S K) (j : Fin (r + 1)) (u u' : Kˣ) (h : L.co (u : K) j = L.co (u' : K) j) (n : ℤ) :
    L.co ((u ^ n : Kˣ) : K) j = L.co ((u' ^ n : Kˣ) : K) j := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul]
    exact coeff_mul_congr₂ L j ih h
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul]
    exact coeff_mul_congr₂ L j ih (coeff_inv_congr L j u u' h)
theorem prodc {ι : Type} (L : Lr r S K) (j : Fin (r + 1)) (s : Finset ι) (a a' : ι → Kˣ)
    (h : ∀ i ∈ s, L.co (a i : K) j = L.co (a' i : K) j) :
    L.co ((∏ i ∈ s, a i : Kˣ) : K) j = L.co ((∏ i ∈ s, a' i : Kˣ) : K) j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Units.val_mul, Units.val_mul]
    exact coeff_mul_congr₂ L j (h i (Finset.mem_insert_self i s)) (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))
theorem co1 (L : Lr r S K) : L.co 1 = fun _ i => if i = 0 then (1 : S) else 0 := by
  funext j i
  rw [← map_one L.c, L.cs]
theorem coeff_pt (L : Lr r S K) (j : Fin (r + 1)) (z : S) :
    L.co (L.pt j z) = fun j' i => (if i = 0 then (1 : S) else 0) - (Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) j' i := by
  have hb : ∀ j' i, ‖(Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) j' i‖ ≤ ‖z‖ := by
    intro j' i
    by_cases h1 : j' = j
    · subst h1
      by_cases h2 : i = -1
      · subst h2; simp
      · simp [h2]
    · simp [h1]
  have hex : ∃ x, L.co x = Pi.single j (Pi.single (-1 : ℤ) z) := by
    refine (L.rg _).2 ⟨⟨‖z‖, hb⟩, fun j' => ?_⟩
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq, Filter.eventually_atBot]
    refine ⟨-2, fun i hi => ?_⟩
    have : i ≠ -1 := by omega
    by_cases h1 : j' = j
    · subst h1; simp [this]
    · simp [h1]
  have ho : L.co (L.of (Pi.single j (Pi.single (-1 : ℤ) z))) = Pi.single j (Pi.single (-1 : ℤ) z) :=
    Classical.epsilon_spec hex
  show L.co (1 - L.of _) = _
  rw [map_sub, co1, ho]
  rfl
theorem coinv (L : Lr r S K) (j : Fin (r + 1)) (T T' : K) (hT : L.co T j = Pi.single (1 : ℤ) 1) (h : T * T' = 1) :
    L.co T' j = Pi.single (-1 : ℤ) 1 := by
  funext n
  have h1 := L.mu T T' j (n + 1)
  simp only [h, co1, hT] at h1
  have h2 : HasSum (fun i : ℤ => (Pi.single (1 : ℤ) (1 : S) : ℤ → S) i * L.co T' j (n + 1 - i)) (L.co T' j n) := by
    have h4 := hasSum_single (f := fun i : ℤ => (Pi.single (1 : ℤ) (1 : S) : ℤ → S) i * L.co T' j (n + 1 - i)) (1 : ℤ)
      (fun i hi => by rw [Pi.single_eq_of_ne hi, zero_mul])
    simpa using h4
  have h3 := h1.unique h2
  rw [← h3, Pi.single_apply]
  by_cases hn : n = -1
  · simp [hn]
  · have : n + 1 ≠ 0 := by omega
    simp [hn, this]
theorem isOneUnit_mul (C : Ce K) {u v : K} (hu : U1 u) (hv : U1 v) : U1 (u * v) := by
  have := C.um.1
  unfold U1 at *
  have hv1 : ‖v‖ ≤ 1 := by
    calc ‖v‖ = ‖(v - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ max ‖v - 1‖ ‖(1 : K)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le hv.le C.um.2.2.1
  calc ‖u * v - 1‖ = ‖(u - 1) * v + (v - 1)‖ := by congr 1; ring
  _ ≤ max ‖(u - 1) * v‖ ‖v - 1‖ := IsUltrametricDist.norm_add_le_max _ _
  _ < 1 := max_lt (lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv1)) hu) hv
theorem isOneUnit_inv (C : Ce K) (u : Kˣ) (hu : U1 (u : K)) : U1 ((u⁻¹ : Kˣ) : K) := by
  have := C.um.1
  unfold U1 at *
  have e : ((u⁻¹ : Kˣ) : K) - 1 = ((u⁻¹ : Kˣ) : K) * (1 - u) := by rw [mul_sub, mul_one, Units.inv_mul]
  have hn : ‖((u⁻¹ : Kˣ) : K)‖ ≤ max ‖((u⁻¹ : Kˣ) : K) - 1‖ 1 := by
    calc ‖((u⁻¹ : Kˣ) : K)‖ = ‖(((u⁻¹ : Kˣ) : K) - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ max ‖((u⁻¹ : Kˣ) : K) - 1‖ ‖(1 : K)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max ‖((u⁻¹ : Kˣ) : K) - 1‖ 1 := max_le_max le_rfl C.um.2.2.1
  have h1 : ‖1 - (u : K)‖ < 1 := by rw [norm_sub_rev]; exact hu
  have ha : ‖((u⁻¹ : Kˣ) : K) - 1‖ ≤ max ‖((u⁻¹ : Kˣ) : K) - 1‖ 1 * ‖1 - (u : K)‖ := by
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (e ▸ hn) (norm_nonneg _))
  by_contra hc0
  have hc := not_lt.1 hc0
  rw [max_eq_left hc] at ha
  have : ‖((u⁻¹ : Kˣ) : K) - 1‖ * ‖1 - (u : K)‖ < ‖((u⁻¹ : Kˣ) : K) - 1‖ :=
    mul_lt_of_lt_one_right (by linarith) h1
  linarith
end OneUnitCoefficients
end PadicSections.G.LocalCurveModels
