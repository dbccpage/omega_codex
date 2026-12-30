import Mathlib

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem finsum_places_eq_finsum_places_above {X Y R : Type} [CommRing R] (bl : Y → X) (PX : X → Prop) (PY : Y → Prop)
    (hPY : ∀ y, PY y ↔ PX (bl y)) (dx : X → ℕ) (D : Y → ℕ) (m : ℕ)
    (hdiv : ∀ y, dx (bl y) ∣ D y)
    (hfinX : {x | dx x ∣ m}.Finite) (hfinY : {y | D y ∣ m}.Finite)
    (F : X → R) (G : Y → R)
    (hloc : ∀ x, PX x → dx x ∣ m → F x = ∑ᶠ (y) (_ : bl y = x ∧ D y ∣ m), G y) :
    ∑ᶠ (x) (_ : PX x ∧ dx x ∣ m), F x = ∑ᶠ (y) (_ : PY y ∧ D y ∣ m), G y := by
  classical
  have hfX : {x | PX x ∧ dx x ∣ m}.Finite := hfinX.subset fun x hx => hx.2
  have hfY : {y | PY y ∧ D y ∣ m}.Finite := hfinY.subset fun y hy => hy.2
  have e1 : ∑ᶠ (x) (_ : PX x ∧ dx x ∣ m), F x = ∑ᶠ x ∈ {x | PX x ∧ dx x ∣ m}, F x := rfl
  have e2 : ∑ᶠ (y) (_ : PY y ∧ D y ∣ m), G y = ∑ᶠ y ∈ {y | PY y ∧ D y ∣ m}, G y := rfl
  rw [e1, e2, finsum_mem_eq_finite_toFinset_sum _ hfX, finsum_mem_eq_finite_toFinset_sum _ hfY]
  rw [← Finset.sum_fiberwise_of_maps_to (s := hfY.toFinset) (t := hfX.toFinset) (g := bl)]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    rw [hloc x hx.1 hx.2]
    have exists_place_above₆ : {y | bl y = x ∧ D y ∣ m}.Finite := hfinY.subset fun y hy => hy.2
    have e3 : ∑ᶠ (y) (_ : bl y = x ∧ D y ∣ m), G y = ∑ᶠ y ∈ {y | bl y = x ∧ D y ∣ m}, G y := rfl
    rw [e3, finsum_mem_eq_finite_toFinset_sum _ exists_place_above₆]
    apply Finset.sum_congr
    · ext y
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨(hPY y).2 (h1 ▸ hx.1), h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩
        exact ⟨h1, h2⟩
    · intro _ _
      rfl
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    exact ⟨(hPY y).1 hy.1, (hdiv y).trans hy.2⟩

theorem finsum_mul_deg_dvd_eq_ite {Y R : Type} [CommRing R] (PY : Y → Prop) (dy : Y → ℕ) (r m : ℕ)
    (hr : 1 ≤ r) (hfin : {y | r * dy y ∣ m}.Finite) (c : Y → R) :
    ∑ᶠ (y) (_ : PY y ∧ r * dy y ∣ m), ((r * dy y : ℕ) : R) * c y ^ (m / (r * dy y)) =
      if r ∣ m then (r : R) * ∑ᶠ (y) (_ : PY y ∧ dy y ∣ m / r), (dy y : R) * c y ^ (m / r / dy y) * 1
      else 0 := by
  classical
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have hr0 : 0 < r := hr
    have hq : r * q / r = q := Nat.mul_div_cancel_left q hr0
    rw [hq]
    have hiff : ∀ y, (r * dy y ∣ r * q ↔ dy y ∣ q) := fun y => Nat.mul_dvd_mul_iff_left hr0
    have hf1 : {y | PY y ∧ r * dy y ∣ r * q}.Finite := hfin.subset fun y hy => hy.2
    have hf2 : {y | PY y ∧ dy y ∣ q}.Finite :=
      hf1.subset fun y hy => ⟨hy.1, (hiff y).2 hy.2⟩
    have e1 : ∑ᶠ (y) (_ : PY y ∧ r * dy y ∣ r * q), ((r * dy y : ℕ) : R) * c y ^ (r * q / (r * dy y)) =
        ∑ᶠ y ∈ {y | PY y ∧ r * dy y ∣ r * q}, ((r * dy y : ℕ) : R) * c y ^ (r * q / (r * dy y)) := rfl
    have e2 : ∑ᶠ (y) (_ : PY y ∧ dy y ∣ q), (dy y : R) * c y ^ (q / dy y) * 1 =
        ∑ᶠ y ∈ {y | PY y ∧ dy y ∣ q}, (dy y : R) * c y ^ (q / dy y) * 1 := rfl
    rw [e1, e2, finsum_mem_eq_finite_toFinset_sum _ hf1, finsum_mem_eq_finite_toFinset_sum _ hf2,
      Finset.mul_sum]
    have hs : hf1.toFinset = hf2.toFinset := by
      ext y
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [hiff y]
    rw [hs]
    apply Finset.sum_congr rfl
    intro y _
    rw [Nat.mul_div_mul_left _ _ hr0]
    push_cast
    ring
  · apply finsum_eq_zero_of_forall_eq_zero
    intro y
    rw [finsum_eq_if, if_neg]
    intro hy
    exact h ((Dvd.intro _ rfl).trans hy.2)

theorem deg_mul_pow_mul_eq_finsum_above {Y R : Type} [CommRing R] (dx m : ℕ) (D : Y → ℕ) (P : Y → Prop)
    (hdx : 1 ≤ dx) (hm1 : 1 ≤ m) (hm : dx ∣ m) (hD : ∀ y, P y → dx ∣ D y) (hfin : {y | P y}.Finite)
    (a I : R) (e c : Y → R) (hc : ∀ y, P y → c y = e y * a ^ (D y / dx))
    (hI : I = ∑ᶠ (y) (_ : P y ∧ D y / dx ∣ m / dx), ((D y / dx : ℕ) : R) * e y ^ (m / dx / (D y / dx))) :
    (dx : R) * a ^ (m / dx) * I = ∑ᶠ (y) (_ : P y ∧ D y ∣ m), ((D y : ℕ) : R) * c y ^ (m / D y) := by
  classical
  obtain ⟨k, rfl⟩ := hm
  have hdx0 : 0 < dx := hdx
  have hk : dx * k / dx = k := Nat.mul_div_cancel_left k hdx0
  rw [hk] at hI ⊢
  subst hI
  have hf1 : {y | P y ∧ D y / dx ∣ k}.Finite := hfin.subset fun y hy => hy.1
  have hf2 : {y | P y ∧ D y ∣ dx * k}.Finite := hfin.subset fun y hy => hy.1
  have e1 : ∑ᶠ (y) (_ : P y ∧ D y / dx ∣ k), ((D y / dx : ℕ) : R) * e y ^ (k / (D y / dx)) =
      ∑ᶠ y ∈ {y | P y ∧ D y / dx ∣ k}, ((D y / dx : ℕ) : R) * e y ^ (k / (D y / dx)) := rfl
  have e2 : ∑ᶠ (y) (_ : P y ∧ D y ∣ dx * k), ((D y : ℕ) : R) * c y ^ (dx * k / D y) =
      ∑ᶠ y ∈ {y | P y ∧ D y ∣ dx * k}, ((D y : ℕ) : R) * c y ^ (dx * k / D y) := rfl
  rw [e1, e2, finsum_mem_eq_finite_toFinset_sum _ hf1, finsum_mem_eq_finite_toFinset_sum _ hf2,
    Finset.mul_sum]
  have hs : hf1.toFinset = hf2.toFinset := by
    ext y
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hP, h⟩
      obtain ⟨f, hf⟩ := hD y hP
      refine ⟨hP, ?_⟩
      rw [hf, Nat.mul_div_cancel_left f hdx0] at h
      rw [hf]
      exact Nat.mul_dvd_mul_left dx h
    · rintro ⟨hP, h⟩
      obtain ⟨f, hf⟩ := hD y hP
      refine ⟨hP, ?_⟩
      rw [hf] at h
      rw [hf, Nat.mul_div_cancel_left f hdx0]
      exact (Nat.mul_dvd_mul_iff_left hdx0).1 h
  rw [hs]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Set.Finite.mem_toFinset] at hy
  obtain ⟨hP, h⟩ := hy
  rw [hc y hP]
  obtain ⟨f, hf⟩ := hD y hP
  rw [hf] at h ⊢
  have hfk : f ∣ k := (Nat.mul_dvd_mul_iff_left hdx0).1 h
  obtain ⟨t, rfl⟩ := hfk
  have hf0 : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · subst h0; simp at hm1
    · exact h0
  rw [Nat.mul_div_cancel_left f hdx0, Nat.mul_div_mul_left _ _ hdx0, Nat.mul_div_cancel_left t hf0]
  push_cast
  rw [mul_pow, ← pow_mul]
  ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
