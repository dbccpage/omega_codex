import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Unique

open scoped commutatorElement

variable {Y Y' E Λ M : Type*} [Group Y] [Group Y'] [Group E] [CommRing Λ] [AddCommGroup M] [Module Λ M]

structure IsKernelMap (π : Y →* E) (N : Subgroup E) (d : E → Λ) (q : Y → M) : Prop where
  commute : ∀ s ∈ N, ∀ t ∈ N, Commute s t
  map_mul : ∀ {a b}, π a = 1 → π b = 1 → q (a * b) = q a + q b
  map_conj : ∀ {x a}, π x ∈ N → π a = 1 → q (x * a * x⁻¹) = q a + d (π x) • q a

variable (M) in
structure IsRegularPair (a b : Λ) : Prop where
  first : IsSMulRegular M a
  second : ∀ u v : M, a • v = b • u → ∃ m, u = a • m

namespace IsKernelMap

variable {π : Y →* E} {N : Subgroup E} {d : E → Λ} {q q' : Y → M} (h : IsKernelMap π N d q)
  {a x y z x₁ x₂ : Y}

include h

theorem comp (f : Y' →* Y) : IsKernelMap (π.comp f) N d fun y => q (f y) where
  commute := h.commute
  map_mul ha hb := by rw [f.map_mul]; exact h.map_mul ha hb
  map_conj hx ha := by rw [f.map_mul, f.map_mul, f.map_inv]; exact h.map_conj hx ha

theorem map {M' : Type*} [AddCommGroup M'] [Module Λ M'] (f : M →ₗ[Λ] M') :
    IsKernelMap π N d fun y => f (q y) where
  commute := h.commute
  map_mul ha hb := by rw [h.map_mul ha hb, map_add]
  map_conj hx ha := by rw [h.map_conj hx ha, map_add, map_smul]

theorem sub (h' : IsKernelMap π N d q') : IsKernelMap π N d fun y => q y - q' y where
  commute := h.commute
  map_mul ha hb := by rw [h.map_mul ha hb, h'.map_mul ha hb]; abel
  map_conj hx ha := by rw [h.map_conj hx ha, h'.map_conj hx ha]; module

theorem map_one : q 1 = 0 := by simpa using h.map_mul π.map_one π.map_one

theorem map_inv (ha : π a = 1) : q a⁻¹ = -q a := by
  rw [eq_neg_iff_add_eq_zero, ← h.map_mul (by simp [ha]) ha, inv_mul_cancel, h.map_one]

theorem conj_congr (ha : π a = 1) (e : π x = π y) : q (x * a * x⁻¹) = q (y * a * y⁻¹) := by
  have : x * a * x⁻¹ * (x * y⁻¹) = x * y⁻¹ * (y * a * y⁻¹) := by group
  replace := congrArg q this
  rwa [h.map_mul (a := x * a * x⁻¹) (by simp [ha]) (by simp [e]),
    h.map_mul (a := x * y⁻¹) (by simp [e]) (by simp [ha]), add_comm, add_right_inj] at this

theorem proj_commutator (hx : π x ∈ N) (hy : π y ∈ N) : π ⁅x, y⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact h.commute _ hx _ hy

theorem swap (hx : π x ∈ N) (hy : π y ∈ N) : q ⁅x, y⁆ = -q ⁅y, x⁆ := by
  rw [← h.map_inv (h.proj_commutator hy hx), commutatorElement_inv]

theorem commutator_mul_right (hx : π x ∈ N) (hy : π y ∈ N) (ha : π a = 1) :
    q ⁅x, a * y⁆ = q ⁅x, y⁆ + d (π x) • q a := by
  have e : ⁅x, a * y⁆ = x * a * x⁻¹ * ⁅x, y⁆ * a⁻¹ := by simp only [commutatorElement_def]; group
  have h₁ : π (x * a * x⁻¹) = 1 := by simp [ha]
  have h₂ := h.proj_commutator hx hy
  rw [e, h.map_mul (by rw [π.map_mul, h₁, h₂, one_mul]) (by simp [ha]), h.map_mul h₁ h₂,
    h.map_conj hx ha, h.map_inv ha]
  abel

theorem commutator_mul_left (hx : π x ∈ N) (hy : π y ∈ N) (ha : π a = 1) :
    q ⁅a * x, y⁆ = q ⁅x, y⁆ - d (π y) • q a := by
  rw [h.swap (by simpa [ha]) hy, h.commutator_mul_right hy hx ha, h.swap hx hy]
  abel

theorem commutator_mul_mul {b : Y} (hx : π x ∈ N) (hy : π y ∈ N) (ha : π a = 1) (hb : π b = 1) :
    q ⁅a * x, b * y⁆ = q ⁅x, y⁆ + d (π x) • q b - d (π y) • q a := by
  rw [h.commutator_mul_left hx (by simpa [hb]) ha, h.commutator_mul_right hx hy hb, π.map_mul, hb,
    one_mul]

theorem jacobi (hz : π z ∈ N) (hx : π x ∈ N) (hy : π y ∈ N) :
    d (π z) • q ⁅x, y⁆ = d (π x) • q ⁅z, y⁆ - d (π y) • q ⁅z, x⁆ := by
  have e : ⁅⁅z, x⁆ * x, ⁅z, y⁆ * y⁆ = z * ⁅x, y⁆ * z⁻¹ := by simp only [commutatorElement_def]; group
  have := h.commutator_mul_mul hx hy (h.proj_commutator hz hx) (h.proj_commutator hz hy)
  rw [e, h.map_conj hz (h.proj_commutator hx hy)] at this
  linear_combination (norm := module) this

theorem commutator_conj_right (hx : π x ∈ N) (hy : π y ∈ N) (ha : π a = 1) :
    q ⁅x, a * y * a⁻¹⁆ = q ⁅x, y⁆ - d (π x) • d (π y) • q a := by
  have e : a * y * a⁻¹ = a * (y * a⁻¹ * y⁻¹) * y := by group
  rw [e, h.commutator_mul_right hx hy (by simp [ha]), h.map_mul ha (by simp [ha]),
    h.map_conj hy (by simp [ha]), h.map_inv ha]
  module

variable (h₁ : π x₁ ∈ N) (h₂ : π x₂ ∈ N) (reg : IsRegularPair M (d (π x₁)) (d (π x₂))) {u v : M}

include h₁ h₂ reg

theorem exists_commutator_first (e : q ⁅x₁, x₂⁆ = d (π x₁) • u + d (π x₂) • v) (hx : π x ∈ N) :
    ∃ m, q ⁅x₁, x⁆ = d (π x) • v - d (π x₁) • m := by
  have := h.jacobi hx h₁ h₂
  rw [e] at this
  obtain ⟨m, hm⟩ := reg.second (q ⁅x, x₁⁆ + d (π x) • v) (q ⁅x, x₂⁆ - d (π x) • u)
    (by linear_combination (norm := module) -this)
  exact ⟨m, by rw [h.swap h₁ hx, ← hm]; abel⟩

theorem exists_commutator_eq (e : q ⁅x₁, x₂⁆ = d (π x₁) • u + d (π x₂) • v) (hx : π x ∈ N)
    (hy : π y ∈ N) : ∃ m n, q ⁅x, y⁆ = d (π y) • m - d (π x) • n := by
  obtain ⟨m, hm⟩ := h.exists_commutator_first h₁ h₂ reg e hx
  obtain ⟨n, hn⟩ := h.exists_commutator_first h₁ h₂ reg e hy
  refine ⟨m, n, reg.first ?_⟩
  simp only [h.jacobi h₁ hx hy, hm, hn]
  module

variable [hN : N.Normal] (surj : ∀ m, ∃ a, π a = 1 ∧ q a = m)
  (normal : ∀ w a, π a = 1 → q a = 0 → q (w * a * w⁻¹) = 0)

include surj normal

theorem exists_complement_of_commute (e : q ⁅x₁, x₂⁆ = 0) :
    ∃ D : Y → M, (∀ a w, π a = 1 → D (a * w) = D w - q a) ∧
      ∀ w w', D w = 0 → D w' = 0 → D (w * w') = 0 := by
  have conj : ∀ (w : Y) {x}, π x ∈ N → π (w * x * w⁻¹) ∈ N := fun w x hx => by
    simpa using hN.conj_mem _ hx (π w)
  have comm : ∀ (w : Y) {x y}, π x ∈ N → π y ∈ N → q ⁅x₁, x⁆ = 0 → q ⁅x₁, y⁆ = 0 →
      q ⁅w * x * w⁻¹, w * y * w⁻¹⁆ = 0 := fun w x y hx hy ex ey => by
    rw [← conjugate_commutatorElement]
    exact normal _ _ (h.proj_commutator hx hy) (reg.first (by simp [h.jacobi h₁ hx hy, ex, ey]))
  have lift : ∀ (w : Y) {x}, π x ∈ N →
      ∃ y a, π y ∈ N ∧ q ⁅x₁, y⁆ = 0 ∧ π a = 1 ∧ w * y * w⁻¹ = a * x := fun w x hx => by
    have hx' := conj w⁻¹ hx
    obtain ⟨m, hm⟩ := h.exists_commutator_first (u := 0) (v := 0) h₁ h₂ reg (by simp [e]) hx'
    obtain ⟨a, ha, rfl⟩ := surj m
    refine ⟨a * (w⁻¹ * x * w⁻¹⁻¹), w * a * w⁻¹, by rwa [π.map_mul, ha, one_mul], ?_, by simp [ha],
      by group⟩
    rw [h.commutator_mul_right h₁ hx' ha, hm]
    simp
  have shift : ∀ w, ∃! m : M, ∀ x, π x ∈ N → q ⁅x₁, x⁆ = 0 →
      q ⁅x₁, w * x * w⁻¹⁆ = d (π x₁) • d (π (w * x * w⁻¹)) • m := fun w => by
    obtain ⟨y₁, a₁, hy₁, e₁, ha₁, c₁⟩ := lift w h₁
    obtain ⟨y₂, a₂, hy₂, e₂, ha₂, c₂⟩ := lift w h₂
    refine existsUnique_of_exists_of_unique ?_ fun m m' hm hm' => ?_
    · have := comm w hy₁ hy₂ e₁ e₂
      rw [c₁, c₂, h.commutator_mul_mul h₁ h₂ ha₁ ha₂, e, zero_add, sub_eq_zero] at this
      obtain ⟨m, hm⟩ := reg.second _ _ this
      refine ⟨m, fun x hx ex => ?_⟩
      have := comm w hy₁ hx e₁ ex
      rwa [c₁, h.commutator_mul_left h₁ (conj w hx) ha₁, hm, sub_eq_zero, smul_comm] at this
    · have := (hm _ hy₁ e₁).symm.trans (hm' _ hy₁ e₁)
      rw [c₁, π.map_mul, ha₁, one_mul] at this
      exact reg.first (reg.first this)
  choose D hD uniq using shift
  have assoc : ∀ a w x : Y, a * w * x * (a * w)⁻¹ = a * (w * x * w⁻¹) * a⁻¹ := fun _ _ _ => by group
  refine ⟨D, fun a w ha => (uniq _ _ fun x hx ex => ?_).symm,
    fun w w' hw hw' => (uniq _ _ fun x hx ex => ?_).symm⟩
  · have : π (a * (w * x * w⁻¹) * a⁻¹) = π (w * x * w⁻¹) := by simp [ha]
    rw [assoc, h.commutator_conj_right h₁ (conj w hx) ha, hD w x hx ex, this]
    module
  · rw [assoc, hD w _ (conj w' hx) (by simp [hD w' x hx ex, hw']), hw]

theorem exists_complement (e : q ⁅x₁, x₂⁆ = d (π x₁) • u + d (π x₂) • v) :
    ∃ D : Y → M, (∀ a w, π a = 1 → D (a * w) = D w - q a) ∧
      ∀ w w', D w = 0 → D w' = 0 → D (w * w') = 0 := by
  obtain ⟨a, ha, ea⟩ := surj v
  obtain ⟨b, hb, eb⟩ := surj (-u)
  refine h.exists_complement_of_commute (x₁ := a * x₁) (x₂ := b * x₂) (by simpa [ha]) (by simpa [hb])
    (by simpa [ha, hb]) surj normal ?_
  rw [h.commutator_mul_mul h₁ h₂ ha hb, e, ea, eb]
  module

end IsKernelMap

end MainClauses.AnabelianReciprocity.Tower.Unique
