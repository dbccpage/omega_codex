import Mathlib

namespace ArtinSoluble

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

structure IsBlock (τ φ : Module.End R V) (ℓ : V →ₗ[R] W) (X Y : R) : Prop where
  surj : Function.Surjective ℓ
  map_τ : ∀ v, ℓ (τ v) = (1 + X) • ℓ v
  map_φ : ∀ v, ℓ (φ v) = (1 - Y) • ℓ v
  ker_inj : ∀ v, ℓ v = 0 → φ v = v → v = 0
  ker_surj : ∀ v, ℓ v = 0 → ∃ u, ℓ u = 0 ∧ φ u - u = v

abbrev IsLine (τ φ : Module.End R V) (ℓ : V →ₗ[R] R) : Prop := IsBlock τ φ ℓ 0 0

namespace IsBlock

variable {τ φ : Module.End R V} {ℓ : V →ₗ[R] W} {X Y : R}

theorem map_τ_zero (b : IsBlock τ φ ℓ 0 Y) (v : V) : ℓ (τ v) = ℓ v := by simpa using b.map_τ v

theorem map_φ_zero (b : IsBlock τ φ ℓ X 0) (v : V) : ℓ (φ v) = ℓ v := by simpa using b.map_φ v

theorem of_bijective (e : W →ₗ[R] V) (he : ∀ w, ℓ (e w) = w) (hτ : ∀ v, ℓ (τ v) = (1 + X) • ℓ v)
    (hφ : ∀ v, ℓ (φ v) = (1 - Y) • ℓ v) (hu : Function.Bijective ⇑(φ - 1 + (1 + Y) • e ∘ₗ ℓ)) :
    IsBlock τ φ ℓ X Y where
  surj w := ⟨e w, he w⟩
  map_τ := hτ
  map_φ := hφ
  ker_inj v h1 h2 := hu.1 (by simp [h1, h2])
  ker_surj v h := by
    obtain ⟨u, rfl⟩ := hu.2 v
    have h0 : ℓ u = 0 := by
      rw [← h]; simp [hφ, he]; module
    exact ⟨u, h0, by simp [h0]⟩

theorem bijective (b : IsBlock τ φ ℓ X Y) (e : W →ₗ[R] V) (he : ∀ w, ℓ (e w) = w) :
    Function.Bijective ⇑(φ - 1 + (1 + Y) • e ∘ₗ ℓ) := by
  have key : ∀ u, ℓ ((φ - 1 + (1 + Y) • e ∘ₗ ℓ) u) = ℓ u := fun u => by
    simp [b.map_φ, he]; module
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : ℓ u = 0 := by rw [← key, hu, map_zero]
    exact b.ker_inj u h0 (by simpa [h0, sub_eq_zero] using hu)
  · intro v
    obtain ⟨u, h0, hu⟩ := b.ker_surj (v - (φ - 1 + (1 + Y) • e ∘ₗ ℓ) v) (by rw [map_sub, key, sub_self])
    refine ⟨u + v, ?_⟩
    rw [map_add, ← eq_sub_iff_add_eq, ← hu]
    simp [h0]

theorem exists_fixed (b : IsBlock τ φ ℓ X 0) (w : W) : ∃ v, ℓ v = w ∧ φ v = v := by
  obtain ⟨v, rfl⟩ := b.surj w
  obtain ⟨u, h0, hu⟩ := b.ker_surj (φ v - v) (by simp [b.map_φ_zero])
  refine ⟨v - u, by simp [h0], ?_⟩
  rw [map_sub, sub_eq_sub_iff_sub_eq_sub, hu]

theorem fixed_ext (b : IsBlock τ φ ℓ X Y) {u v : V} (hu : φ u = u) (hv : φ v = v) (h : ℓ u = ℓ v) : u = v :=
  sub_eq_zero.1 (b.ker_inj _ (by simp [h]) (by simp [hu, hv]))

noncomputable def sect (b : IsBlock τ φ ℓ X 0) : W →ₗ[R] V where
  toFun w := (b.exists_fixed w).choose
  map_add' u v := by
    have h := fun w => (b.exists_fixed w).choose_spec
    exact b.fixed_ext (h _).2 (by rw [map_add, (h u).2, (h v).2]) (by rw [map_add, (h _).1, (h u).1, (h v).1])
  map_smul' a v := by
    have h := fun w => (b.exists_fixed w).choose_spec
    exact b.fixed_ext (h _).2 (by rw [map_smul, (h v).2]) (by rw [map_smul, (h _).1, (h v).1]; rfl)

@[simp] theorem apply_sect (b : IsBlock τ φ ℓ X 0) (w : W) : ℓ (b.sect w) = w :=
  (b.exists_fixed w).choose_spec.1

@[simp] theorem φ_sect (b : IsBlock τ φ ℓ X 0) (w : W) : φ (b.sect w) = b.sect w :=
  (b.exists_fixed w).choose_spec.2

theorem τ_sect (b : IsBlock τ φ ℓ X 0) (hc : Commute τ φ) (w : W) : τ (b.sect w) = (1 + X) • b.sect w :=
  b.fixed_ext (by rw [← Module.End.mul_apply, ← hc.eq]; simp) (by simp) (by simp [b.map_τ])

theorem map_rel (b : IsBlock τ φ ℓ X Y) (s f : V) : ℓ ((τ f - f) - (φ s - s)) = X • ℓ f + Y • ℓ s := by
  simp only [map_sub, b.map_τ, b.map_φ]; module

theorem exists_coboundary (b : IsBlock τ φ ℓ X Y) (hc : Commute τ φ) {s f : V} (h : τ f - f = φ s - s) (a : W)
    (hs : ℓ s = X • a) (hf : ℓ f = -(Y • a)) : ∃ v, ℓ v = a ∧ τ v - v = s ∧ φ v - v = f := by
  obtain ⟨v, rfl⟩ := b.surj a
  obtain ⟨u, h0, hu⟩ := b.ker_surj (f - (φ v - v)) (by simp only [map_sub, b.map_φ, hf]; module)
  have h1 : φ (v + u) - (v + u) = f := by rw [map_add, add_sub_add_comm, hu]; abel
  have h2 : ℓ (v + u) = ℓ v := by simp [h0]
  refine ⟨v + u, h2, ?_, h1⟩
  generalize v + u = x at h1 h2
  refine sub_eq_zero.1 (b.ker_inj _ (by simp only [map_sub, b.map_τ, hs, h2]; module) ?_)
  have h3 : φ (τ x) = τ (φ x) := congrArg (· x) hc.eq.symm
  subst h1
  simp only [map_sub, h3] at h ⊢
  linear_combination (norm := abel) h

theorem eq_zero_of_s (b : IsBlock τ φ ℓ X Y) {s f : V} (h : τ f - f = φ s - s) (hτ : τ f = f) (hs : ℓ s = 0) :
    s = 0 :=
  b.ker_inj s hs (by rw [← sub_eq_zero, ← h, hτ, sub_self])

theorem congr {V' : Type*} [AddCommGroup V'] [Module R V'] (b : IsBlock τ φ ℓ X Y) (g : V' ≃ₗ[R] V)
    {τ' φ' : Module.End R V'} (hτ : ∀ v, g (τ' v) = τ (g v)) (hφ : ∀ v, g (φ' v) = φ (g v)) :
    IsBlock τ' φ' (ℓ ∘ₗ g.toLinearMap) X Y where
  surj := b.surj.comp g.surjective
  map_τ v := by simp [hτ, b.map_τ]
  map_φ v := by simp [hφ, b.map_φ]
  ker_inj v h1 h2 := g.map_eq_zero_iff.1 (b.ker_inj _ h1 (by rw [← hφ, h2]))
  ker_surj v h := by
    obtain ⟨u, h0, hu⟩ := b.ker_surj _ h
    exact ⟨g.symm u, by simpa using h0, g.injective (by simpa [hφ] using hu)⟩

theorem smul (b : IsBlock τ φ ℓ X Y) {a : R} (ha : IsUnit a) : IsBlock τ φ (a • ℓ) X Y where
  surj w := by
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨v, hv⟩ := b.surj (((a⁻¹ : Rˣ) : R) • w)
    exact ⟨v, by simp [hv, smul_smul]⟩
  map_τ v := by simp only [LinearMap.smul_apply, b.map_τ]; module
  map_φ v := by simp only [LinearMap.smul_apply, b.map_φ]; module
  ker_inj v h := b.ker_inj v (ha.smul_eq_zero.1 h)
  ker_surj v h := by
    obtain ⟨u, h0, hu⟩ := b.ker_surj v (ha.smul_eq_zero.1 h)
    exact ⟨u, by simp [h0], hu⟩

theorem of_scalar (hℓ : Function.Bijective ℓ) (hτ : ∀ v, τ v = (1 + X) • v) (hφ : ∀ v, φ v = (1 - Y) • v) :
    IsBlock τ φ ℓ X Y where
  surj := hℓ.2
  map_τ v := by simp [hτ]
  map_φ v := by simp [hφ]
  ker_inj v h _ := hℓ.1 (by simp [h])
  ker_surj v h := ⟨0, by simp, hℓ.1 (by simp [h])⟩

end IsBlock

end ArtinSoluble
