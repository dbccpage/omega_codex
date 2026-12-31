import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfC
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]

theorem fd1 (u : PadicAlgCl p) : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {u}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic u).isIntegral

def ContinuousCoefficientAlgebra (p : ℕ) [Fact p.Prime] (H : Set G) : Subalgebra (PadicAlgCl p) (G → PadicAlgCl p) where
  carrier := {f | Continuous f ∧ (∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧ ∀ g, f g ∈ E) ∧
    ∀ g ∈ H, f g = f 1}
  mul_mem' := by
    rintro f f' ⟨a, ⟨E, b, c⟩, d⟩ ⟨a', ⟨E', b', c'⟩, d'⟩
    exact ⟨a.mul a', ⟨E ⊔ E', inferInstance, fun g => mul_mem (le_sup_left (a := E) (c g)) (le_sup_right (b := E') (c' g))⟩,
      fun g hg => by simp [d g hg, d' g hg]⟩
  add_mem' := by
    rintro f f' ⟨a, ⟨E, b, c⟩, d⟩ ⟨a', ⟨E', b', c'⟩, d'⟩
    exact ⟨a.add a', ⟨E ⊔ E', inferInstance, fun g => add_mem (le_sup_left (a := E) (c g)) (le_sup_right (b := E') (c' g))⟩,
      fun g hg => by simp [d g hg, d' g hg]⟩
  algebraMap_mem' := fun u => ⟨continuous_const, ⟨_, fd1 u, fun _ => IntermediateField.mem_adjoin_simple_self _ u⟩, fun _ _ => rfl⟩

theorem common {H : Set G} {ι : Type} [Finite ι] (f : ι → G → PadicAlgCl p) (h : ∀ i, f i ∈ ContinuousCoefficientAlgebra p H) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧ ∀ i g, f i g ∈ E := by
  choose E a b using fun i => (h i).2.1
  exact ⟨⨆ i, E i, inferInstance, fun i g => le_iSup E i (b i g)⟩

theorem cpt (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (hE : FiniteDimensional ℚ_[p] E) :
    IsCompact {y : PadicAlgCl p | y ∈ E ∧ ‖y‖ ≤ 1} := by
  have : FiniteDimensional ℚ_[p] E.toSubalgebra.toSubmodule := hE
  have := FiniteDimensional.proper ℚ_[p] E.toSubalgebra.toSubmodule
  have h := (isCompact_closedBall (0 : E.toSubalgebra.toSubmodule) 1).image continuous_subtype_val
  convert h using 1
  ext y
  constructor
  · rintro ⟨a, b⟩; exact ⟨⟨y, a⟩, by simpa using b, rfl⟩
  · rintro ⟨y, a, rfl⟩; exact ⟨y.2, by simpa using a⟩

theorem proj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {C : Set Y} (hC : IsCompact C) {P : X → Y → Prop}
    (hP : IsClosed {z : X × Y | P z.1 z.2}) {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∃ y ∈ C, P x y) (x : X) :
    ∃ y ∈ C, P x y := by
  have := isCompact_iff_compactSpace.mp hC
  have h1 := isClosedMap_fst_of_compactSpace _ (hP.preimage (f := fun z : X × C => (z.1, z.2.1)) (by fun_prop))
  obtain ⟨z, hz, rfl⟩ := h1.closure_subset_iff.mpr (fun x hx => by
    obtain ⟨y, a, b⟩ := h x hx; exact ⟨(x, ⟨y, a⟩), b, rfl⟩) (hD x)
  exact ⟨z.2.1, z.2.2, hz⟩

theorem pw1 (v : PadicAlgCl p) (hv : ‖v‖ = 1) (k : ℕ) : ‖v ^ k - 1‖ ≤ ‖v - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : v ^ (k + 1) - 1 = v * (v ^ k - 1) + (v - 1) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rwa [norm_mul, hv, one_mul]

theorem pw2 (u : PadicAlgCl p) (hu : ‖u‖ = 1) (M a b : ℕ) (h : (a : ZMod M) = b) : ‖u ^ a - u ^ b‖ ≤ ‖u ^ M - 1‖ := by
  wlog hab : b ≤ a generalizing a b
  · rw [norm_sub_rev]; exact this b a h.symm (by omega)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp h.symm)
  have : u ^ a - u ^ b = u ^ b * ((u ^ M) ^ k - 1) := by
    rw [show a = b + M * k by omega]; ring
  rw [this, norm_mul, norm_pow, hu, one_pow, one_mul]
  exact pw1 _ (by rw [norm_pow, hu, one_pow]) k

theorem lc [IsTopologicalGroup G] {A : Type} [Group A] (f : G →* A) (h : IsOpen (f.ker : Set G)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' f.ker, h.preimage (by fun_prop), by simp, fun y hy => ?_⟩
  have : f (x⁻¹ * y) = 1 := hy
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

theorem unc : Uncountable ℤ_[p] := by
  by_contra h
  rw [not_uncountable_iff] at h
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed (f := fun x : ℤ_[p] => ({x} : Set ℤ_[p]))
    (fun _ => isClosed_singleton) (Set.iUnion_of_singleton _)
  obtain rfl : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one he (PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p]) |>.mpr dvd_rfl)
  have := hb (show y + (p : ℤ_[p]) ^ k ∈ _ by simpa [dist_eq_norm, -PadicInt.norm_p] using hk)
  simp [(Fact.out : p.Prime).ne_zero] at this
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfC
