import Mathlib
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.BoundedAbstractLattice

variable (O A : Type) [CommRing O] [CommRing A] [IsLocalRing A] [Algebra O A]

def IntegralResidueSubalgebra : Subalgebra O A where
  carrier := {a | ∃ o : O, a - algebraMap O A o ∈ maximalIdeal A}
  mul_mem' := by
    rintro a b ⟨o, ho⟩ ⟨o', ho'⟩
    refine ⟨o * o', ?_⟩
    have : a * b - algebraMap O A (o * o') = (a - algebraMap O A o) * b + algebraMap O A o * (b - algebraMap O A o') := by
      rw [map_mul]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ho) (Ideal.mul_mem_left _ _ ho')
  add_mem' := by
    rintro a b ⟨o, ho⟩ ⟨o', ho'⟩
    refine ⟨o + o', ?_⟩
    have : a + b - algebraMap O A (o + o') = (a - algebraMap O A o) + (b - algebraMap O A o') := by
      rw [map_add]; ring
    rw [this]; exact Ideal.add_mem _ ho ho'
  algebraMap_mem' o := ⟨o, by simp⟩

variable {O A}

theorem mem_integralResidueSubalgebra_iff {a : A} : a ∈ IntegralResidueSubalgebra O A ↔ ∃ o : O, a - algebraMap O A o ∈ maximalIdeal A := Iff.rfl

omit [IsLocalRing A] in
theorem isIntegral_of_nil {x : A} (h : IsNilpotent x) : IsIntegral O x := by
  obtain ⟨k, hk⟩ := h
  refine IsIntegral.of_pow (Nat.succ_pos k) ?_
  rw [pow_succ, hk, zero_mul]; exact isIntegral_zero

theorem isIntegral_of_mem_integralResidueSubalgebra (hnil : ∀ a ∈ maximalIdeal A, IsNilpotent a) {x : A} (hx : x ∈ IntegralResidueSubalgebra O A) : IsIntegral O x := by
  obtain ⟨o, ho⟩ := hx
  have : x = algebraMap O A o + (x - algebraMap O A o) := by ring
  rw [this]
  exact (isIntegral_algebraMap).add (isIntegral_of_nil (hnil _ ho))

theorem exists_lattice_of_bounded_family [IsNoetherianRing O] (hnil : ∀ a ∈ maximalIdeal A, IsNilpotent a) (q : O)
    {G ι : Type} [TopologicalSpace G] [Finite ι] (f : G → ι → ι → A) (M : Submodule O A) (hMfg : M.FG)
    (hM : ∀ x i j, f x i j ∈ M)
    (hcont : ∀ (n : ℕ) (x : G), ∀ᶠ x' in nhds x, ∀ i j, ∃ m ∈ M, f x' i j - f x i j = q ^ n • m)
    (hres : ∀ x, ∀ V ∈ nhds x, ∃ x' ∈ V, ∀ i j, f x' i j ∈ IntegralResidueSubalgebra O A)
    (hbd : ∃ c : ℕ, ∀ m ∈ M, q ^ c • m ∈ IntegralResidueSubalgebra O A) :
    ∃ B : Subalgebra O A, (Subalgebra.toSubmodule B).FG ∧ B ≤ IntegralResidueSubalgebra O A ∧ (∀ x i j, f x i j ∈ B) ∧
      ∀ (n : ℕ) (x : G), ∀ᶠ x' in nhds x, ∀ i j, ∃ b ∈ B, f x' i j - f x i j = q ^ n • b := by
  obtain ⟨c, hc⟩ := hbd
  have hfR : ∀ x i j, f x i j ∈ IntegralResidueSubalgebra O A := by
    intro x i j
    obtain ⟨x', hx', h'⟩ := hres x _ (hcont c x)
    obtain ⟨m, hm, e⟩ := hx' i j
    have : f x i j = f x' i j - q ^ c • m := by rw [← e]; ring
    rw [this]; exact Subalgebra.sub_mem _ (h' i j) (hc m hm)
  set M' : Submodule O A := M ⊓ Subalgebra.toSubmodule (IntegralResidueSubalgebra O A) with hM'
  have hM'fg : M'.FG := Submodule.FG.of_le hMfg inf_le_left
  obtain ⟨s, hs⟩ := hM'fg
  have hsR : ∀ x ∈ (s : Set A), x ∈ IntegralResidueSubalgebra O A := fun x hx => by
    have : x ∈ M' := hs ▸ Submodule.subset_span hx
    exact this.2
  refine ⟨Algebra.adjoin O (s : Set A), ?_, ?_, ?_, ?_⟩
  · exact fg_adjoin_of_finite s.finite_toSet fun x hx => isIntegral_of_mem_integralResidueSubalgebra hnil (hsR x hx)
  · exact Algebra.adjoin_le hsR
  · have hle : M' ≤ Subalgebra.toSubmodule (Algebra.adjoin O (s : Set A)) := hs ▸ Algebra.span_le_adjoin O _
    intro x i j
    exact hle ⟨hM x i j, hfR x i j⟩
  · intro n x
    have hle : M' ≤ Subalgebra.toSubmodule (Algebra.adjoin O (s : Set A)) := hs ▸ Algebra.span_le_adjoin O _
    filter_upwards [hcont (n + c) x] with x' hx' i j
    obtain ⟨m, hm, e⟩ := hx' i j
    refine ⟨q ^ c • m, hle ⟨M.smul_mem _ hm, hc m hm⟩, ?_⟩
    rw [e, smul_smul, pow_add]

end ArtinGaloisProofs.BoundedAbstractLattice
