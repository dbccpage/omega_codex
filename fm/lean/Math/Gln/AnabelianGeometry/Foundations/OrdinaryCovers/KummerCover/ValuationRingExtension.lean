import Mathlib

noncomputable section

namespace PadicSections
namespace Z

theorem exists_valuationSubring_lying_over {F F' : Type*} [Field F] [Field F'] [Algebra F F'] (A : ValuationSubring F) :
    ∃ B : ValuationSubring F', ∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A := by
  obtain ⟨B, hle, hloc⟩ := (A.toLocalSubring.map (algebraMap F F')).exists_le_valuationSubring
  refine ⟨B, fun a => ⟨fun haB => ?_, fun ha => hle ⟨a, ha, rfl⟩⟩⟩
  by_contra ha
  have ha0 : a ≠ 0 := by rintro rfl; exact ha A.zero_mem
  have hai : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left ha
  let u : (A.toLocalSubring.map (algebraMap F F')).toSubring :=
    ⟨algebraMap F F' a⁻¹, ⟨a⁻¹, hai, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle u) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap F F' a, haB⟩ ?_
    apply Subtype.ext
    show algebraMap F F' a⁻¹ * algebraMap F F' a = 1
    rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
  obtain ⟨w, hw⟩ := (isUnit_of_map_unit _ _ hu).exists_left_inv
  have hw' : (w : F') * algebraMap F F' a⁻¹ = 1 := congrArg Subtype.val hw
  have hwa : (w : F') = algebraMap F F' a := by
    rw [map_inv₀] at hw'
    have h0 : algebraMap F F' a ≠ 0 := by simpa using ha0
    field_simp at hw'
    exact hw'
  obtain ⟨b, hb, hba⟩ := w.2
  rw [hwa] at hba
  have : b = a := (algebraMap F F').injective hba
  exact ha (this ▸ hb)

theorem exists_residueField_map {F F' Fb : Type*} [Field F] [Field F'] [Field Fb] [Algebra F F']
    (A : ValuationSubring F) (res : A →+* Fb) (hsurj : Function.Surjective res)
    (hres0 : ∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1) (B : ValuationSubring F')
    (hB : ∀ a : F, algebraMap F F' a ∈ B ↔ a ∈ A) :
    ∃ ι : Fb →+* IsLocalRing.ResidueField B, ∀ (a : F) (ha : a ∈ A) (ha' : algebraMap F F' a ∈ B),
      ι (res ⟨a, ha⟩) = IsLocalRing.residue B ⟨algebraMap F F' a, ha'⟩ := by
  let ψ : A →+* B :=
    { toFun := fun a => ⟨algebraMap F F' a, (hB _).2 a.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  let φ : A →+* IsLocalRing.ResidueField B := (IsLocalRing.residue B).comp ψ
  have hker : RingHom.ker res ≤ RingHom.ker φ := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    have hlt := (hres0 a).1 ha
    show IsLocalRing.residue B (ψ a) = 0
    rw [IsLocalRing.residue_eq_zero_iff, B.valuation_lt_one_iff]
    show B.valuation (algebraMap F F' (a : F)) < 1
    by_contra h
    push_neg at h
    have ha0 : (a : F) ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero] at h; exact absurd h (not_le.2 zero_lt_one)
    have h1 : B.valuation (algebraMap F F' (a : F)) = 1 :=
      le_antisymm ((B.valuation_le_one_iff _).2 ((hB _).2 a.2)) h
    have hi : (a : F)⁻¹ ∈ A := by
      rw [← hB, ← B.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
    have := (A.valuation_le_one_iff _).2 hi
    rw [map_inv₀] at this
    have h2 : (1 : _) ≤ A.valuation (a : F) := by
      have hne : A.valuation (a : F) ≠ 0 := by simpa using ha0
      exact (inv_le_one₀ (zero_lt_iff.2 hne)).mp this
    exact absurd hlt (not_lt.2 h2)
  refine ⟨(res.liftOfSurjective hsurj) ⟨φ, hker⟩, fun a ha ha' => ?_⟩
  rw [RingHom.liftOfSurjective_comp_apply]
  rfl

end Z
end PadicSections
