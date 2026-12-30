import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.DiagonalRatios
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TorusConjugationUnipotent
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem avg {G V : Type} [Monoid G] [AddCommGroup V] [Module ℂ V] (S : Set G) (h1 : (1 : G) ∈ S)
    (ρ : G → V →ₗ[ℂ] V) (χ : G → ℂ) (hmul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S)
    (hρ : ∀ g ∈ S, ∀ h ∈ S, ρ (g * h) = ρ g ∘ₗ ρ h) (hinj : ∀ g ∈ S, Function.Injective (ρ g))
    (hfin : (ρ '' S).Finite) (φ : V →ₗ[ℂ] ℂ) (w0 : V) (hw0 : φ w0 ≠ 0)
    (hφ : ∀ g ∈ S, ∀ v, φ (ρ g v) = χ g * φ v) (hχ : ∀ g ∈ S, χ g ≠ 0) :
    ∃ a : V, a ≠ 0 ∧ ∀ g ∈ S, ρ g a = χ g • a := by
  set H := hfin.toFinset
  let c : (V →ₗ[ℂ] V) → ℂ := fun A => φ (A w0) / φ w0
  have hc : ∀ g ∈ S, c (ρ g) = χ g := fun g hg => by simp only [c, hφ g hg]; field_simp
  have hmemH : ∀ A, A ∈ H ↔ ∃ g ∈ S, ρ g = A := fun A => by simp [H]
  refine ⟨∑ A ∈ H, (c A)⁻¹ • A w0, ?_, fun g hg => ?_⟩
  · intro h0
    have : φ (∑ A ∈ H, (c A)⁻¹ • A w0) = (H.card : ℂ) * φ w0 := by
      rw [map_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A hA => ?_
      obtain ⟨g, hg, rfl⟩ := (hmemH A).1 hA
      rw [map_smul, smul_eq_mul, hφ g hg, hc g hg, Nat.cast_one, one_mul, ← mul_assoc,
        inv_mul_cancel₀ (hχ g hg), one_mul]
    rw [h0, map_zero] at this
    have hpos : 0 < H.card := Finset.card_pos.2 ⟨ρ 1, (hmemH _).2 ⟨1, h1, rfl⟩⟩
    exact hw0 ((mul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast hpos.ne'))
  · set f : (V →ₗ[ℂ] V) → (V →ₗ[ℂ] V) := fun A => ρ g ∘ₗ A
    have hfH : ∀ A ∈ H, f A ∈ H := fun A hA => by
      obtain ⟨h, hh, rfl⟩ := (hmemH A).1 hA
      exact (hmemH _).2 ⟨g * h, hmul g hg h hh, hρ g hg h hh⟩
    have hfinj : Set.InjOn f H := fun A _ B _ hAB => by
      ext v; exact hinj g hg (LinearMap.congr_fun hAB v)
    have himg : H.image f = H := Finset.eq_of_subset_of_card_le (fun B hB => by
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB; exact hfH A hA)
      (by rw [Finset.card_image_of_injOn hfinj])
    have hcf : ∀ A ∈ H, c (f A) = χ g * c A := fun A hA => by
      obtain ⟨h, hh, rfl⟩ := (hmemH A).1 hA
      simp only [c, f, LinearMap.comp_apply, hφ g hg]; ring
    conv_rhs => rw [← himg, Finset.sum_image hfinj, Finset.smul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨h, hh, rfl⟩ := (hmemH A).1 hA
    rw [hcf _ hA, hc h hh, map_smul, smul_smul]
    simp only [f, LinearMap.comp_apply]
    congr 1
    field_simp [hχ g hg, hχ h hh]

def IntegralUnitriangularSet (x : LocalCorrespondence.LF) (n : ℕ) : Set (x.G n) :=
  {g | g.val.BlockTriangular id ∧ (∀ i, g.val i i = 1) ∧ ∀ i j, ‖g.val i j‖ ≤ 1}

theorem mem_integralLinearSubgroup_of_integralUnitriangular {g : x.G n} (hg : g ∈ IntegralUnitriangularSet x n) : g ∈ IntegralLinearSubgroup x n := mem_integralLinearSubgroup_of_unitriangular g hg.1 hg.2.1 hg.2.2

theorem mul_mem_integralUnitriangularSet {g h : x.G n} (hg : g ∈ IntegralUnitriangularSet x n) (hh : h ∈ IntegralUnitriangularSet x n) : g * h ∈ IntegralUnitriangularSet x n := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [Units.val_mul]; exact hg.1.mul hh.1
  · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hg.2.1, hh.2.1, one_mul]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hl | hl
      · rw [hg.1 hl, zero_mul]
      · rw [hh.1 hl, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [Units.val_mul]; exact int_mul hg.2.2 hh.2.2

theorem one_mem_integralUnitriangularSet : (1 : x.G n) ∈ IntegralUnitriangularSet x n := by
  refine ⟨fun i j hij => ?_, fun i => by simp, fun i j => ?_⟩
  · have : i ≠ j := fun h' => by subst h'; exact lt_irrefl _ hij
    simp [this]
  · by_cases h : i = j
    · subst h; simp
    · simp [h]

end ArtinGaloisProofs.TorusConjugationUnipotent
