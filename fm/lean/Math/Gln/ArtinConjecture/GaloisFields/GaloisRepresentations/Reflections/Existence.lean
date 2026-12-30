import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.AnticyclotomicExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Preliminaries.InvariantHomomorphism
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.RestrictionSurjective

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.ReflectionExistence
open ArtinGalois.Data DworkFamily.St ArtinGaloisProofs.b1_b23

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem lift (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) {σ : AbsGaloisRat} (hσ : σ ∈ Gal d9.F) :
    ∃ a ∈ Gal d10.Ω, ∀ x ∈ d9.K ⊔ d6.Mt, a x = σ x := by
  obtain ⟨a, ha, b, hb, e⟩ := gal_eq_mul (F_le d9) d10.hΩ.1 d10.hΩ.2.2.2.2.1 d10.hΩ.2.1 (inv_mem hσ)
  refine ⟨b⁻¹, inv_mem hb, fun x hx => ?_⟩
  have hσ' : σ = b⁻¹ * a⁻¹ := by rw [← mul_inv_rev, ← e, inv_inv]
  rw [hσ']
  show b⁻¹ x = b⁻¹ (a⁻¹ x)
  rw [gal_mem.mp (inv_mem ha) x hx]

theorem mem_of_fix {k : Fld} {x : Qb} (h : ∀ g ∈ Gal k, g x = x) : x ∈ k := by
  have : x ∈ IntermediateField.fixedField (Gal k) := fun g => h g.1 g.2
  rwa [Gal, InfiniteGalois.fixedField_fixingSubgroup] at this

theorem sqrt_l1_mem_dihedralField (d6 : I6 d5) : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d6.Mt :=
  mem_of_fix fun g hg => (quad_one_iff _ _).mp ((d6.hMt g).mp hg).2.2

theorem refl_exists (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) : ∃ g, Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g := by
  obtain ⟨σ4, hσ4, -, hω⟩ := d6.onto 0 (-1) (Or.inr rfl)
  obtain ⟨g, hg, hL, hk, hcy, hM⟩ := ArtinGalois.BNodes6.i9Onto_holds p d1 d2 d3 d4 d5 d6 d7 d8 d9 1 (one_mem _) 1 1
    (one_mem _) σ4 hσ4
  obtain ⟨a, ha, hag⟩ := lift d9 d10 hg
  have hgK : g ∈ Gal d9.K := by
    simp only [I9.K, Kf, gal_sup]
    exact ⟨⟨⟨gal_mem.mpr hL, gal_mem.mpr hk⟩, hg⟩, gal_mem.mpr hcy⟩
  refine ⟨a, gal_anti d10.hΩ.1 ha, gal_sup.mpr ⟨gal_mem.mpr fun x hx => ?_, ha⟩, ?_⟩
  · rw [hag x (le_sup_left (b := d6.Mt) hx)]; exact gal_mem.mp hgK x hx
  · have h1 : a (ArtinGalois.Data.sq (d2.l1 : ℚ)) = σ4 (ArtinGalois.Data.sq (d2.l1 : ℚ)) := by
      rw [hag _ (le_sup_right (a := d9.K) (sqrt_l1_mem_dihedralField d6)), hM _ (sqrt_l1_mem_dihedralField d6)]
    have h2 : σ4 (ArtinGalois.Data.sq (d2.l1 : ℚ)) ≠ ArtinGalois.Data.sq (d2.l1 : ℚ) := by
      intro h; have := (quad_one_iff _ _).mpr h; unfold I2.ω at hω; rw [this] at hω; norm_num at hω
    unfold I2.ω quad
    rw [if_neg (by rw [h1]; exact h2)]

end ArtinGaloisProofs.ReflectionExistence
