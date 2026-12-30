import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.GroundField
set_option autoImplicit false
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)
open ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.F0_join
section
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem kkp_sup_le_F (d9 : I9 d8) : d7.frakKPlus ⊔ d1.Q' ≤ d9.F := tower_le d9.tower

theorem field_le_largerField : d2.kp ≤ d7.frakKPlus := le_trans d7.st2.1.1 le_sup_left

theorem kPlus_le_F_signCharacter (d9 : I9 d8) : d2.kp ≤ d9.F := le_trans (le_trans field_le_largerField le_sup_left) (kkp_sup_le_F d9)

theorem Q_le_F (d9 : I9 d8) : d1.Q' ≤ d9.F := le_trans le_sup_right (kkp_sup_le_F d9)

theorem mem_gal_sup_iff_cocycle_eq_zero {F' : Fld} (h : d2.kp ≤ F') (g : AbsGaloisRat) : g ∈ Gal (F' ⊔ d6.M) ↔ g ∈ Gal F' ∧ d6.c g = 0 := by
  rw [gal_sup, Subgroup.mem_inf, d6.hM]
  exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, gal_anti h a, b⟩⟩

theorem hMt_sup {F' : Fld} (h : d2.kp ≤ F') (g : AbsGaloisRat) :
    g ∈ Gal (F' ⊔ d6.Mt) ↔ g ∈ Gal F' ∧ d6.c g = 0 ∧ d2.ω g = 1 := by
  rw [gal_sup, Subgroup.mem_inf, d6.hMt]
  exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, gal_anti h a, b⟩⟩

theorem cocyc_sup {F' : Fld} (h : d2.kp ≤ F') : ∀ a ∈ Gal F', ∀ b ∈ Gal F',
    d6.c (a * b) = d6.c a + (d2.ω a : ZMod p) * d6.c b :=
  fun a ha b hb => d6.cocyc a (gal_anti h ha) b (gal_anti h hb)

theorem ω_mul (a b : AbsGaloisRat) : d2.ω (a * b) = d2.ω a * d2.ω b := quad_mul _ a b

theorem omega_eq_one_or_neg_one (g : AbsGaloisRat) : d2.ω g = 1 ∨ d2.ω g = -1 := quad_eq_one_or_neg_one _ g

end
end ArtinGaloisProofs.F0_join
