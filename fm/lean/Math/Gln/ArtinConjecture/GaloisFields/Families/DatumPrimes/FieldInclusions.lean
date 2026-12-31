import Gln.ArtinConjecture.GaloisFields.Families.DatumPrimes.PlacesAndResidueCharacters
import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.FiniteDimension
import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.RootsOfUnity
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob cyc qN)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Kf LieOverSamePlace TotReal Ground)
noncomputable section
namespace ArtinGaloisProofs.F0K_dat
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem finiteDimensional_kkp (d7 : I7 d6) : FiniteDimensional ℚ d7.frakKPlus := by
  have := d7.st2.1.2.1; have := d7.st3.1.2.1; unfold ArtinGalois.Data.I7.frakKPlus; infer_instance

theorem finiteDimensional_kk (d7 : I7 d6) : FiniteDimensional ℚ d7.kk := by
  have := finiteDimensional_kkp d7; unfold ArtinGalois.Data.I7.kk; infer_instance

theorem finiteDimensional_F (d9 : I9 d8) : FiniteDimensional ℚ d9.F := by
  obtain ⟨h0, hs⟩ := d9.tower
  unfold ArtinGalois.Data.I9.F
  rcases Nat.eq_zero_or_pos d9.m with h | h
  · rw [h, h0]; have := finiteDimensional_kkp d7; have := d1.fdQ; infer_instance
  · have := (hs (d9.m - 1) (by omega)).1.2.1
    rwa [Nat.sub_add_cancel h] at this

theorem fd_ground {F Ω F' : Fld} [FiniteDimensional ℚ F] (h : Ground F Ω F') : FiniteDimensional ℚ F' := by
  obtain ⟨m, t, h0, hm, hs⟩ := h
  rcases Nat.eq_zero_or_pos m with hz | hz
  · subst hz; rw [← hm, h0]; infer_instance
  · obtain ⟨_, e, he⟩ := hs (m - 1) (by omega)
    have := he.2.1; rwa [Nat.sub_add_cancel hz, hm] at this

theorem fd_Kf (d7 : I7 d6) (F : Fld) [FiniteDimensional ℚ F] : FiniteDimensional ℚ (Kf d7 F) := by
  have := d1.fdL; have := ArtinGaloisProofs.F0J_mu.cyc_fd p (Fact.out : p.Prime).ne_zero; unfold Kf; infer_instance

theorem F_le_Kf (d7 : I7 d6) (F : Fld) : F ≤ Kf d7 F := le_sup_right.trans le_sup_left

theorem E_le_Kf (d7 : I7 d6) (F : Fld) : d2.E ≤ Kf d7 F := by
  unfold Kf ArtinGalois.Data.I2.k
  exact le_sup_left.trans (le_sup_left.trans (le_sup_right.trans (le_sup_left.trans le_sup_left)))

theorem Kf_le (d9 : I9 d8) (F : Fld) : Kf d7 F ≤ d9.K ⊔ F := by
  unfold ArtinGalois.Data.I9.K Kf
  refine sup_le (sup_le (sup_le ?_ ?_) le_sup_right) ?_
  · exact le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  · exact le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  · exact le_sup_right.trans le_sup_left

end ArtinGaloisProofs.F0K_dat
