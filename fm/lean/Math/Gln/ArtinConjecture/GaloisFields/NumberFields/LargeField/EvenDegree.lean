import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueExtensionProperties

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.EvenDegree
open ArtinGalois.Data DworkFamily.St IntermediateField Module

theorem fd_of_le {E F : Fld} [FiniteDimensional ℚ F] (h : E ≤ F) : FiniteDimensional ℚ E :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem int_over (K : Fld) (α : Qb) : IsIntegral K α :=
  IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R := ℚ) α)

theorem deg_le_two {kp s2 : Fld} [FiniteDimensional ℚ s2] (hle : kp ≤ s2)
    (hdeg : finrank ℚ s2 = 2 * finrank ℚ kp) {α : Qb} (hα : α ∈ s2) :
    finrank kp (kp⟮α⟯) ≤ 2 := by
  have h1 : (kp⟮α⟯).restrictScalars ℚ ≤ s2 := by
    have h0 : kp⟮α⟯ ≤ extendScalars hle := adjoin_simple_le_iff.mpr hα
    exact fun x hx => h0 hx
  have h2 := finrank_le_of_le_right h1
  have h3 : finrank ℚ ((kp⟮α⟯).restrictScalars ℚ) = finrank ℚ kp * finrank kp (kp⟮α⟯) :=
    (Module.finrank_mul_finrank ℚ kp (kp⟮α⟯)).symm
  have : FiniteDimensional ℚ kp := fd_of_le hle
  have hpos : 0 < finrank ℚ kp := Module.finrank_pos
  nlinarith

theorem natDegree_minpoly_le_of_le {kp A : Fld} (hkA : kp ≤ A) (α : Qb) :
    (minpoly A α).natDegree ≤ (minpoly kp α).natDegree := by
  set q := minpoly kp α
  let q' : Polynomial A := q.map (IntermediateField.inclusion hkA).toRingHom
  have hq' : Polynomial.aeval α q' = 0 := by
    have e : (algebraMap A Qb).comp (IntermediateField.inclusion hkA).toRingHom = algebraMap kp Qb := by
      ext x; rfl
    simp only [q', Polynomial.aeval_def, Polynomial.eval₂_map, e]
    exact minpoly.aeval kp α
  have hne : q' ≠ 0 := by
    simp only [q', ne_eq, Polynomial.map_eq_zero_iff (IntermediateField.inclusion hkA).injective]
    exact minpoly.ne_zero (int_over kp α)
  have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd A α hq') hne
  rwa [Polynomial.natDegree_map_eq_of_injective (IntermediateField.inclusion hkA).injective] at h

theorem two_dvd {kp s2 A F0 : Fld} [FiniteDimensional ℚ s2] [FiniteDimensional ℚ F0] (hle : kp ≤ s2)
    (hdeg : finrank ℚ s2 = 2 * finrank ℚ kp) (hkA : kp ≤ A) (hAF : A ≤ F0) (hsF : s2 ≤ F0)
    (hnot : ¬ s2 ≤ A) : 2 * finrank ℚ A ∣ finrank ℚ F0 := by
  obtain ⟨α, hα, hαA⟩ := Set.not_subset.mp hnot
  have hk := deg_le_two hle hdeg hα
  rw [adjoin.finrank (int_over kp α)] at hk
  have hA2 : finrank A (A⟮α⟯) ≤ 2 := by
    rw [adjoin.finrank (int_over A α)]; exact (natDegree_minpoly_le_of_le hkA α).trans hk
  have hA1 : finrank A (A⟮α⟯) ≠ 1 := by
    intro h1
    rw [IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff, mem_bot] at h1
    obtain ⟨x, hx⟩ := h1
    exact hαA (hx ▸ x.2)
  have hA0 : finrank A (A⟮α⟯) ≠ 0 := by
    have := adjoin.finiteDimensional (int_over A α)
    exact (Module.finrank_pos).ne'
  have heq : finrank A (A⟮α⟯) = 2 := by omega
  have h3 : finrank ℚ ((A⟮α⟯).restrictScalars ℚ) = finrank ℚ A * finrank A (A⟮α⟯) :=
    (Module.finrank_mul_finrank ℚ A (A⟮α⟯)).symm
  have h4 : (A⟮α⟯).restrictScalars ℚ ≤ F0 := by
    have h0 : A⟮α⟯ ≤ extendScalars hAF := adjoin_simple_le_iff.mpr (hsF hα)
    exact fun x hx => h0 hx
  have h5 := finrank_dvd_of_le_right h4
  rw [h3, heq, mul_comm] at h5
  exact h5

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7}

theorem s2_not_le (d7 : I7 d6) : ¬ d7.s2 ≤ d2.kp ⊔ d1.Q' := by
  intro hle
  obtain ⟨-, -, l, ⟨-, -, -, hU⟩, P, hP, g, hg, x, hx, hgx⟩ := d7.st2
  apply hgx
  have hkk : d2.k ≤ d2.k' := by unfold I2.k'; exact le_sup_left
  have hsub : d2.kp ⊔ d1.Q' ≤ (d1.L ⊔ d2.k' ⊔ d6.Mt) ⊔ cyc p :=
    sup_le ((ArtinGaloisProofs.RelativeIndexOrder.plusField_le_baseField (d2 := d2)).trans (hkk.trans (le_sup_right.trans (le_sup_left.trans le_sup_left))))
      (d1.le.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have := hU P hP.1 hP.2 g (Subgroup.mem_inf.mp hg).1 1 x (hsub (hle hx))
  simpa using this

theorem tower_mul {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld}
    (h : Tower p T T' Fs F0 m t) : ∀ i ≤ m, ∃ N, finrank ℚ (t i) = N * finrank ℚ (t 0) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨1, (one_mul _).symm⟩
  | succ n ih =>
    intro hn
    obtain ⟨N, hN⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨l, -, hl⟩ := (h.2 n hn).1.2.2.2.2.1
    exact ⟨l * N, by rw [hl, hN, mul_assoc]⟩

theorem even (d9 : I9 d8) : ∃ m, finrank ℚ d9.F = 2 * m * finrank ℚ (d2.kp ⊔ d1.Q' : Fld) := by
  have : FiniteDimensional ℚ d7.s2 := d7.st2.1.2.1
  have : FiniteDimensional ℚ d7.s3 := d7.st3.1.2.1
  have : FiniteDimensional ℚ d1.Q' := d1.fdQ
  have hle : d2.kp ≤ d7.s2 := d7.st2.1.1
  obtain ⟨c, hc⟩ := two_dvd (kp := d2.kp) (s2 := d7.s2) (A := d2.kp ⊔ d1.Q') (F0 := d7.s2 ⊔ d7.s3 ⊔ d1.Q')
    hle d7.deg2 le_sup_left (sup_le (hle.trans (le_sup_left.trans le_sup_left)) le_sup_right)
    (le_sup_left.trans le_sup_left) (s2_not_le d7)
  obtain ⟨N, hN⟩ := tower_mul d9.tower d9.m le_rfl
  have h0 : d9.t 0 = d7.s2 ⊔ d7.s3 ⊔ d1.Q' := d9.tower.1
  refine ⟨N * c, ?_⟩
  show finrank ℚ (d9.t d9.m) = _
  rw [hN, h0, hc]
  ring

end data
