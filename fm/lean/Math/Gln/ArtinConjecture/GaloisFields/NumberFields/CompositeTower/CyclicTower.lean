import Gln.ArtinConjecture.GaloisFields.NumberFields.CompositeTower.StepLifting
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueExtensionProperties

set_option autoImplicit false

open scoped NumberField
open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.CyclicTowerSteps

def tw (X0 Mt s2 s3 : Fld) (u : ℕ → Fld) : ℕ → Fld
  | 0 => X0
  | 1 => Mt ⊔ X0
  | 2 => s2 ⊔ (Mt ⊔ X0)
  | (j + 3) => u j ⊔ (s3 ⊔ (s2 ⊔ (Mt ⊔ X0)))

theorem tower_ge {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld}
    (h : Tower p T T' Fs F0 m t) : ∀ i, i ≤ m → F0 ≤ t i
  | 0, _ => by rw [h.1]
  | i + 1, hi => (tower_ge h i (by omega)).trans (h.2 i (by omega)).1.1

theorem tower_fd {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld}
    (h : Tower p T T' Fs F0 m t) (h0 : FiniteDimensional ℚ F0) : ∀ i, i ≤ m → FiniteDimensional ℚ (t i)
  | 0, _ => by rw [h.1]; exact h0
  | i + 1, hi => (h.2 i (by omega)).1.2.1

theorem inertia_le_gal_of_new_prime {p : ℕ} {T T'' : Finset ℕ} {A Fs : Fld} {l : ℕ} (h : A ≤ Fs) (hn : New p T T'' Fs l)
    {P : Ideal Zb} (hP : Over l P) : Ine P ≤ Gal A :=
  unr_le (unr_mono (h.trans le_sup_left) hn.2.2.2) hP

theorem lat_eq {α : Type} [Lattice α] {K0 k k' Mt s2 s3 F : α} (hk : k ≤ k') (hk' : k' ≤ k ⊔ Mt)
    (h2 : s2 ≤ F) (h3 : s3 ≤ F) : F ⊔ (s3 ⊔ (s2 ⊔ (Mt ⊔ (K0 ⊔ k')))) = K0 ⊔ k ⊔ F ⊔ Mt := by
  apply le_antisymm
  · refine sup_le (le_sup_of_le_left le_sup_right) (sup_le (le_sup_of_le_left (le_sup_of_le_right h3))
      (sup_le (le_sup_of_le_left (le_sup_of_le_right h2)) (sup_le le_sup_right (sup_le ?_ ?_))))
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
    · exact hk'.trans (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_right)) le_sup_right)
  · refine sup_le (sup_le (sup_le ?_ ?_) le_sup_left) ?_
    · exact le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))
    · exact le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (hk.trans le_sup_right))))
    · exact le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))

set_option maxHeartbeats 800000 in
theorem cyc_tower {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
    {d6 : I6 d5} (h6 : d6.Claims) (d7 : I7 d6) {d8 : I8 d7} (d9 : I9 d8) (K0 : Fld) (hQ : d1.Q' ≤ K0)
    (hfd : FiniteDimensional ℚ (K0 ⊔ d2.k' : Fld)) (T' : Finset ℕ) (hT : ∀ l, l.Prime → l ∈ T' → l ∈ d5.T')
    (hK : ∀ l, l.Prime → l ∉ d5.T' → UnrIn (K0 ⊔ d2.k') l) :
    ∃ m t, 0 < m ∧ ArtinGalois.BEnd.CycTower d5.T T' (K0 ⊔ d2.k') m t ∧ t m = K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := by
  obtain ⟨st6, -, -⟩ := h6
  set X0 : Fld := K0 ⊔ d2.k' with hX0
  have hk : d2.k ≤ d2.k' := by unfold I2.k'; exact le_sup_left
  have hl1 : sqrtF (d2.l1 : ℚ) ≤ d2.k' := by unfold I2.k'; exact le_sup_right
  have hkp : d2.kp ≤ d2.k' := ArtinGaloisProofs.RelativeIndexOrder.plusField_le_baseField.trans hk
  have hNK : ∀ l, l.Prime → l ∉ d5.T' → ∀ P, Over l P → Ine P ≤ Gal X0 :=
    fun l h1 h2 P hP => unr_le (hK l h1 h2) hP
  have fM : FiniteDimensional ℚ d6.Mt := st6.1.2.1
  have f2 : FiniteDimensional ℚ d7.s2 := d7.st2.1.2.1
  have f3 : FiniteDimensional ℚ d7.s3 := d7.st3.1.2.1
  have fX1 : FiniteDimensional ℚ (d6.Mt ⊔ X0 : Fld) := inferInstance
  have fX2 : FiniteDimensional ℚ (d7.s2 ⊔ (d6.Mt ⊔ X0) : Fld) := inferInstance
  have fX3 : FiniteDimensional ℚ (d7.s3 ⊔ (d7.s2 ⊔ (d6.Mt ⊔ X0)) : Fld) := inferInstance
  have f0 : FiniteDimensional ℚ (d7.frakKPlus ⊔ d1.Q' : Fld) := by
    have := d1.fdQ; unfold I7.frakKPlus; infer_instance
  have fT := tower_fd d9.tower f0
  have s0 : IsCyclicTowerStep d5.T T' X0 (d6.Mt ⊔ X0) :=
    lift_step st6 ((sup_le hkp hl1).trans le_sup_right) hfd
      (fun l hn P hP => hNK l hn.1 hn.2.2.1 P hP) hT
  have s1 : IsCyclicTowerStep d5.T T' (d6.Mt ⊔ X0) (d7.s2 ⊔ (d6.Mt ⊔ X0)) :=
    lift_step d7.st2 (hkp.trans (le_sup_right.trans le_sup_right)) fX1
      (fun l hn P hP => by
        rw [gal_sup]; exact le_inf (inertia_le_gal_of_new_prime le_sup_right hn hP) (hNK l hn.1 hn.2.2.1 P hP)) hT
  have s2 : IsCyclicTowerStep d5.T T' (d7.s2 ⊔ (d6.Mt ⊔ X0)) (d7.s3 ⊔ (d7.s2 ⊔ (d6.Mt ⊔ X0))) :=
    lift_step d7.st3 (hkp.trans (le_sup_right.trans (le_sup_right.trans le_sup_right))) fX2
      (fun l hn P hP => by
        rw [gal_sup, gal_sup]
        exact le_inf (inertia_le_gal_of_new_prime le_sup_right hn hP)
          (le_inf (inertia_le_gal_of_new_prime (le_sup_right.trans le_sup_left) hn hP) (hNK l hn.1 hn.2.2.1 P hP))) hT
  set X3 : Fld := d7.s3 ⊔ (d7.s2 ⊔ (d6.Mt ⊔ X0)) with hX3
  have h0X3 : d9.t 0 ≤ X3 := by
    rw [d9.tower.1]; unfold I7.frakKPlus
    refine sup_le (sup_le (le_sup_left.trans le_sup_right) le_sup_left) ?_
    exact hQ.trans (le_sup_left.trans (le_sup_right.trans (le_sup_right.trans le_sup_right)))
  have hkkFs : d7.kk ≤ d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk := le_sup_right
  have hMFs : d6.Mt ≤ d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk := le_sup_right.trans le_sup_left
  have hs2kk : d7.s2 ≤ d7.kk := by unfold I7.kk I7.frakKPlus; exact le_sup_left.trans le_sup_right
  have hs3kk : d7.s3 ≤ d7.kk := by unfold I7.kk I7.frakKPlus; exact le_sup_right.trans le_sup_right
  have sj : ∀ j < d9.m, IsCyclicTowerStep d5.T T' (d9.t j ⊔ X3) (d9.t (j + 1) ⊔ X3) := by
    intro j hj
    have fj := fT j hj.le
    have hst := d9.tower.2 j hj
    have e : d9.t (j + 1) ⊔ (d9.t j ⊔ X3) = d9.t (j + 1) ⊔ X3 := by
      rw [← sup_assoc, sup_eq_left.2 hst.1.1]
    rw [← e]
    refine lift_step hst le_sup_left inferInstance (fun l hn P hP => ?_) hT
    have hn' : New p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.t j) l := hn
    rw [gal_sup, hX3, gal_sup, gal_sup, gal_sup]
    exact le_inf (inertia_le_gal_of_new_prime le_sup_right hn' hP)
      (le_inf (inertia_le_gal_of_new_prime (hs3kk.trans (hkkFs.trans le_sup_left)) hn' hP)
        (le_inf (inertia_le_gal_of_new_prime (hs2kk.trans (hkkFs.trans le_sup_left)) hn' hP)
          (le_inf (inertia_le_gal_of_new_prime (hMFs.trans le_sup_left) hn' hP) (hNK l hn.1 hn.2.2.1 P hP))))
  refine ⟨d9.m + 3, tw X0 d6.Mt d7.s2 d7.s3 d9.t, by omega, ⟨rfl, fun i hi => ?_⟩, ?_⟩
  · match i, hi with
    | 0, _ => exact s0
    | 1, _ => exact s1
    | 2, _ => 
      show IsCyclicTowerStep d5.T T' _ (d9.t 0 ⊔ X3)
      rw [sup_eq_right.2 h0X3]; exact s2
    | (j + 3), hj => exact sj j (by omega)
  · show d9.t d9.m ⊔ X3 = K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt
    have h0F : d7.frakKPlus ≤ d9.F := le_sup_left.trans (tower_ge d9.tower d9.m le_rfl)
    have hs2F : d7.s2 ≤ d9.F := (show d7.s2 ≤ d7.frakKPlus from le_sup_left).trans h0F
    have hs3F : d7.s3 ≤ d9.F := (show d7.s3 ≤ d7.frakKPlus from le_sup_right).trans h0F
    have hl1M : sqrtF (d2.l1 : ℚ) ≤ d6.Mt := le_sup_right.trans st6.1.1
    have hk' : d2.k' ≤ d2.k ⊔ d6.Mt := by
      unfold I2.k'; exact sup_le_sup_left hl1M _
    exact lat_eq hk hk' hs2F hs3F

end ArtinGaloisProofs.CyclicTowerSteps
