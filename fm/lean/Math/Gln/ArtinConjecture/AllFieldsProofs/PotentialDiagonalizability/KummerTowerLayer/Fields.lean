import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def epsRes (s : PadicAbsoluteGaloisGroup₂ p) : ZMod (p ^ 2) := PadicInt.toZModPow 2 ((epsL s : ℤ_[p]) - 1)

theorem epsRes_eq_zero {s : PadicAbsoluteGaloisGroup₂ p} : epsRes s = 0 ↔ (p : ℤ_[p]) ^ 2 ∣ (epsL s : ℤ_[p]) - 1 := by
  rw [epsRes, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem epsRes_mul {s t : PadicAbsoluteGaloisGroup₂ p} (hs : (p : ℤ_[p]) ∣ (epsL s : ℤ_[p]) - 1)
    (ht : (p : ℤ_[p]) ∣ (epsL t : ℤ_[p]) - 1) : epsRes (s * t) = epsRes s + epsRes t := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  have hs' : (epsL s : ℤ_[p]) = 1 + p * a := by rw [← ha]; ring
  have ht' : (epsL t : ℤ_[p]) = 1 + p * b := by rw [← hb]; ring
  have e : (epsL (s * t) : ℤ_[p]) - 1 =
      ((epsL s : ℤ_[p]) - 1) + ((epsL t : ℤ_[p]) - 1) + (p : ℤ_[p]) ^ 2 * (a * b) := by
    rw [map_mul, Units.val_mul, hs', ht']; ring
  have h0 : PadicInt.toZModPow 2 ((p : ℤ_[p]) ^ 2 * (a * b)) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
  unfold epsRes
  rw [e, map_add, map_add, h0, add_zero]

theorem zmod_sq_nsmul {m : ℕ} (hm : ¬ p ∣ m) (a : ZMod (p ^ 2)) (h : m • a = 0) : a = 0 := by
  have hu : IsUnit (m : ZMod (p ^ 2)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm).symm
  rw [nsmul_eq_mul] at h
  exact hu.mul_right_eq_zero.1 h

theorem le_of_tower₁₅ {L L' : PField p} (h : IsGaloisTower₂ L L') : L ≤ L' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.1

theorem tower_of_le_of_stable {L L' : PField p} (hle : L ≤ L') (hst : ∀ s ∈ L.fixingSubgroup, ∀ y ∈ L', s y ∈ L') :
    IsGaloisTower₂ L L' :=
  Relation.ReflTransGen.single ⟨hle, hst⟩

theorem plain_up {L L' : PField p} (hL : Plain L) (hle : L ≤ L') (hfd : FiniteDimensional ℚ_[p] L')
    (hex : ∃ s ∈ L'.fixingSubgroup, HasDeg s 0 ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1) : Plain L' where
  fd := hfd
  mu s hs := hL.mu s (IntermediateField.fixingSubgroup_antitone hle hs)
  ex := hex

theorem hasDeg_mul {s t : PadicAbsoluteGaloisGroup₂ p} (hs : HasDeg s 0) (ht : HasDeg t 0) : HasDeg (s * t) 0 := by
  intro y hy
  have hty : ‖t y‖ ≤ 1 := by rw [PadicHodge.norm_gal]; exact hy
  have h1 := hs (t y) hty
  have h2 := ht y hy
  simp only [pow_zero, pow_one, AlgEquiv.mul_apply] at h1 h2 ⊢
  have e : s (t y) - y = (s (t y) - t y) + (t y - y) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

theorem hasDeg_inv {s : PadicAbsoluteGaloisGroup₂ p} (hs : HasDeg s 0) : HasDeg s⁻¹ 0 := by
  intro y hy
  have h1 := hs y hy
  simp only [pow_zero, pow_one] at h1 ⊢
  have e : s (s⁻¹ y - y) = -(s y - y) := by
    rw [map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]; ring
  rw [← PadicHodge.norm_gal s, e, norm_neg]
  exact h1

theorem hasDeg_one : HasDeg (1 : PadicAbsoluteGaloisGroup₂ p) 0 := by
  intro y _; simp

def InertiaStabilizer (L : PField p) (x : PadicHodge.Fl p) : Subgroup (PadicAbsoluteGaloisGroup₂ p) where
  carrier := {s | s ∈ L.fixingSubgroup ∧ HasDeg s 0 ∧ PadicHodge.σF s x = x}
  one_mem' := ⟨L.fixingSubgroup.one_mem, hasDeg_one, PadicHodge.σF_one x⟩
  mul_mem' {s t} hs ht := ⟨L.fixingSubgroup.mul_mem hs.1 ht.1, hasDeg_mul hs.2.1 ht.2.1, by
    show PadicHodge.σF (s * t) x = x
    rw [PadicHodge.σF_mul, ht.2.2, hs.2.2]⟩
  inv_mem' {s} hs := ⟨L.fixingSubgroup.inv_mem hs.1, hasDeg_inv hs.2.1, by
    show PadicHodge.σF s⁻¹ x = x
    conv_lhs => rw [← hs.2.2]
    rw [← PadicHodge.σF_mul, inv_mul_cancel, PadicHodge.σF_one]⟩

theorem mem_inertiaStabilizer {L : PField p} {x : PadicHodge.Fl p} {s : PadicAbsoluteGaloisGroup₂ p} :
    s ∈ InertiaStabilizer L x ↔ s ∈ L.fixingSubgroup ∧ HasDeg s 0 ∧ PadicHodge.σF s x = x := Iff.rfl

end ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
