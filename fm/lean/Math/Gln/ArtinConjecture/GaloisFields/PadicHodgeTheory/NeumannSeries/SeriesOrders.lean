import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Iteration
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.CyclotomicKernelAction
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.Truncation
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.gap178k
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem zr_one_pow_prime (z : Fl p) : zr z 1 ^ p = z := by
  have h := (iterateFrobeniusEquiv (Fl p) p 1).apply_symm_apply z
  simpa [zr] using h

theorem piT_eq_zr_sub_one_pow (z : Fl p) : piT z = (zr z 1 - 1) ^ p := by
  rw [sub_pow_char, zr_one_pow_prime, one_pow]; rfl

theorem varpi_eq' (z : Fl p) : varpi z = (zr z 1 - 1) ^ (p - 1) := ArtinGaloisProofs.CyclotomicDescentTrace.varpi_eq z

theorem varpi_pow_dvd_of_piT_pow_dvd {z : Fl p} {P : ℕ} (hP : 3 * (p - 1) ≤ P) {x : Fl p} (h : piT z ^ P ∣ x) :
    varpi z ^ (P + 3) ∣ x := by
  refine dvd_trans ?_ h
  rw [piT_eq_zr_sub_one_pow, varpi_eq', ← pow_mul, ← pow_mul]
  apply pow_dvd_pow
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hP ⊢
  nlinarith

theorem varpi_ne {z : Fl p} (hz : IsZeta z) : varpi z ≠ 0 := ArtinGaloisProofs.CyclotomicDescentTrace.varpi_ne hz

theorem divW_of_le {z : Fl p} {j k : ℕ} {f : ℤ → Fl p} (h : VarpiPowDvdCoeff z k f) (hjk : j ≤ k) : VarpiPowDvdCoeff z j f :=
  fun n => dvd_trans (pow_dvd_pow _ hjk) (h n)

theorem divW_order_zero (z : Fl p) (f : ℤ → Fl p) : VarpiPowDvdCoeff z 0 f := fun n => by simp

theorem divW_zero_series (z : Fl p) (k : ℕ) : VarpiPowDvdCoeff z k (0 : ℤ → Fl p) := fun n => by simp

theorem divW_add {z : Fl p} {k : ℕ} {f g : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k f) (hg : VarpiPowDvdCoeff z k g) : VarpiPowDvdCoeff z k (f + g) :=
  fun n => dvd_add (hf n) (hg n)

theorem divW_sub {z : Fl p} {k : ℕ} {f g : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k f) (hg : VarpiPowDvdCoeff z k g) : VarpiPowDvdCoeff z k (f - g) :=
  fun n => dvd_sub (hf n) (hg n)

theorem divW_smul {z : Fl p} {k : ℕ} (a : Fl p) {f : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k f) : VarpiPowDvdCoeff z k (a • f) :=
  fun n => by simpa [Pi.smul_apply, smul_eq_mul] using (hf n).mul_left a

theorem divW_completedCircleMulXPow {z : Fl p} {k : ℕ} (j : ℕ) {f : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k f) : VarpiPowDvdCoeff z (k + j) (completedCircleMulXPow z j f) :=
  fun n => by rw [completedCircleMulXPow, pow_add, mul_comm (varpi z ^ k)]; exact mul_dvd_mul_left _ (hf _)

theorem dvd_σF_iff {z : Fl p} (k : ℕ) (g : Γ p) (x : Fl p) : varpi z ^ k ∣ σF g x ↔ varpi z ^ k ∣ x := by
  rw [tilt_dvd_iff_nF_le, tilt_dvd_iff_nF_le, ArtinGaloisProofs.CircleCohomologyDescent.tiltNorm_galois₆]

theorem divW_completedCircleAction {z : Fl p} {k : ℕ} (g : Γ p) {f : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k f) : VarpiPowDvdCoeff z k (completedCircleAction z g f) :=
  fun n => by rw [completedCircleAction]; exact ((dvd_σF_iff k g _).2 (hf n)).mul_right _

theorem divW_of_completedCircleAction {z : Fl p} {k : ℕ} (g : Γ p) {f : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k (completedCircleAction z g f)) : VarpiPowDvdCoeff z k f := by
  intro n
  have h := (hf n).mul_right ((((ratio z g) ^ n)⁻¹ : (Fl p)ˣ) : Fl p)
  rw [completedCircleAction, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h
  exact (dvd_σF_iff k g _).1 h

theorem divW_of_completedCircleMulXPow {z : Fl p} (hz : IsZeta z) {k : ℕ} (j : ℕ) {f : ℤ → Fl p}
    (hf : VarpiPowDvdCoeff z (k + j) (completedCircleMulXPow z j f)) : VarpiPowDvdCoeff z k f := by
  intro n
  have h := hf (n + j)
  rw [completedCircleMulXPow, show n + (j : ℤ) - j = n by ring, pow_add, mul_comm (varpi z ^ k)] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (varpi_ne hz))).1 h

theorem divW_of_smul {z : Fl p} {k : ℕ} {a b : Fl p} (hab : b * a = 1) {f : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k (a • f)) :
    VarpiPowDvdCoeff z k f := fun n => by
  have h := (hf n).mul_left b
  simpa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, hab] using h

theorem divW_sum {z : Fl p} {k : ℕ} {ι : Type} (s : Finset ι) (F : ι → ℤ → Fl p) (h : ∀ i ∈ s, VarpiPowDvdCoeff z k (F i)) :
    VarpiPowDvdCoeff z k (∑ i ∈ s, F i) := fun n => by
  rw [Finset.sum_apply]; exact Finset.dvd_sum fun i hi => h i hi n

theorem divW_actH {z : Fl p} {k : ℕ} (c : ℕ) (g : Γ p) {f : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k f) : VarpiPowDvdCoeff z k (twistedTruncatedAction z c g f) := by
  unfold twistedTruncatedAction
  refine divW_sum _ _ fun j _ => divW_smul _ (divW_of_le (divW_completedCircleMulXPow j (divW_completedCircleAction g hf)) (Nat.le_add_right _ _))

theorem congH_zero_iff_divW {z : Fl p} {c : ℕ} {f : ℤ → Fl p} : CongrModVarpiPow z c f 0 ↔ VarpiPowDvdCoeff z c f := by
  simp [CongrModVarpiPow, VarpiPowDvdCoeff]

theorem completedCircleMulXPow_add (z : Fl p) (k : ℕ) (f g : ℤ → Fl p) : completedCircleMulXPow z k (f + g) = completedCircleMulXPow z k f + completedCircleMulXPow z k g := by
  funext n; simp [completedCircleMulXPow, mul_add]

theorem completedCircleMulXPow_sub (z : Fl p) (k : ℕ) (f g : ℤ → Fl p) : completedCircleMulXPow z k (f - g) = completedCircleMulXPow z k f - completedCircleMulXPow z k g := by
  funext n; simp [completedCircleMulXPow, mul_sub]

theorem completedCircleMulXPow_smul (z : Fl p) (k : ℕ) (a : Fl p) (f : ℤ → Fl p) : completedCircleMulXPow z k (a • f) = a • completedCircleMulXPow z k f := by
  funext n; simp [completedCircleMulXPow, smul_eq_mul]; ring

theorem completedCircleAction_add (z : Fl p) (g : Γ p) (f f' : ℤ → Fl p) : completedCircleAction z g (f + f') = completedCircleAction z g f + completedCircleAction z g f' := by
  funext n; simp [completedCircleAction, add_mul]

theorem completedCircleAction_sub (z : Fl p) (g : Γ p) (f f' : ℤ → Fl p) : completedCircleAction z g (f - f') = completedCircleAction z g f - completedCircleAction z g f' := by
  funext n; simp [completedCircleAction, sub_mul]

theorem completedCircleAction_natCast_smul (z : Fl p) (g : Γ p) (j : ℕ) (f : ℤ → Fl p) :
    completedCircleAction z g ((j : Fl p) • f) = (j : Fl p) • completedCircleAction z g f := by
  funext n; simp [completedCircleAction, smul_eq_mul, map_natCast]; ring

theorem actH_add (z : Fl p) (c : ℕ) (g : Γ p) (f f' : ℤ → Fl p) :
    twistedTruncatedAction z c g (f + f') = twistedTruncatedAction z c g f + twistedTruncatedAction z c g f' := by
  unfold twistedTruncatedAction; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [completedCircleAction_add, completedCircleMulXPow_add, smul_add]

theorem actH_sub (z : Fl p) (c : ℕ) (g : Γ p) (f f' : ℤ → Fl p) :
    twistedTruncatedAction z c g (f - f') = twistedTruncatedAction z c g f - twistedTruncatedAction z c g f' := by
  unfold twistedTruncatedAction; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [completedCircleAction_sub, completedCircleMulXPow_sub, smul_sub]

theorem actH_zero (z : Fl p) (c : ℕ) (g : Γ p) : twistedTruncatedAction z c g 0 = 0 := by
  have h := actH_sub z c g 0 0
  simpa using h

end
end ArtinGaloisProofs.gap178k
