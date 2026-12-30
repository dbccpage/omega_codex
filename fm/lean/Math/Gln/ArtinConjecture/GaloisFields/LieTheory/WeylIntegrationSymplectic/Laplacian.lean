import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.CasimirPowerSums
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments
open ArtinGalois.AW

variable {n : ℕ}

def D1 (a : SymplecticCasimirIndex n) (F : grp n False → ℂ) (g : grp n False) : ℂ := deriv (fun t => F (eg (isLie_casimirBasis a) t * g)) 0
def D2 (a : SymplecticCasimirIndex n) (F : grp n False → ℂ) (g : grp n False) : ℂ :=
  deriv (fun t => D1 a F (eg (isLie_casimirBasis a) t * g)) 0

lemma Jet.D1_eq {a : SymplecticCasimirIndex n} {F F1 F2 : grp n False → ℂ} (h : Jet (isLie_casimirBasis a) F F1 F2) : D1 a F = F1 :=
  funext fun g => (h.d1 g).deriv

lemma Jet.D2_eq {a : SymplecticCasimirIndex n} {F F1 F2 : grp n False → ℂ} (h : Jet (isLie_casimirBasis a) F F1 F2) : D2 a F = F2 := by
  funext g; unfold D2; rw [h.D1_eq]; exact (h.d2 g).deriv

def Smooth (F : grp n False → ℂ) : Prop := ∀ a : SymplecticCasimirIndex n, Jet (isLie_casimirBasis a) F (D1 a F) (D2 a F)

lemma smooth_of {F : grp n False → ℂ} (h : ∀ a : SymplecticCasimirIndex n, ∃ F1 F2, Jet (isLie_casimirBasis a) F F1 F2) : Smooth F := by
  intro a; obtain ⟨F1, F2, h⟩ := h a; rw [h.D1_eq, h.D2_eq]; exact h

def Lap (F : grp n False → ℂ) : grp n False → ℂ := ∑ a : SymplecticCasimirIndex n, D2 a F
def Gam (F G : grp n False → ℂ) : grp n False → ℂ := ∑ a : SymplecticCasimirIndex n, D1 a F * D1 a G

namespace Smooth
variable {F G : grp n False → ℂ}

lemma const (c : ℂ) : Smooth (fun _ : grp n False => c) := smooth_of fun _ => ⟨_, _, Jet.const c⟩

lemma add (hF : Smooth F) (hG : Smooth G) : Smooth (F + G) := smooth_of fun a => ⟨_, _, (hF a).add (hG a)⟩

lemma mul (hF : Smooth F) (hG : Smooth G) : Smooth (F * G) := smooth_of fun a => ⟨_, _, (hF a).mul (hG a)⟩

lemma smul (c : ℂ) (hF : Smooth F) : Smooth (c • F) := smooth_of fun a => ⟨_, _, (hF a).smul c⟩

lemma D1_add (hF : Smooth F) (hG : Smooth G) (a : SymplecticCasimirIndex n) : D1 a (F + G) = D1 a F + D1 a G :=
  ((hF a).add (hG a)).D1_eq

lemma D2_add (hF : Smooth F) (hG : Smooth G) (a : SymplecticCasimirIndex n) : D2 a (F + G) = D2 a F + D2 a G :=
  ((hF a).add (hG a)).D2_eq

lemma D1_mul (hF : Smooth F) (hG : Smooth G) (a : SymplecticCasimirIndex n) : D1 a (F * G) = D1 a F * G + F * D1 a G :=
  ((hF a).mul (hG a)).D1_eq

lemma D2_mul (hF : Smooth F) (hG : Smooth G) (a : SymplecticCasimirIndex n) :
    D2 a (F * G) = D2 a F * G + D1 a F * D1 a G + (D1 a F * D1 a G + F * D2 a G) :=
  ((hF a).mul (hG a)).D2_eq

lemma Lap_add (hF : Smooth F) (hG : Smooth G) : Lap (F + G) = Lap F + Lap G := by
  unfold Lap; simp only [hF.D2_add hG, Finset.sum_add_distrib]

lemma Lap_mul (hF : Smooth F) (hG : Smooth G) : Lap (F * G) = Lap F * G + F * Lap G + 2 * Gam F G := by
  unfold Lap Gam; simp only [hF.D2_mul hG]
  funext g; simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib, Pi.ofNat_apply]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma Lap_smul (c : ℂ) (hF : Smooth F) : Lap (c • F) = c • Lap F := by
  unfold Lap; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => ((hF a).smul c).D2_eq

lemma Gam_mul_left {H : grp n False → ℂ} (hF : Smooth F) (hG : Smooth G) :
    Gam (F * G) H = F * Gam G H + G * Gam F H := by
  unfold Gam; simp only [hF.D1_mul hG]
  funext g; simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma Gam_comm : Gam F G = Gam G F := by
  unfold Gam; exact Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma Lap_const (c : ℂ) : Lap (fun _ : grp n False => c) = 0 := by
  unfold Lap; simp only [(Jet.const (hX := isLie_casimirBasis _) c).D2_eq, Finset.sum_const_zero]

lemma Gam_const_left (c : ℂ) : Gam (fun _ : grp n False => c) G = 0 := by
  unfold Gam; simp only [(Jet.const (hX := isLie_casimirBasis _) c).D1_eq, zero_mul, Finset.sum_const_zero]

end Smooth

lemma smooth_symplecticPowerSum (m : ℕ) : Smooth (fun g : grp n False => qn g m) := smooth_of fun a => ⟨_, _, jet_symplecticPowerSum (isLie_casimirBasis a) m⟩

theorem laplacian_symplecticPowerSum (m : ℕ) : Lap (fun g : grp n False => qn g m) = fun g =>
    -((m : ℂ) / 2) * ∑ k ∈ Finset.range m, (qn g k * qn g (m - k) + qn g (Int.natAbs (((m - k : ℕ) : ℤ) - k))) := by
  unfold Lap; funext g
  simp only [fun a => (jet_symplecticPowerSum (isLie_casimirBasis a) m).D2_eq, Finset.sum_apply]
  exact casimir_sum_secondDeriv_symplecticPowerSum g m

theorem carreDuChamp_symplecticPowerSum (m l : ℕ) : Gam (fun g : grp n False => qn g m) (fun g => qn g l) = fun g =>
    -((m : ℂ) * l / 2) * (qn g (m + l) - qn g (Int.natAbs ((l : ℤ) - m))) := by
  unfold Gam; funext g
  simp only [fun a => (jet_symplecticPowerSum (isLie_casimirBasis a) m).D1_eq, fun a => (jet_symplecticPowerSum (isLie_casimirBasis a) l).D1_eq, Finset.sum_apply,
    Pi.mul_apply]
  exact casimir_sum_deriv_mul_powerSum g m l

section integral
variable (μ : Measure (grp n False)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem int_Lap {F : grp n False → ℂ} (hF : Smooth F) : ∫ g, Lap F g ∂μ = 0 := by
  unfold Lap
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ fun a _ => integrable_of_cont μ (hF a).c2]
  exact Finset.sum_eq_zero fun a _ => (hF a).int2 μ

end integral

end ArtinGaloisProofs.SymplecticWeylMoments
