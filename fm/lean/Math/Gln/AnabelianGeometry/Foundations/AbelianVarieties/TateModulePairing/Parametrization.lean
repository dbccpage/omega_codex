import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.LevelCoordinates

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace TateModuleParametrization

open PadicSections.G.TorsionCoordinateMap

variable {G : Type} [AddCommGroup G] {l : ℕ} [hl : Fact l.Prime] {d : ℕ}

def good (J : ℕ) (v : Fin d → ℚ_[l]) : Prop := ∀ i, ‖(l : ℚ_[l]) ^ J * v i‖ ≤ 1

theorem padic_norm_prime_pow_mul₂ (J : ℕ) (x : ℚ_[l]) : ‖(l : ℚ_[l]) ^ J * x‖ = ((l : ℝ) ^ J)⁻¹ * ‖x‖ := by
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]

theorem good_iff (J : ℕ) (v : Fin d → ℚ_[l]) : good J v ↔ ∀ i, ‖v i‖ ≤ (l : ℝ) ^ J := by
  have hpos : (0 : ℝ) < (l : ℝ) ^ J := pow_pos (by exact_mod_cast hl.out.pos) J
  refine forall_congr' fun i => ?_
  rw [padic_norm_prime_pow_mul₂, inv_mul_le_iff₀ hpos, mul_one]

theorem good_mono {J J' : ℕ} (h : J ≤ J') {v : Fin d → ℚ_[l]} (hv : good J v) : good J' v := by
  rw [good_iff] at hv ⊢
  intro i
  exact (hv i).trans (pow_le_pow_right₀ (by exact_mod_cast hl.out.one_lt.le) h)

theorem good_ex (v : Fin d → ℚ_[l]) : ∃ J, good J v := by
  have h1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  choose J hJ using fun i => pow_unbounded_of_one_lt ‖v i‖ h1
  refine ⟨∑ i, J i, (good_iff _ _).2 fun i => ?_⟩
  exact (hJ i).le.trans (pow_le_pow_right₀ h1.le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (J j)) (Finset.mem_univ i)))

variable (X : Fin d → ℕ → G)

def parametrizationAtLevel (J : ℕ) (v : Fin d → ℚ_[l]) : G :=
  if h : good J v then psi X J (fun i => ⟨(l : ℚ_[l]) ^ J * v i, h i⟩) else 0

theorem levelParametrization_succ (hXs : ∀ i j, l • X i (j + 1) = X i j) (hXt : ∀ i j, l ^ j • X i j = 0) (J : ℕ)
    (v : Fin d → ℚ_[l]) (hv : good J v) : parametrizationAtLevel X (J + 1) v = parametrizationAtLevel X J v := by
  have hv' : good (J + 1) v := good_mono (Nat.le_succ J) hv
  unfold parametrizationAtLevel
  rw [dif_pos hv, dif_pos hv']
  refine Eq.trans ?_ (psi_succ X hXs hXt J _)
  congr 1
  funext i
  apply Subtype.ext
  show (l : ℚ_[l]) ^ (J + 1) * v i = ((l : ℤ_[l]) : ℚ_[l]) * ((l : ℚ_[l]) ^ J * v i)
  rw [PadicInt.coe_natCast]
  ring

theorem levelParametrization_eq_of_le (hXs : ∀ i j, l • X i (j + 1) = X i j) (hXt : ∀ i j, l ^ j • X i j = 0) {J J' : ℕ}
    (h : J ≤ J') (v : Fin d → ℚ_[l]) (hv : good J v) : parametrizationAtLevel X J' v = parametrizationAtLevel X J v := by
  induction J', h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [levelParametrization_succ X hXs hXt n v (good_mono hn hv), ih]

def torsionParametrization (v : Fin d → ℚ_[l]) : G := parametrizationAtLevel X (Nat.find (good_ex v)) v

theorem torsionParametrization_eq (hXs : ∀ i j, l • X i (j + 1) = X i j) (hXt : ∀ i j, l ^ j • X i j = 0) {J : ℕ}
    (v : Fin d → ℚ_[l]) (hv : good J v) : torsionParametrization X v = parametrizationAtLevel X J v :=
  (levelParametrization_eq_of_le X hXs hXt (Nat.find_min' (good_ex v) hv) v (Nat.find_spec (good_ex v))).symm

theorem torsionParametrization_add (hXs : ∀ i j, l • X i (j + 1) = X i j) (hXt : ∀ i j, l ^ j • X i j = 0)
    (v w : Fin d → ℚ_[l]) : torsionParametrization X (v + w) = torsionParametrization X v + torsionParametrization X w := by
  obtain ⟨J₁, h₁⟩ := good_ex v
  obtain ⟨J₂, h₂⟩ := good_ex w
  have hv : good (max J₁ J₂) v := good_mono (le_max_left _ _) h₁
  have hw : good (max J₁ J₂) w := good_mono (le_max_right _ _) h₂
  have hvw : good (max J₁ J₂) (v + w) := by
    rw [good_iff] at hv hw ⊢
    intro i
    exact (Padic.nonarchimedean _ _).trans (max_le (hv i) (hw i))
  rw [torsionParametrization_eq X hXs hXt _ hv, torsionParametrization_eq X hXs hXt _ hw, torsionParametrization_eq X hXs hXt _ hvw]
  unfold parametrizationAtLevel
  rw [dif_pos hv, dif_pos hw, dif_pos hvw]
  refine Eq.trans ?_ (psi_add X hXt _ _ _)
  congr 1
  funext i
  apply Subtype.ext
  show (l : ℚ_[l]) ^ (max J₁ J₂) * (v i + w i) =
    (l : ℚ_[l]) ^ (max J₁ J₂) * v i + (l : ℚ_[l]) ^ (max J₁ J₂) * w i
  ring

def iota (hXs : ∀ i j, l • X i (j + 1) = X i j) (hXt : ∀ i j, l ^ j • X i j = 0) :
    (Fin d → ℚ_[l]) →+ G :=
  AddMonoidHom.mk' (torsionParametrization X) (torsionParametrization_add X hXs hXt)

end TateModuleParametrization
end G
end PadicSections
