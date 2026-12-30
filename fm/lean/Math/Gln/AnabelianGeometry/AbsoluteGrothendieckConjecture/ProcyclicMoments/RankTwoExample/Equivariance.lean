import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.SmallElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.ThreeEigenvaluesExample

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem plane_locallyConstant_pow_apply (ψ : LocallyConstant (MultiplicativePadicPlane p) ℂ_[p]) (k : ℕ) (x : MultiplicativePadicPlane p) :
    (ψ ^ k) x = ψ x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, LocallyConstant.mul_apply, ih, pow_succ]

theorem hypE_rankTwoExample (V : Subgroup (MultiplicativePadicPlane p)) : IsCharacterEquivariant p plφ 1 plQ V := by
  intro i n b ψ ψ' _ hψ hpow hb hbn hψ'
  have e1 : plQ ψ' = plQ ψ := rankTwoExample_distribution_inv_pow (p ^ i) ψ ψ' hψ'
  rw [one_pow] at hbn
  have hdvd : ((p : ℤ) ^ n) ∣ ((b : ℤ) - 1) := by
    rw [← PadicInt.norm_int_le_pow_iff_dvd]
    push_cast
    exact hbn
  have hdvd' : p ^ n ∣ b - 1 := by
    have e : ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hb]; ring
    rw [e] at hdvd
    exact_mod_cast hdvd
  obtain ⟨q, hq⟩ := hdvd'
  have hbq : b = p ^ n * q + 1 := by rw [← hq, Nat.sub_add_cancel hb]
  have e2 : ψ ^ b = ψ := by
    ext x
    rw [plane_locallyConstant_pow_apply]
    by_cases hx : x ∈ V
    · rw [hbq, pow_add, pow_mul, hpow x hx, one_pow, one_mul, pow_one]
    · rw [hψ.1 x hx, zero_pow (by omega)]
  rw [e1, e2]

theorem rankTwoExample_coord_zero_eq_zero_of_mem_ZZ1 (d : MultiplicativePadicPlane p) (hd : d ∈ EigenclassElements p plφ) : Multiplicative.toAdd d 0 = 0 := by
  have htop : IsOpen (((⊤ : Subgroup (MultiplicativePadicPlane p)) : Set (MultiplicativePadicPlane p))) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  obtain ⟨j, u, -, hu⟩ := hd ⊤ htop (Subgroup.mem_top d)
  have hom : ∀ k : Fin 2, IsHom p (⊤ : Subgroup (MultiplicativePadicPlane p)) (fun x => Multiplicative.toAdd x k) := by
    intro k
    refine ⟨((continuous_apply k).comp continuous_toAdd).continuousOn, fun x _ y _ => ?_⟩
    show Multiplicative.toAdd (x * y) k = Multiplicative.toAdd x k + Multiplicative.toAdd y k
    rw [toAdd_mul, Pi.add_apply]
  have h0 := hu _ (hom 0)
  have h1 := hu _ (hom 1)
  rw [(plφ_pow _ d).1] at h0
  rw [(plφ_pow _ d).2] at h1
  by_contra hne
  have hu1 : u = 1 := by
    have : (u - 1) * Multiplicative.toAdd d 0 = 0 := by linear_combination -h0
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hne
  rw [hu1] at h1
  have : ((p ^ j : ℕ) : ℤ_[p]) * Multiplicative.toAdd d 0 = 0 := by linear_combination h1
  rcases mul_eq_zero.1 this with h | h
  · push_cast at h
    exact pow_ne_zero j (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℤ_[p]) ≠ 0) h
  · exact hne h

def residueOneZero : Fin 2 → Fin (p ^ 1) :=
  ![⟨1, by rw [pow_one]; exact hp.out.one_lt⟩, ⟨0, pow_pos hp.out.pos 1⟩]

def plf : LocallyConstant (MultiplicativePadicPlane p) ℂ_[p] := residueCellIndicator₂ (p := p) (ι := Fin 2) 1 residueOneZero

theorem f_vanish (d : MultiplicativePadicPlane p) (hd : Multiplicative.toAdd d 0 = 0) : plf d = 0 := by
  have hne : latticeResidues (p := p) 1 (Multiplicative.toAdd d) ≠ residueOneZero := by
    intro h
    have := congrArg (fun a => ((a 0 : Fin (p ^ 1)) : ℕ)) h
    simp [latticeResidues, hd, padicDigits_zero, residueOneZero] at this
  show (if latticeResidues 1 (Multiplicative.toAdd d) = residueOneZero then (1 : ℂ_[p]) else 0) = 0
  rw [if_neg hne]

theorem plane_distribution_apply_ne : plQ (plf (p := p)) ≠ 0 := by
  rw [plane_distribution_apply]
  show haarDistribution (residueCellIndicator₂ (p := p) (ι := Fin 2) 1 residueOneZero) ≠ 0
  rw [H_χL]
  have hp0 : (p : ℂ_[p]) ≠ 0 := by
    rw [← norm_ne_zero_iff, padicComplex_norm_prime₃]
    exact inv_ne_zero (by exact_mod_cast hp.out.ne_zero)
  exact inv_ne_zero (pow_ne_zero _ hp0)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
