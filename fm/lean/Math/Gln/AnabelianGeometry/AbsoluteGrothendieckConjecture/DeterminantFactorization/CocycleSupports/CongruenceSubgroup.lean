import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.TorsionPointStabilizer
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pow_dvd_sub_iff_toZModPow_eq (n : ℕ) (x y : ℤ_[p]) :
    (p : ℤ_[p]) ^ n ∣ x - y ↔ PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [← sub_eq_zero (a := PadicInt.toZModPow n x), ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem eventually_matrixCongrOneModPow {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    (hA : Act p H a) (n : ℕ) : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H → matrixCongrOneModPow p n (a σ) := by
  have hall : ∀ i j : Fin h, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p),
      (p : ℤ_[p]) ^ n ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j := by
    intro i j
    have hc : ContinuousAt (fun σ => a σ i j) 1 :=
      (hA.2.2.2 i j).continuousAt (hA.1.mem_nhds H.one_mem)
    have ho : IsOpen {y : ℤ_[p] | PadicInt.toZModPow n y =
        PadicInt.toZModPow n ((1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)} :=
      (toZModPow_isLocallyConstant p n).isOpen_fiber _
    have hm : a 1 i j ∈ {y : ℤ_[p] | PadicInt.toZModPow n y =
        PadicInt.toZModPow n ((1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j)} := by
      show _ = _
      rw [hA.2.1]
    filter_upwards [hc (ho.mem_nhds hm)] with σ hσ
    exact (pow_dvd_sub_iff_toZModPow_eq n _ _).2 hσ
  have h2 : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ∀ i j : Fin h,
      (p : ℤ_[p]) ^ n ∣ a σ i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j :=
    eventually_all.2 fun i => eventually_all.2 fun j => hall i j
  filter_upwards [h2] with σ hσ _ using hσ

theorem matrixCongrOneModPow_act_one {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    (hA : Act p H a) (n : ℕ) : matrixCongrOneModPow p n (a 1) := by
  intro i j
  rw [hA.2.1, sub_self]
  exact dvd_zero _

def levelCongruenceSubgroup {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    (hA : Act p H a) (n : ℕ) : Subgroup (padicInertiaSubgroup p) :=
  torsionPointFixingSubgroup p H a n (matrixCongrOneModPow_act_one hA n) hA.2.2.1

theorem isOpen_congruenceSubgroup_level {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    (hA : Act p H a) (n : ℕ) : IsOpen (levelCongruenceSubgroup hA n : Set (padicInertiaSubgroup p)) :=
  torsionPointFixingSubgroup_open p hA.1 n _ _ (eventually_matrixCongrOneModPow hA n)

theorem mem_congruenceSubgroup_iff_isTrivialModPow {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    (hA : Act p H a) (n : ℕ) : ∀ σ, σ ∈ levelCongruenceSubgroup hA n ↔ σ ∈ H ∧ isTrivialModPow p a n σ := fun _ => Iff.rfl

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
