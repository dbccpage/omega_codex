import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.ClearedFactor
set_option autoImplicit false
open Complex Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockClearingProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

theorem bar_bar_and_norm_bar_and_place_bar {B : Places} (p : B.P) : bar (bar p) = p ∧ nm (bar p) = nm p ∧ pl (bar p) = pl p := by
  unfold bar
  by_cases h : B.split p.1.1
  · refine ⟨?_, by simp [h, nm, pl, deg], by simp [h, pl]⟩
    simp [h]; rfl
  · simp [h]

def placesBarEquiv (B : Places) : B.P ≃ B.P := ⟨bar, bar, fun p => (bar_bar_and_norm_bar_and_place_bar p).1, fun p => (bar_bar_and_norm_bar_and_place_bar p).1⟩

variable {B : Places} {h m : ℕ}

def DifferenceSumAtConjugate (hmb hpb : Fin m → B.P → ℂ) (p : B.P) : ℂ := ∑ j, (hmb j p - hpb j p)
def badPairingCoefficient (c : Fin h → B.P → ℂ) (ω : ℂ) (hmb : Fin m → B.P → ℂ) (k : Fin h) (j : Fin m) (p : B.P) : ℂ :=
  c k p * (nm p : ℂ) ^ ω * hmb j p
def gam (c : Fin h → B.P → ℂ) (ω l : ℂ) (hmb hpb : Fin m → B.P → ℂ) (k : Fin h) (p : B.P) : ℂ :=
  c k p * (nm p : ℂ) ^ ω * (-((nm p : ℂ) ^ (-l)) * DifferenceSumAtConjugate hmb hpb p - ∑ j, hpb j p)

theorem split_pt (c : Fin h → B.P → ℂ) (ω l : ℂ) (E : B.P → ℂ) (hmb hpb : Fin m → B.P → ℂ) (z : Fin h → ℂ)
    (p : B.P) :
    (E p + ∑ k, c k p * (nm p : ℂ) ^ (-(z k)) * (nm p : ℂ) ^ ω * (1 - (nm p : ℂ) ^ (-l))) * DifferenceSumAtConjugate hmb hpb p =
      E p * DifferenceSumAtConjugate hmb hpb p + ∑ k, (gam c ω l hmb hpb k p * (nm p : ℂ) ^ (-(z k)) +
        ∑ j, badPairingCoefficient c ω hmb k j p * (nm p : ℂ) ^ (-(z k))) := by
  rw [add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : ∑ j, badPairingCoefficient c ω hmb k j p * (nm p : ℂ) ^ (-(z k)) =
      c k p * (nm p : ℂ) ^ ω * (nm p : ℂ) ^ (-(z k)) * ∑ j, hmb j p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by unfold badPairingCoefficient; ring
  rw [e1]
  unfold gam DifferenceSumAtConjugate
  rw [Finset.sum_sub_distrib]
  ring

theorem split_tsum (hB : ∀ p : B.P, 1 ≤ nm p) {a b : ℝ} (hab : a ≤ b) (c : Fin h → B.P → ℂ) (ω l : ℂ)
    (E : B.P → ℂ) (hmb hpb : Fin m → B.P → ℂ) (z : Fin h → ℂ) (hz : ∀ k, (z k).re = b)
    (hE : Summable fun p => E p * DifferenceSumAtConjugate hmb hpb p)
    (hg : ∀ k, Summable fun p => ‖gam c ω l hmb hpb k p‖ * (nm p : ℝ) ^ (-a))
    (hb : ∀ k j, Summable fun p => ‖badPairingCoefficient c ω hmb k j p‖ * (nm p : ℝ) ^ (-b)) :
    ∑' p, (E p + ∑ k, c k p * (nm p : ℂ) ^ (-(z k)) * (nm p : ℂ) ^ ω * (1 - (nm p : ℂ) ^ (-l))) * DifferenceSumAtConjugate hmb hpb p =
      (∑' p, E p * DifferenceSumAtConjugate hmb hpb p) + ∑ k, (ser (gam c ω l hmb hpb k) (z k) + ∑ j, ser (badPairingCoefficient c ω hmb k j) (z k)) := by
  have sg : ∀ k, Summable fun p => gam c ω l hmb hpb k p * (nm p : ℂ) ^ (-(z k)) := fun k =>
    ser_summable hB _ (hg k) (by rw [hz k]; exact hab)
  have sb : ∀ k j, Summable fun p => badPairingCoefficient c ω hmb k j p * (nm p : ℂ) ^ (-(z k)) := fun k j =>
    ser_summable hB _ (hb k j) (by rw [hz k])
  have sk : ∀ k, Summable fun p => gam c ω l hmb hpb k p * (nm p : ℂ) ^ (-(z k)) +
      ∑ j, badPairingCoefficient c ω hmb k j p * (nm p : ℂ) ^ (-(z k)) := fun k =>
    (sg k).add (summable_sum fun j _ => sb k j)
  rw [tsum_congr (split_pt c ω l E hmb hpb z), Summable.tsum_add hE (summable_sum fun k _ => sk k),
    Summable.tsum_finsetSum fun k _ => sk k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Summable.tsum_add (sg k) (summable_sum fun j _ => sb k j), Summable.tsum_finsetSum fun j _ => sb k j]
  rfl

theorem J_eval {B : Base} (W : TowerWithFamilies B) (cf : List (TowerWithFamilies.Ptc B)) (q : B.P) :
    W.J cf q = ∑ j : Fin cf.length, (W.hm (cf.get j) q - W.hp (cf.get j) q) := by
  unfold TowerWithFamilies.J
  conv_lhs => rw [← List.ofFn_get cf]
  rw [List.map_ofFn, List.sum_ofFn, Finset.sum_apply]
  rfl

end ArtinGaloisProofs.BlockClearingProof
