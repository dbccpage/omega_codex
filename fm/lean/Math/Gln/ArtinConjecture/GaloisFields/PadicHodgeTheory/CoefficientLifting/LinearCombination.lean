import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.SeriesBounds
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.Iteration
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.IntegralArtinLemma.CosetRepresentatives
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.lift178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galoisAction_apply_eq_sum_choose (z : Fl p) (c : ℕ) (g : Γ p) (f : ℤ → Fl p) (n : ℤ) :
    twistedTruncatedAction z c g f n = ∑ k ∈ Finset.range ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c + 1),
      (((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g).appr c).choose k : Fl p) *
        (varpi z ^ k * (σF g (f (n - k)) * (((ratio z g) ^ (n - k) : (Fl p)ˣ) : Fl p))) := by
  unfold twistedTruncatedAction
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, completedCircleMulXPow, completedCircleAction]

theorem actH_completedCircleMulXPow (z : Fl p) (c : ℕ) (g : Γ p) (e : ℕ) (f : ℤ → Fl p) :
    twistedTruncatedAction z c g (completedCircleMulXPow z e f) = completedCircleMulXPow z e (twistedTruncatedAction z c g f) := by
  funext n
  rw [galoisAction_apply_eq_sum_choose, completedCircleMulXPow, galoisAction_apply_eq_sum_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [completedCircleMulXPow, map_mul, map_pow]
  have e1 : (((ratio z g) ^ (n - k) : (Fl p)ˣ) : Fl p) =
      (ratio z g : Fl p) ^ e * (((ratio z g) ^ (n - e - k) : (Fl p)ˣ) : Fl p) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]; congr 2; ring
  rw [e1, show n - (k : ℤ) - (e : ℤ) = n - e - k by ring]
  rw [show varpi z ^ e = (σF g (varpi z) * (ratio z g : Fl p)) ^ e from
    congrArg (· ^ e) (ArtinGaloisProofs.CircleCohomologyDescent.ratio_spec z g), mul_pow]
  ring

theorem delta_completedCircleMulXPow (z : Fl p) (c : ℕ) (g : Γ p) (e : ℕ) (f : ℤ → Fl p) :
    ArtinGalois.CyclotomicTiltDescent.delta z c g (completedCircleMulXPow z e f) = completedCircleMulXPow z e (ArtinGalois.CyclotomicTiltDescent.delta z c g f) := by
  unfold ArtinGalois.CyclotomicTiltDescent.delta
  rw [actH_completedCircleMulXPow, ArtinGaloisProofs.gap178k.completedCircleMulXPow_sub]

def comb {n : ℕ} (b : Fin n → Fl p) (G : Fin n → ℤ → Fl p) : ℤ → Fl p := fun m => ∑ i, b i * G i m

theorem galoisAction_linearCombination (z : Fl p) (c : ℕ) (g : Γ p) {n : ℕ} (b : Fin n → Fl p) (G : Fin n → ℤ → Fl p) :
    twistedTruncatedAction z c g (comb b G) = fun m => ∑ i, σF g (b i) * twistedTruncatedAction z c g (G i) m := by
  funext m
  simp only [galoisAction_apply_eq_sum_choose, comb, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem delta_comb (z : Fl p) (c : ℕ) (γ : Γ p) {n : ℕ} (b : Fin n → Fl p) (B : Matrix (Fin n) (Fin n) (Fl p))
    (hB : ∀ i, σF γ (b i) = ∑ j, B i j * b j) (G : Fin n → ℤ → Fl p) :
    ArtinGalois.CyclotomicTiltDescent.delta z c γ (comb b G) = comb b (fun j => DeltaB z c γ B G j) := by
  funext m
  simp only [ArtinGalois.CyclotomicTiltDescent.delta, galoisAction_linearCombination, comb, DeltaB, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hB, Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem completedCircleMulXPow_comb (z : Fl p) (k : ℕ) {n : ℕ} (b : Fin n → Fl p) (G : Fin n → ℤ → Fl p) :
    completedCircleMulXPow z k (comb b G) = comb b (fun j => completedCircleMulXPow z k (G j)) := by
  funext m
  simp only [completedCircleMulXPow, comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem deltaB_completedCircleMulXPow (z : Fl p) (c : ℕ) (γ : Γ p) {n : ℕ} (B : Matrix (Fin n) (Fin n) (Fl p))
    (F : Fin n → ℤ → Fl p) (e : ℕ) (j : Fin n) :
    DeltaB z c γ B (fun i => completedCircleMulXPow z e (F i)) j = completedCircleMulXPow z e (DeltaB z c γ B F j) := by
  funext m
  simp only [DeltaB, actH_completedCircleMulXPow, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, completedCircleMulXPow,
    mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem congruent_linearCombination {z : Fl p} {c : ℕ} {n : ℕ} (b : Fin n → Fl p) {X Y : Fin n → ℤ → Fl p}
    (h : ∀ j, CongrModVarpiPow z c (X j) (Y j)) : CongrModVarpiPow z c (comb b X) (comb b Y) := by
  intro m
  simp only [comb, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun j _ => (h j m).mul_left _

theorem congH_completedCircleMulXPow {z : Fl p} {c : ℕ} (k : ℕ) {X Y : ℤ → Fl p} (h : CongrModVarpiPow z c X Y) :
    CongrModVarpiPow z c (completedCircleMulXPow z k X) (completedCircleMulXPow z k Y) := by
  intro m
  simp only [completedCircleMulXPow, ← mul_sub]
  exact (h _).mul_left _

theorem isHat_comb {z : Fl p} {n : ℕ} (b : Fin n → Fl p) {G : Fin n → ℤ → Fl p} (hG : ∀ i, IsHat z (G i)) :
    IsHat z (comb b G) := by
  intro k
  refine (Set.finite_iUnion fun i => hG i k).subset fun m hm => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hm ⊢
  by_contra hc; push Not at hc
  exact hm (Finset.dvd_sum fun i _ => (hc i).mul_left _)

end
end ArtinGaloisProofs.lift178
