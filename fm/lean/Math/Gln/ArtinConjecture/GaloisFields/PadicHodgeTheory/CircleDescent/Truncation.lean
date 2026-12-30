import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.ActionMultiplicative
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.CircleCohomologyDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mulX_zero_left (z : Fl p) (x : Circ p) : circleMulXPow z 0 x = x := by
  ext n; simp [circleMulXPow_apply]

theorem cyclotomicLog_eq_zero_of_mem_kerEps (hp3 : 3 ≤ p) {g : Γ p} (hg : g ∈ kerEps) : ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g = 0 := by
  have h1 : logEps g = logEps (1 : Γ p) := by
    have e1 : cyclotomicCharacter (Qp p) p g.toRingEquiv = 1 := hg
    have e2 : cyclotomicCharacter (Qp p) p (1 : Γ p).toRingEquiv = 1 := map_one _
    unfold logEps; rw [e1, e2]
  have h2 : ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ g = ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ (1 : Γ p) := by
    have := ArtinGaloisProofs.PadicLogarithmBounds.coe_cyclotomicLog hp3 g; rw [h1, ← ArtinGaloisProofs.PadicLogarithmBounds.coe_cyclotomicLog hp3 1] at this
    exact Subtype.ext this
  have h3 := ArtinGaloisProofs.PadicLogarithmBounds.cyclotomicLog_mul hp3 (1 : Γ p) 1
  rw [mul_one] at h3
  rw [h2]; linear_combination -h3

theorem appr_zero' (c : ℕ) : (0 : ℤ_[p]).appr c = 0 := by
  have h := appr_cast c (0 : ℤ_[p])
  rw [map_zero, ZMod.natCast_eq_zero_iff] at h
  exact Nat.eq_zero_of_dvd_of_lt h (PadicInt.appr_lt _ _)

theorem act_ker (hp3 : 3 ≤ p) (z : Fl p) (c : ℕ) {g : Γ p} (hg : g ∈ kerEps) (x : Circ p) :
    act z c g x = untwistedCircleAction z g x := by
  unfold ArtinGalois.FrobeniusAnnulusCircle.act
  rw [cyclotomicLog_eq_zero_of_mem_kerEps hp3 hg, appr_zero']
  simp [mulX_zero_left]

theorem toHat_eq_completedCircleAction (z : Fl p) (g : Γ p) (x : Circ p) : toHat (untwistedCircleAction z g x) = completedCircleAction z g (toHat x) := by
  funext n; simp only [toHat, completedCircleAction, untwistedCircleAction_apply]

theorem toHat_mulX_eq_completedCircleMulXPow (z : Fl p) (k : ℕ) (x : Circ p) : toHat (circleMulXPow z k x) = completedCircleMulXPow z k (toHat x) := by
  funext n; simp only [toHat, completedCircleMulXPow, circleMulXPow_apply]

theorem toHat_sub (x y : Circ p) : toHat (x - y) = toHat x - toHat y := by
  funext n; simp [toHat]

theorem completedCong_toHat_iff {z : Fl p} {c : ℕ} {x y : Circ p} : CongrModVarpiPow z c (toHat x) (toHat y) ↔ Cong z c x y := by
  unfold CongrModVarpiPow Cong toHat; simp

theorem completedCong_refl (z : Fl p) (c : ℕ) (f : ℤ → Fl p) : CongrModVarpiPow z c f f := fun n => by simp

theorem completedCong_symm {z : Fl p} {c : ℕ} {f g : ℤ → Fl p} (h : CongrModVarpiPow z c f g) : CongrModVarpiPow z c g f := fun n => by
  have := (h n).neg_right; rwa [neg_sub] at this

theorem completedCong_trans {z : Fl p} {c : ℕ} {f g k : ℤ → Fl p} (h : CongrModVarpiPow z c f g) (h' : CongrModVarpiPow z c g k) :
    CongrModVarpiPow z c f k := fun n => by have := dvd_add (h n) (h' n); rwa [sub_add_sub_cancel] at this

theorem completedCong_sub {z : Fl p} {c : ℕ} {f g f' g' : ℤ → Fl p} (h : CongrModVarpiPow z c f g) (h' : CongrModVarpiPow z c f' g') :
    CongrModVarpiPow z c (f - f') (g - g') := fun n => by
  have := dvd_sub (h n) (h' n); simp only [Pi.sub_apply]; convert this using 1; ring

theorem congH_completedCircleMulXPow {z : Fl p} {c : ℕ} (k : ℕ) {f g : ℤ → Fl p} (h : CongrModVarpiPow z c f g) :
    CongrModVarpiPow z c (completedCircleMulXPow z k f) (completedCircleMulXPow z k g) := fun n => by
  simp only [completedCircleMulXPow]; rw [← mul_sub]; exact (h _).mul_left _

theorem congH_completedCircleAction {z : Fl p} {c : ℕ} (g : Γ p) {f f' : ℤ → Fl p} (h : CongrModVarpiPow z c f f') :
    CongrModVarpiPow z c (completedCircleAction z g f) (completedCircleAction z g f') := fun n => by
  simp only [completedCircleAction]; rw [← sub_mul, ← map_sub]
  obtain ⟨d, hd⟩ := h n
  rw [hd, map_mul, map_pow]
  exact ((pow_dvd_pow_of_dvd (varpi_dvd_σF z g) c).mul_right _).mul_right _

theorem completedCong_act {z : Fl p} {c : ℕ} (g : Γ p) {f f' : ℤ → Fl p} (h : CongrModVarpiPow z c f f') :
    CongrModVarpiPow z c (twistedTruncatedAction z c g f) (twistedTruncatedAction z c g f') := fun n => by
  unfold twistedTruncatedAction
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.dvd_sum fun k _ => (Dvd.dvd.mul_left ?_ _)
  exact congH_completedCircleMulXPow k (congH_completedCircleAction g h) n

theorem completedCircleMulXPow_completedCircleMulXPow (z : Fl p) (a b : ℕ) (f : ℤ → Fl p) : completedCircleMulXPow z a (completedCircleMulXPow z b f) = completedCircleMulXPow z (a + b) f := by
  funext n; simp only [completedCircleMulXPow]; push_cast; rw [pow_add, show n - a - b = n - (a + b) by ring]; ring

theorem trunc {z : Fl p} (c : ℕ) {f : ℤ → Fl p} (hf : IsHat z f) : ∃ x : Circ p, CongrModVarpiPow z c (toHat x) f := by
  classical
  refine ⟨Finsupp.onFinset (hf c).toFinset (fun n => if varpi z ^ c ∣ f n then 0 else f n) (fun n hn => ?_), fun n => ?_⟩
  · rw [Set.Finite.mem_toFinset]; intro h; exact hn (if_pos h)
  · simp only [toHat, Finsupp.onFinset_apply]
    split_ifs with h
    · simpa using h
    · simp

end
end ArtinGaloisProofs.CircleCohomologyDescent
