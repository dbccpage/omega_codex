import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.Gap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilGroup
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.CircleCohomologyDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tiltNorm_galois₆ (g : Γ p) (x : Fl p) : nF (σF g x) = nF x := by
  unfold nF; rw [untilt_σF]
  change ‖σC g ((PreTilt.untilt x : PadicComplexIntegers₃ p) : ℂ_[p])‖ = _
  exact norm_σC g _

theorem exists_ratio (z : Fl p) (g : Γ p) : ∃ v : (Fl p)ˣ, varpi z = σF g (varpi z) * v := by
  by_cases h0 : varpi z = 0
  · exact ⟨1, by rw [h0, map_zero, zero_mul]⟩
  have h1 : σF g (varpi z) ∣ varpi z := (tilt_dvd_iff_nF_le _ _).2 (by rw [tiltNorm_galois₆])
  have h2 : varpi z ∣ σF g (varpi z) := (tilt_dvd_iff_nF_le _ _).2 (by rw [tiltNorm_galois₆])
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h1 h2
  exact ⟨u, hu.symm⟩

theorem ratio_spec (z : Fl p) (g : Γ p) : varpi z = σF g (varpi z) * (ratio z g : Fl p) :=
  Classical.epsilon_spec (exists_ratio z g)

theorem galoisMapCirc_mulX (z : Fl p) (g : Γ p) (k : ℕ) (x : Circ p) :
    untwistedCircleAction z g (circleMulXPow z k x) = circleMulXPow z k (untwistedCircleAction z g x) := by
  ext n
  simp only [untwistedCircleAction_apply, circleMulXPow_apply, map_mul, map_pow]
  have e : (((ratio z g) ^ n : (Fl p)ˣ) : Fl p) = ((ratio z g : Fl p)) ^ k * (((ratio z g) ^ (n - k) : (Fl p)ˣ) : Fl p) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]; congr 2; ring
  rw [e]
  rw [show varpi z ^ k = (σF g (varpi z) * (ratio z g : Fl p)) ^ k from congrArg (· ^ k) (ratio_spec z g), mul_pow]
  ring

theorem act_mulX (z : Fl p) (c : ℕ) (g : Γ p) (k : ℕ) (x : Circ p) :
    act z c g (circleMulXPow z k x) = circleMulXPow z k (act z c g x) := by
  unfold ArtinGalois.FrobeniusAnnulusCircle.act
  rw [galoisMapCirc_mulX]
  ext n
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, circleMulXPow_apply, mulX_mulX]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul]
  rw [show n - ((j + k : ℕ) : ℤ) = n - k - j by push_cast; ring, pow_add]; ring

theorem varpi_dvd_σF (z : Fl p) (g : Γ p) : varpi z ∣ σF g (varpi z) := (tilt_dvd_iff_nF_le _ _).2 (by rw [tiltNorm_galois₆])

theorem galoisMapCirc_sub (z : Fl p) (g : Γ p) (x y : Circ p) : untwistedCircleAction z g (x - y) = untwistedCircleAction z g x - untwistedCircleAction z g y := by
  ext n; simp only [untwistedCircleAction_apply, Finsupp.coe_sub, Pi.sub_apply, map_sub]; ring

theorem cong_galoisMapCirc {z : Fl p} {c : ℕ} (g : Γ p) {x y : Circ p} (h : Cong z c x y) :
    Cong z c (untwistedCircleAction z g x) (untwistedCircleAction z g y) := by
  intro n
  rw [← galoisMapCirc_sub, untwistedCircleAction_apply]
  obtain ⟨d, hd⟩ := h n
  rw [hd, map_mul, map_pow]
  exact ((pow_dvd_pow_of_dvd (varpi_dvd_σF z g) c).mul_right _).mul_right _

theorem cong_act {z : Fl p} {c : ℕ} (g : Γ p) {x y : Circ p} (h : Cong z c x y) :
    Cong z c (act z c g x) (act z c g y) := by
  intro n
  have e : act z c g x - act z c g y = act z c g (x - y) := by
    have : act z c g x = act z c g (x - y) + act z c g y := by rw [← act_add, sub_add_cancel]
    rw [this, add_sub_cancel_right]
  rw [e]
  unfold ArtinGalois.FrobeniusAnnulusCircle.act
  rw [Finsupp.finsetSum_apply]
  refine Finset.dvd_sum fun k _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine Dvd.dvd.mul_left ?_ _
  rw [circleMulXPow_apply]
  refine Dvd.dvd.mul_left ?_ _
  have := cong_galoisMapCirc g h (n - k)
  simpa [galoisMapCirc_sub] using this

end
end ArtinGaloisProofs.CircleCohomologyDescent
