import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.FixedFields
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.CyclotomicDescentTrace
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

lemma root_alg (a : ℂ_[p]) (m : ℕ) (ha : a ^ p ^ m = 1) :
    ∃ ξ : Qp p, (ξ : ℂ_[p]) = a ∧ ∀ g : Γ p, chi g = 1 → g ξ = ξ := by
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) m
  have hζ' : IsPrimitiveRoot (UniformSpace.Completion.coeRingHom ζ : ℂ_[p]) (p ^ m) :=
    hζ.map_of_injective (UniformSpace.Completion.coe_injective (Qp p))
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one ha
  refine ⟨ζ ^ i, by rw [← hi]; exact map_pow UniformSpace.Completion.coeRingHom ζ i, fun g hg => ?_⟩
  have : g ζ = ζ := (fix_iff hζ g).2 (by rw [hg, sub_self, norm_zero]; positivity)
  rw [map_pow, this]

lemma untilt_fix (y : Fl p) (m : ℕ) (hy : ((y.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) ^ p ^ m = 1) (g : Γ p)
    (hg : chi g = 1) : (σF g y).untilt = y.untilt := by
  obtain ⟨ξ, hξ, hfix⟩ := root_alg _ m hy
  rw [untilt_σF]
  apply Subtype.ext
  show σC g ((y.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = _
  rw [← hξ, σC_coe, hfix g hg]

lemma sigmaF_zr_eq_of_chi_eq_one {z : Fl p} (hz : IsZeta z) (j : ℕ) (g : Γ p) (hg : chi g = 1) : σF g (zr z j) = zr z j := by
  apply tilt_ext_untilt_rt
  intro n
  rw [rt_galois_comm]
  apply untilt_fix _ (n + j) _ g hg
  have e : (rt n (zr z j)).untilt ^ p ^ n = (zr z j).untilt := by rw [← map_pow, tiltRoot_pow₂]
  calc ((rt n (zr z j)).untilt : ℂ_[p]) ^ p ^ (n + j)
      = ((((rt n (zr z j)).untilt ^ p ^ n : PadicComplexIntegers₃ p)) : ℂ_[p]) ^ p ^ j := by
        rw [pow_add, pow_mul]; push_cast; rfl
    _ = 1 := by rw [e]; exact (hz j).1

lemma chi_of_mem {g : Γ p} (hg : g ∈ kerEps) : chi g = 1 := by
  rw [mem_kerEps] at hg
  show (cyclotomicCharacter (Qp p) p g.toRingEquiv).val = 1
  rw [show cyclotomicCharacter (Qp p) p g.toRingEquiv = padicCyclotomicCharacter₄ g from rfl, hg, Units.val_one]

lemma varpi_eq (z : Fl p) : varpi z = (zr z 1 - 1) ^ (p - 1) := by
  unfold varpi zr; rw [map_sub, map_one]

lemma varpi_fix {z : Fl p} (hz : IsZeta z) (g : Γ p) (hg : chi g = 1) : σF g (varpi z) = varpi z := by
  rw [varpi_eq, map_pow, map_sub, map_one, sigmaF_zr_eq_of_chi_eq_one hz 1 g hg]

lemma norm_zetaRoot_sub_one_lt_one {z : Fl p} (hz : IsZeta z) (j : ℕ) : nF (zr z j - 1) < 1 := by
  have h1 : nF ((zr z j - 1) ^ p ^ j) < 1 := by
    rw [sub_pow_char_pow, one_pow, tiltNorm_sub_lt_one_iff_untilt, map_pow, map_one]
    have : (((zr z j).untilt ^ p ^ j : PadicComplexIntegers₃ p) : ℂ_[p]) = 1 := by push_cast; exact (hz j).1
    rw [this]; simp
  rw [tiltNorm_pow₃] at h1
  exact (pow_lt_one_iff_of_nonneg (tiltNorm_nonneg₄ _) (pow_ne_zero _ hp.out.ne_zero)).1 h1

lemma zr_ne_one_of_one_le {z : Fl p} (hz : IsZeta z) {j : ℕ} (hj : 1 ≤ j) : zr z j ≠ 1 := by
  intro h
  apply (hz j).2 0 hj
  have : (zr z j).untilt = 1 := by rw [h, map_one]
  unfold zr at this
  rw [this]; simp

lemma norm_varpi_pos {z : Fl p} (hz : IsZeta z) : 0 < nF (varpi z) := by
  rw [varpi_eq, tiltNorm_pow₃]
  exact pow_pos (tiltNorm_pos (sub_ne_zero.2 (zr_ne_one_of_one_le hz le_rfl))) _

lemma norm_varpi_lt_one {z : Fl p} (hz : IsZeta z) : nF (varpi z) < 1 := by
  rw [varpi_eq, tiltNorm_pow₃]
  have h2 : 2 ≤ p := hp.out.two_le
  exact pow_lt_one₀ (tiltNorm_nonneg₄ _) (norm_zetaRoot_sub_one_lt_one hz 1) (by omega)

lemma varpi_ne {z : Fl p} (hz : IsZeta z) : varpi z ≠ 0 := fun h => by
  have := norm_varpi_pos hz; rw [h, tiltNorm_zero] at this; exact lt_irrefl _ this

lemma ratio_one {z : Fl p} (hz : IsZeta z) {g : Γ p} (hg : chi g = 1) : ratio z g = 1 := by
  have hf := varpi_fix hz g hg
  have hspec : varpi z = σF g (varpi z) * ((ratio z g : (Fl p)ˣ) : Fl p) :=
    Classical.epsilon_spec (p := fun v : (Fl p)ˣ => varpi z = σF g (varpi z) * v) ⟨1, by rw [hf, Units.val_one, mul_one]⟩
  rw [hf] at hspec
  have h0 : varpi z * (((ratio z g : (Fl p)ˣ) : Fl p) - 1) = 0 := by rw [mul_sub, ← hspec, mul_one, sub_self]
  have h1 := congrArg nF h0
  rw [tiltNorm_mul₂, tiltNorm_zero] at h1
  have h2 : nF (((ratio z g : (Fl p)ˣ) : Fl p) - 1) = 0 :=
    (mul_eq_zero.1 h1).resolve_left (norm_varpi_pos hz).ne'
  exact Units.ext (sub_eq_zero.1 ((tiltNorm_eq_zero_iff _).1 h2))

lemma completedCircleAction_of {z : Fl p} (hz : IsZeta z) {g : Γ p} (hg : chi g = 1) (f : ℤ → Fl p) :
    completedCircleAction z g f = fun n => σF g (f n) := by
  funext n
  unfold completedCircleAction
  rw [ratio_one hz hg, one_zpow, Units.val_one, mul_one]

end
end ArtinGaloisProofs.CyclotomicDescentTrace
