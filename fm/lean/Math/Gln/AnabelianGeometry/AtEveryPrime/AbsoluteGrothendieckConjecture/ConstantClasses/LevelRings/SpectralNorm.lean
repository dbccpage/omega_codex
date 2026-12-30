import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.SpectralNorm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNormOperations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ActionInvolution

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
open Classical

noncomputable section

namespace PBAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

def levelSubring (n : ℕ) : Subring (IteratedPowerSeries D.K) :=
  { carrier := {f | D.A n ⊤ f}
    mul_mem' := fun ha hb => D.lp_A_mul le_top ha hb
    one_mem' := D.lp_A_one
    add_mem' := fun ha hb => D.lp_A_add le_top ha hb
    zero_mem' := D.lp_A_zero
    neg_mem' := fun ha => D.lp_A_neg ha }

theorem lp_mem {n : ℕ} (x : D.levelSubring n) : D.A n ⊤ (x : IteratedPowerSeries D.K) := x.2

theorem levelGaussNorm_one (n : ℕ) : D.ga n 1 = 1 := by
  rw [← D.bracket_zero₂]; exact (D.br_OP_and_ga_eq_one n (D.Tn_zero_add_neg_act n).1).2.1

theorem componentNorm_one (n : ℕ) : D.gn n 1 = 1 := by
  rw [D.componentNorm_eq_gaussNorm_of_twoVarTate (D.lp_P_one (n := n) (F' := ⊤)).1, D.levelGaussNorm_one]

def lpμ (n : ℕ) : RingSeminorm (D.levelSubring n) where
  toFun x := D.gn n x
  map_zero' := (D.componentNorm_eq_zero_iff (n := n) D.lp_A_zero).2 rfl
  add_le' x y := by
    show D.gn n ((x : IteratedPowerSeries D.K) + y) ≤ D.gn n x + D.gn n y
    exact (D.componentNorm_add_le_max (D.lp_mem x) (D.lp_mem y)).trans
      (max_le_add_of_nonneg (D.componentNorm_nonneg n _) (D.componentNorm_nonneg n _))
  neg' x := (D.componentNorm_neg_and_spectralNorm_neg n x).1
  mul_le' x y := D.componentNorm_mul_le (D.lp_mem x) (D.lp_mem y)

theorem lp_hμ1 (n : ℕ) : D.lpμ n 1 ≤ 1 := by
  show D.gn n 1 ≤ 1; rw [D.componentNorm_one]

theorem isNonarchimedean_levelSeminorm (n : ℕ) : IsNonarchimedean (D.lpμ n) := fun x y => by
  show D.gn n ((x : IteratedPowerSeries D.K) + y) ≤ max (D.gn n x) (D.gn n y)
  exact D.componentNorm_add_le_max (D.lp_mem x) (D.lp_mem y)

theorem spectralNorm_eq_smoothingFun {n : ℕ} (x : D.levelSubring n) : D.sp n (x : IteratedPowerSeries D.K) = smoothingFun (D.lpμ n) x := by
  have e := (Function.Surjective.iInf_comp (f := Nat.succPNat) (fun m => ⟨m.natPred, m.succPNat_natPred⟩)
    (fun m : ℕ+ => D.lpμ n (x ^ (m : ℕ)) ^ (1 / (m : ℝ)))).symm
  unfold smoothingFun; rw [e]
  unfold PBAtEveryPrime.sp ConstantClassPlane.sp
  congr 1; ext k
  simp only [Nat.succPNat_coe, Nat.cast_succ]
  rfl

theorem levelSpectralNorm_le_levelNorm {n : ℕ} {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : D.sp n f ≤ D.gn n f := by
  unfold PBAtEveryPrime.sp PBAtEveryPrime.gn ConstantClassPlane.sp
  refine (ciInf_le ⟨0, ?_⟩ 0).trans ?_
  · rintro _ ⟨k, rfl⟩; exact Real.rpow_nonneg (D.componentNorm_nonneg n _) _
  · simp

theorem levelSpectralNorm_add_le_max {n : ℕ} {f g : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hg : D.A n ⊤ g) :
    D.sp n (f + g) ≤ max (D.sp n f) (D.sp n g) := by
  have := isNonarchimedean_smoothingFun (D.lpμ n) (D.lp_hμ1 n) (D.isNonarchimedean_levelSeminorm n)
    (⟨f, hf⟩ : D.levelSubring n) (⟨g, hg⟩ : D.levelSubring n)
  rw [← D.spectralNorm_eq_smoothingFun, ← D.spectralNorm_eq_smoothingFun, ← D.spectralNorm_eq_smoothingFun] at this
  exact this

theorem levelSpectralNorm_mul_le {n : ℕ} {f g : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) (hg : D.A n ⊤ g) : D.sp n (f * g) ≤ D.sp n f * D.sp n g := by
  have := map_mul_le_mul (smoothingSeminorm (D.lpμ n) (D.lp_hμ1 n) (D.isNonarchimedean_levelSeminorm n))
    (⟨f, hf⟩ : D.levelSubring n) (⟨g, hg⟩ : D.levelSubring n)
  change smoothingFun (D.lpμ n) _ ≤ smoothingFun (D.lpμ n) _ * smoothingFun (D.lpμ n) _ at this
  rw [← D.spectralNorm_eq_smoothingFun, ← D.spectralNorm_eq_smoothingFun, ← D.spectralNorm_eq_smoothingFun] at this
  exact this

theorem convergent_pow_and_levelGaussNorm_pow {n : ℕ} {k : IteratedPowerSeries D.K} (hk : T2 (D.r n) (D.ρ n) k) (m : ℕ) :
    T2 (D.r n) (D.ρ n) (k ^ m) ∧ D.ga n (k ^ m) = D.ga n k ^ m := by
  induction m with
  | zero => exact ⟨(D.lp_P_one (n := n) (F' := ⊤)).1, by rw [pow_zero, pow_zero, D.levelGaussNorm_one]⟩
  | succ m ih =>
    rw [pow_succ, pow_succ]
    refine ⟨(D.lp_P_mul (D.lp_P_top ih.1) (D.lp_P_top hk)).1, ?_⟩
    have e := g2_mul (D.r_pos n) (D.ρ_pos n) ih.1 hk
    change D.ga n _ = D.ga n _ * D.ga n _ at e
    rw [e, ih.2]

theorem levelSpectralNorm_convergent_mul {n : ℕ} {k f : IteratedPowerSeries D.K} (hk : T2 (D.r n) (D.ρ n) k) (hf : D.A n ⊤ f) :
    D.sp n (k * f) = D.ga n k * D.sp n f := by
  unfold PBAtEveryPrime.sp ConstantClassPlane.sp
  rw [Real.mul_iInf_of_nonneg (D.levelGaussNorm_nonneg n k)]
  congr 1; ext m
  change D.gn n ((k * f) ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) =
    D.ga n k * D.gn n (f ^ (m + 1)) ^ (1 / ((m : ℝ) + 1))
  rw [mul_pow, (D.componentNorm_eq_and_mul (D.convergent_pow_and_levelGaussNorm_pow hk (m + 1)).1 (D.lp_A_pow le_top hf _)).2, (D.convergent_pow_and_levelGaussNorm_pow hk (m + 1)).2,
    Real.mul_rpow (pow_nonneg (D.levelGaussNorm_nonneg n k) _) (D.componentNorm_nonneg n _)]
  congr 1
  rw [show (1 : ℝ) / ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ)⁻¹ by push_cast; ring]
  exact Real.pow_rpow_inv_natCast (D.levelGaussNorm_nonneg n k) (by omega)

theorem levelSpectralNorm_one (n : ℕ) : D.sp n 1 = 1 := by
  unfold PBAtEveryPrime.sp ConstantClassPlane.sp
  simp only [one_pow]
  change (⨅ k : ℕ, D.gn n 1 ^ (1 / ((k : ℝ) + 1))) = 1
  simp [D.componentNorm_one]

theorem spectralNorm_eq_and_mul {n : ℕ} {k f : IteratedPowerSeries D.K} (hk : T2 (D.r n) (D.ρ n) k) (hf : D.A n ⊤ f) :
    D.sp n k = D.ga n k ∧ D.sp n (k * f) = D.ga n k * D.sp n f := by
  refine ⟨?_, D.levelSpectralNorm_convergent_mul hk hf⟩
  have := D.levelSpectralNorm_convergent_mul hk (D.lp_A_one (n := n) (F' := ⊤))
  rwa [mul_one, D.levelSpectralNorm_one, mul_one] at this

theorem groupLike_pow_eq_groupLike_nsmul (a : Fin h → ℤ_[p]) (m : ℕ) : D.br a ^ m = D.br (m • a) := by
  induction m with
  | zero => rw [pow_zero, zero_nsmul, D.bracket_zero₂]
  | succ m ih => rw [pow_succ, ih, ← D.bracket_add₃, succ_nsmul]

theorem levelSpectralNorm_groupLike_mul {n : ℕ} (a : Fin h → ℤ_[p]) {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : D.sp n (D.br a * f) = D.sp n f := by
  unfold PBAtEveryPrime.sp ConstantClassPlane.sp
  congr 1; ext m
  change D.gn n ((D.br a * f) ^ (m + 1)) ^ _ = D.gn n (f ^ (m + 1)) ^ _
  rw [mul_pow, D.groupLike_pow_eq_groupLike_nsmul, D.componentNorm_bracket_mul _ (D.lp_A_pow le_top hf _)]

end PBAtEveryPrime

end

end AbsoluteGrothendieck.ConstantClassPlane
