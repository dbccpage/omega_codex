import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.SingleLevelStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.ChoiceOfRadii.TwistedLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Levels.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.WeightHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives

namespace AbsoluteGrothendieck.TM.HolonomyTower.SingleLevelForms
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.TM.HolonomyTower.ChoiceOfRadii AbsoluteGrothendieck.TM.HolonomyTower.Lat
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : AbsoluteGrothendieck.TM.Ctx p} {T : Tow X} {i : ℕ} {M : AbsoluteGrothendieck.TM.Mod X} (Λ : Lat T i M) (G : GaussField₂ p Λ.g)
  (n : ℕ → ℕ)

def hcB (k : ℕ) : (Fin M.h → ℤ_[p]) →+ G.CC :=
  AddMonoidHom.mk' ((M.ln G (pt Λ.lv Λ.c n k)).β 0) (HolonomyLevels.lineForm_add M.toDat G _)

theorem hc_theta (l : Fin Λ.g) : ‖G.θ l‖ = 1 := by
  have := G.gauss (MvPolynomial.X l)
  rw [MvPolynomial.eval₂_X] at this
  rw [this]
  simp [AbsoluteGrothendieck.GaussFields.HyodoTheorem.mvPolynomialGaussNorm, MvPolynomial.support_X]

theorem norm_prime_pow_mul_complexPadic (e : ℕ) (x : ℂ_[p]) : ‖(p : ℂ_[p]) ^ e * x‖ = ‖x‖ * (p : ℝ) ^ (-(e : ℤ)) := by
  rw [norm_mul, norm_pow, padicComplex_norm_prime₄, mul_comm, zpow_neg, zpow_natCast, inv_pow]

theorem levelForm_map_mul (k : ℕ) : ∀ v ∈ T.W k, ∀ v' ∈ T.W k, Λ.bk G n k (v * v') = Λ.bk G n k v + Λ.bk G n k v' := by
  intro v hv v' hv'
  have anti : Antitone T.W := antitone_nat_of_succ_le T.anti
  simp only [Lat.bk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [((mem_weightHom_iff_isWeightHomOn X _ 1 _).mp (Λ.C_wt l)).2.1 v (anti h hv) v' (anti h hv'), mul_add, map_add, mul_add]
  · simp

theorem norm_levelForm_succ_sub_le {B μ : ℝ} (hA : Λ.HasBoundedPrimitives B) (k : ℕ) (hμ : 0 ≤ μ) (hB : B * (p : ℝ) ^ (-(n (k + 1) : ℤ)) ≤ μ) :
    ∀ v ∈ T.W (k + 1), ‖Λ.bk G n (k + 1) v - Λ.bk G n k v‖ ≤ μ := by
  intro v hv
  simp only [Lat.bk, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun l _ => ?_
  by_cases h1 : Λ.lv l ≤ k
  · simpa [h1, h1.trans (Nat.le_succ k)] using hμ
  by_cases h2 : Λ.lv l ≤ k + 1
  · have h3 : Λ.lv l = k + 1 := by omega
    rw [if_pos h2, if_neg h1, sub_zero, norm_mul, hc_theta, one_mul, G.io_norm, norm_prime_pow_mul_complexPadic, h3]
    refine le_trans (mul_le_mul_of_nonneg_right (hA.1 l v (h3 ▸ hv)) ?_) hB
    positivity
  · simpa [h1, h2] using hμ

theorem norm_mul_le_norm_levelForm (k : ℕ) (v : X.F) (l : Fin Λ.g) (hl : Λ.lv l ≤ k) :
    ‖Λ.C l v‖ * (p : ℝ) ^ (-(n (Λ.lv l) : ℤ)) ≤ ‖Λ.bk G n k v‖ := by
  have := AbsoluteGrothendieck.W71.Ch.norm_le_norm_sum_gaussVariable_mul G (fun l => if Λ.lv l ≤ k then (p : ℂ_[p]) ^ n (Λ.lv l) * Λ.C l v else 0) l
  rw [if_pos hl, norm_prime_pow_mul_complexPadic] at this
  convert this using 2
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem hc_psi {k g0 : ℕ} {G0 : GaussField₂ p g0} {ι : Fin g0 ↪ Fin Λ.g} {ψ : G0.CC →+* G.CC} (hS : Sub G Λ.lv k G0 ι ψ)
    (a : Fin M.h → ℤ_[p]) : ∃ z, hcB Λ G n k a = ψ z := by
  suffices h : ∑ l, G.θ l * G.io (form (pt Λ.lv Λ.c n k l) a) ∈ ψ.range from h.imp fun _ h => h.symm
  refine ψ.range.sum_mem fun l _ => ?_
  by_cases h : Λ.lv l ≤ k
  · obtain ⟨j, rfl⟩ := (hS.1 l).mpr h
    exact ψ.range.mul_mem ⟨_, hS.2.2.2 j⟩ ⟨_, hS.2.2.1 _⟩
  · simp [pt, h, form]

end
end AbsoluteGrothendieck.TM.HolonomyTower.SingleLevelForms
