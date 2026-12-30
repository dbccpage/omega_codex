import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.OpenSubgroupForms

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (form chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_span {h : ℕ} {cb : Fin h → Fin h → ℂ_[p]} (hli : LinearIndependent ℂ_[p] cb) (c : Fin h → ℂ_[p]) :
    ∃ μ : Fin h → ℂ_[p], ∑ k, μ k • cb k = c := by
  have hs : Submodule.span ℂ_[p] (Set.range cb) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hc : c ∈ Submodule.span ℂ_[p] (Set.range cb) := hs ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hc

theorem sc_eig {h : ℕ} {N : Matrix (Fin h) (Fin h) ℂ_[p]} {cb : Fin h → Fin h → ℂ_[p]} {wb : Fin h → ℤ}
    (hli : LinearIndependent ℂ_[p] cb) (hN : ∀ k, N.mulVec (cb k) = (wb k : ℂ_[p]) • cb k)
    {w : ℤ} {μ : Fin h → ℂ_[p]} (hc : N.mulVec (∑ k, μ k • cb k) = (w : ℂ_[p]) • ∑ k, μ k • cb k) :
    ∀ k, wb k ≠ w → μ k = 0 := by
  intro k hk
  have h1 : ∑ k, (μ k * ((wb k : ℂ_[p]) - w)) • cb k = 0 := by
    have e : ∑ k, (μ k * ((wb k : ℂ_[p]) - w)) • cb k =
        N.mulVec (∑ k, μ k • cb k) - (w : ℂ_[p]) • ∑ k, μ k • cb k := by
      rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, hN, smul_smul, smul_smul, ← sub_smul, mul_sub, mul_comm (w : ℂ_[p])]
    rw [e, hc, sub_self]
  have h2 := Fintype.linearIndependent_iff.mp hli _ h1 k
  rcases mul_eq_zero.mp h2 with h | h
  · exact h
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h) hk

theorem sc_smul_sum {h : ℕ} (σ : padicAbsGaloisGroup p) (f : Fin h → ℂ_[p]) : σ • ∑ k, f k = ∑ k, σ • f k :=
  map_sum (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) f Finset.univ

theorem sc_smul_mul (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b :=
  map_mul (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) a b

theorem sc_smul_sub (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a - b) = σ • a - σ • b :=
  map_sub (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) a b

theorem sc_inv_smul (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ⁻¹ • σ • a = a := inv_smul_smul σ a

theorem sc_smul_zero (σ : padicAbsGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ)

theorem sc_fix {h : ℕ} {cb : Fin h → Fin h → ℂ_[p]} (hli : LinearIndependent ℂ_[p] cb) (σ : padicAbsGaloisGroup p)
    {x : ℂ_[p]} (hx : x ≠ 0) (μ : Fin h → ℂ_[p]) (g : (Fin h → ℤ_[p]) → Fin h → ℤ_[p])
    (hk : ∀ k a, μ k * form (cb k) (g a) = μ k * (x * σ • form (cb k) a))
    (hc : ∀ a, form (∑ k, μ k • cb k) (g a) = x * σ • form (∑ k, μ k • cb k) a) :
    ∀ k, σ • μ k = μ k := by
  have h1 : ∀ a, ∑ k, (σ⁻¹ • μ k - μ k) * form (cb k) a = 0 := by
    intro a
    have e := hc a
    rw [AbsoluteGrothendieck.W71.Ex.form_sum_smul₂, AbsoluteGrothendieck.W71.Ex.form_sum_smul₂, sc_smul_sum] at e
    simp only [hk, sc_smul_mul] at e
    have e3 : ∑ k, μ k * (x * σ • form (cb k) a) - x * ∑ k, σ • μ k * σ • form (cb k) a =
        x * ∑ k, (μ k - σ • μ k) * σ • form (cb k) a := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : x * ∑ k, (μ k - σ • μ k) * σ • form (cb k) a = 0 := by rw [← e3, e, sub_self]
    have e4 := congrArg (fun z : ℂ_[p] => σ⁻¹ • z) ((mul_eq_zero.mp e2).resolve_left hx)
    simp only [sc_smul_sum, sc_smul_mul, sc_smul_sub, sc_inv_smul, sc_smul_zero] at e4
    exact e4
  have hv : ∑ k, (σ⁻¹ • μ k - μ k) • cb k = 0 := funext fun j => by
    rw [Pi.zero_apply, ← AbsoluteGrothendieck.W71.Ex.form_single_one (p := p) (∑ k, (σ⁻¹ • μ k - μ k) • cb k) j,
      AbsoluteGrothendieck.W71.Ex.form_sum_smul₂, h1]
  intro k
  have e := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hv k)
  calc σ • μ k = σ • σ⁻¹ • μ k := by rw [e]
    _ = μ k := smul_inv_smul σ _

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sec
