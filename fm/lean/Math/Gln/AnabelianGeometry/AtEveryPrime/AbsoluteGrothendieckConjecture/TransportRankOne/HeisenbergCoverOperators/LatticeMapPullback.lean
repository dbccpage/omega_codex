import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.LatticeMapPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.PeriodHomomorphism

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_beta_zero₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : z.β 0 = 0 := by
  simp [PtAtEveryPrime.β, form]

theorem point_beta_smul_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (t : ℤ_[p]) (b : M.B) :
    z.β (t • b) = z.G.zp t * z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, Finset.mul_sum, GaussField₂.zp,
    RingHom.comp_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem beta_sum_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {ι : Type} (s : Finset ι) (b : ι → M.B) :
    z.β (∑ i ∈ s, b i) = ∑ i ∈ s, z.β (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [point_beta_zero₂_atEveryPrime]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sz_beta_add_atEveryPrime, ih]

theorem beta_pull_lin_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] M.B)
    (a : Fin h' → ℤ_[p]) : z.β (π a) = ∑ i, z.G.zp (a i) * z.β (π (Pi.single i 1)) := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin h' → ℤ_[p]) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha]
  rw [map_sum, beta_sum_atEveryPrime]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, point_beta_smul_atEveryPrime]

theorem beta_latticeMap_mem_FF_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] M.B)
    (a : Fin h' → ℤ_[p]) : z.β (π a) ∈ z.G.FF := sz_beta_mem_atEveryPrime z _

theorem coeff_onS_pullback_mem_FF_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] M.B)
    (f : padicComplexPowerSeries p h') (n : ℕ) : PowerSeries.coeff n (onS z.G.io (fun a => z.β (π a)) f) ∈ z.G.FF :=
  In_onS z.G.FF z.G.io (fun a => z.β (π a)) (fun i => sz_beta_mem_atEveryPrime z _) f (fun I => gaussField_io_mem z.G _) _

end

end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
