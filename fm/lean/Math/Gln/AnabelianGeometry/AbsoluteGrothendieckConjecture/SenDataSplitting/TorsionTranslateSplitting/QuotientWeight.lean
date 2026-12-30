import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.SenDataStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionLogarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.DualBasis

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem cg_beta_lin {CC : Type} [NontriviallyNormedField CC] {h n : ℕ} (io : ℂ_[p] →+* CC) (t : Fin n → CC)
    (c : Fin n → (padicRationalSpace p h →+ ℂ_[p])) (hc : ∀ j, Continuous (c j)) (a : Fin h → ℤ_[p]) :
    beta p io t c a = ∑ i, io (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (a i)) * beta p io t c (Pi.single i 1) := by
  unfold beta
  simp_rw [AbsoluteGrothendieck.W71.Sn.toV_single_one₂]
  simp_rw [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (c _) (hc _) (toV p a), map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (a i) = algebraMap ℚ_[p] ℂ_[p] (toV p a i) := rfl
  rw [this]
  ring

variable {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G}

theorem weight_cast_eq_sum_coordinates (O : openImageBaseOver d e act c up S) (t : Fin (d + 1) → Cp)
    (hta : ∀ j, S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j) = t j) (v : padicRationalSpace p (d + 1 + e)) :
    S.be (v ∘ Fin.cast O.hh) = ∑ j, O.io (c j v) * t j := by
  unfold W4Base.be
  refine Fintype.sum_equiv (finCongr (congrArg (· + 1) O.hd)) _ _ fun x => ?_
  obtain ⟨j, rfl⟩ : ∃ j, x = Fin.cast (congrArg (· + 1) O.hd).symm j := ⟨Fin.cast (congrArg (· + 1) O.hd) x, Fin.ext rfl⟩
  rw [O.c_eq, hta]
  have : finCongr (congrArg (· + 1) O.hd) (Fin.cast (congrArg (· + 1) O.hd).symm j) = j := Fin.ext rfl
  rw [this]

theorem cg_up_eq (O : openImageBaseOver d e act c up S) (l : Fin S.e) (v : padicRationalSpace p (d + 1 + e)) :
    S.up l (v ∘ Fin.cast O.hh) = O.io (up (Fin.cast O.he l) v) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = Fin.cast O.he.symm k := ⟨Fin.cast O.he l, Fin.ext rfl⟩
  rw [O.up_eq]
  rfl

theorem ne_zero_of_point_eq_inv_mul_self {x : Cp} (O : openImageBaseOver d e act c up S)
    (hta : ∀ j, S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j) = x⁻¹ * x) : x ≠ 0 := by
  intro hx
  have h1 := hta 0
  have h0 : Fin.cast (congrArg (· + 1) O.hd).symm (0 : Fin (d + 1)) = 0 := Fin.ext rfl
  rw [h0, S.auxiliary_zero_case, hx, mul_zero] at h1
  exact one_ne_zero h1

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
