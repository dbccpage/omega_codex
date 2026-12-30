import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.CuspClassLemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.PadicPowers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.AdditiveFunctionForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NormalisesCuspGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.Lemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.TowerFormsPoints.KY Multiplicative

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ctx_two_le_prime_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h1 := (Fact.out : p.Prime).two_le
  have h2 : 2 ≤ p := X.hyp.1.1
  omega

theorem sum_constantCoeff_foxDerivative_mul_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {v : X.F} (hv : v ∈ M.V) (l : X.F → ℤ_[p]) (hl : IsHom p M.V l) :
    ∑ r, MvPowerSeries.constantCoeff (M.D v r) * l (M.b r) = l v := by
  obtain ⟨-, hb, act, -, -, U, hP, hD, -⟩ := M.ex
  have h1 : ∀ r, MvPowerSeries.constantCoeff (M.D v r) = padicAbelianization hb ⟨v, hv⟩ r := fun r => by
    have := hom_eq_sum_mul_padicAbelianization hb (fun u : M.V => MvPowerSeries.constantCoeff (M.D u r))
      (fun u w => by
        show MvPowerSeries.constantCoeff (M.D (u * w) r) = _
        rw [W80.I.twisted_cocycle_D_mul_atEveryPrime M u.2 w.2, map_add, map_mul, constantCoeff_binomialMonomial, one_mul])
      (fun k => by
        refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
        filter_upwards [(hD.2.2.2.1 k r).eventually_eq u] with u' hu'
        have := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p k _).mp (Ideal.Quotient.eq.mp hu') 0
        rw [toZModPow_eq_iff_pow_dvd_sub₂]
        simpa using this) ⟨v, hv⟩
    have e : ∀ j, M.D (M.b j) = Pi.single j 1 := hD.2.1
    simp only [e, Pi.single_apply, apply_ite MvPowerSeries.constantCoeff, map_one, map_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    exact this
  have h2 := hom_eq_sum_mul_padicAbelianization hb (fun v : M.V => l (v : X.F)) (fun v w => hl.2 _ v.2 _ w.2)
    (fun k => (isLocallyConstant_toZModPow₃ k).comp_continuous hl.1.domRestrict) ⟨v, hv⟩
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h2.symm
  rw [h1, mul_comm]

theorem cusp_generator_ne_one₃_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {c : Fin X.n} {t y : X.F} {U : Subgroup X.F} (hU : IsOpen (U : Set X.F))
    (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) : y ≠ 1 := fun h1 => by
  have hx : t * X.x c * t⁻¹ ≠ 1 := fun h2 => (CuspGroups₂.grp_cusp_max_atEveryPrime p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c).1 (by
    have : X.x c = t⁻¹ * (t * X.x c * t⁻¹) * t := by group
    rw [this, h2]
    group)
  obtain ⟨k, k0, hk⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime hU (t * X.x c * t⁻¹)
  have h3 : (t * X.x c * t⁻¹) ^ k ∈ Cyc y := hy ▸ ⟨pow_mem (self_cyc _) k, hk⟩
  have h4 : Cyc (1 : X.F) ≤ ⊥ := Subgroup.topologicalClosure_minimal _ (by simp) (by simp)
  exact (h.cen X c t _ (self_cyc _) hx).1 k k0 (h4 (h1 ▸ h3))

theorem eq_zero_of_fixed_tate_twist_atEveryPrime (h : InAtEveryPrime p) (hp : 2 ≤ p) {n : ℕ} (G : GaussField₂ p n) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (a : ℂ_[p])
    (ha : ∀ u ∈ H, chi p (u : padicAbsGaloisGroup p) * (u : padicAbsGaloisGroup p) • a = a) : a = 0 := by
  refine G.io.injective ((h.tw hp _ G H _ 1 hH fun σ u hu => ?_).trans (map_zero _).symm)
  have h1 : ∀ i, G.io (chi p (u i)) * σ i (G.io a) = G.io a := fun i => by
    rw [(hu i).2.2.1, ← map_mul, ha _ (hu i).1]
  exact ⟨0, 1, by decide, by rw [h1, h1]⟩

theorem ab_cyc_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {y d : X.F} (hy : y ∈ M.V) (h0 : M.ab y = 0) (hd : d ∈ Cyc y) :
    d ∈ M.V ∧ M.ab d = 0 := by
  obtain ⟨a, E, a1, a2, a3⟩ := (CU.padicPowers_proof_atEveryPrime X y d).1.mp hd
  exact a3 ▸ CU.padicPow_mem_and_ab_eq_zero M.ex.1 (CU.isHom_ab_apply₅_atEveryPrime M) E a1 (a2.symm ▸ hy) (a2.symm ▸ h0) _

end

end AbsoluteGrothendieck.W82.Eg
