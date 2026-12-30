import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormLattice.CommonKernelStability
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound
  AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {V : Subgroup X.F}

theorem isHom_of_mem_weightOneHoms_atEveryPrime {w : X.F → ℂ_[p]} (hw : w ∈ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A V) : isContinuousHomToCp p V fun v : V => w v :=
  ⟨hw.1.domRestrict, fun u v => hw.2.1 u u.2 v v.2⟩

theorem exists_open_stabilizing_common_kernel_atEveryPrime (hV : IsOpen (V : Set X.F)) {R : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b)
    {S : Set (X.F → ℂ_[p])} (hS : S ⊆ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A V) {w0 : X.F → ℂ_[p]} (hw0 : w0 ∈ S) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V,
      A.ρ1 u v ∈ V ∧ ((∀ w ∈ S, w v = 0) → ∀ w ∈ S, w (A.ρ1 u v) = 0) := by
  have hPro := X.hyp.1.2.2.1
  obtain ⟨B, hBS, hBsp, hBli⟩ := exists_linearIndependent ℂ_[p]
    ((fun (w : X.F → ℂ_[p]) (r : Fin R) => w (b r)) '' S)
  have : Finite B := hBli.finite_of_isNoetherian
  choose wt hwt hwb using fun t : B => hBS t.2
  choose U hUo hU using fun t : B => (hS (hwt t)).2.2
  obtain ⟨U0, hU0o, hU0⟩ := (hS hw0).2.2
  refine ⟨U0 ⊓ ⨅ t, U t, ?_, fun u hu v hv => ⟨(hU0 u hu.1 v hv).1, fun h0 w hw => ?_⟩⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hU0o.inter (isOpen_iInter_of_finite hUo)
  have hm := (hU0 u hu.1 v hv).1
  have hex : ∀ w ∈ S, w (A.ρ1 u v) = ∑ r, w (b r) * (rankOneBaseCp p).ι (padicAbelianization hb ⟨_, hm⟩ r) := fun w hw =>
    cl_expand p hPro hV hb _ (isHom_of_mem_weightOneHoms_atEveryPrime (hS hw)) ⟨_, hm⟩
  have hall : ∀ t ∈ Submodule.span ℂ_[p] B, ∑ r, t r * (rankOneBaseCp p).ι (padicAbelianization hb ⟨_, hm⟩ r) = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      have e := hex _ (hwt ⟨t, ht⟩)
      rw [(hU ⟨t, ht⟩ u (Subgroup.mem_iInf.1 hu.2 _) v hv).2, h0 _ (hwt ⟨t, ht⟩), padicAbsGalois_smul_def, map_zero,
        mul_zero] at e
      rw [e]
      exact Finset.sum_congr rfl fun r _ => by rw [show wt ⟨t, ht⟩ (b r) = t r from congrFun (hwb ⟨t, ht⟩) r]
    | zero => simp
    | add s t _ _ hs ht => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hs, ht, add_zero]
    | smul c t _ ht => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ht, mul_zero]
  rw [hex w hw]
  exact hall _ (hBsp ▸ Submodule.subset_span ⟨w, hw, rfl⟩)

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.CommonKernelFormLattice
