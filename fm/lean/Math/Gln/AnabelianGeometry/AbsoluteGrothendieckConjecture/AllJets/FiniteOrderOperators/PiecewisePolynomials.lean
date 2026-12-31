import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionalWeights.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.InductionSteps.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F}

variable (ρ V) in
def piecewisePolynomials (k : ℕ) (D : Set (ℕ × ℕ)) : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {ψ | ∀ y : V, ∃ h ∈ BidegreeSpan p ρ V D, ∀ m : V, (m : F) ∈ st_M p V k → ψ (m * y) = h m}
  zero_mem' := fun _ => ⟨0, zero_mem _, fun _ _ => rfl⟩
  add_mem' := fun {_ _} ha hb y => by
    obtain ⟨h, h1, h2⟩ := ha y
    obtain ⟨h', h3, h4⟩ := hb y
    exact ⟨h + h', add_mem h1 h3, fun m hm => by simp only [Pi.add_apply, h2 m hm, h4 m hm]⟩
  smul_mem' := fun c _ ha y => by
    obtain ⟨h, h1, h2⟩ := ha y
    exact ⟨c • h, Submodule.smul_mem _ c h1, fun m hm => by simp only [Pi.smul_apply, h2 m hm]⟩

theorem isLowerSet_bidegree_bound (j b : ℕ) : IsLowerSet (TotalAndWeightOneDegreeBelow j b) := fun _ _ h hd =>
  ⟨lt_of_le_of_lt (add_le_add h.1 h.2) hd.1, lt_of_le_of_lt h.2 hd.2⟩

theorem dg_mono_left {j j' : ℕ} (h : j ≤ j') (b : ℕ) : TotalAndWeightOneDegreeBelow j b ⊆ TotalAndWeightOneDegreeBelow j' b := fun _ hd => ⟨lt_of_lt_of_le hd.1 h, hd.2⟩

theorem level_subgroup_antitone {k k' : ℕ} (h : k ≤ k') : st_M p V k' ≤ st_M p V k :=
  fun _ hv => ⟨hv.1, fun l hl hk => (pow_dvd_pow _ h).trans (hv.2 l hl hk)⟩

theorem mem_level_of_mem_abelianisationKernel {z : F} (hz : z ∈ AbelianisationKernel p V) (k : ℕ) : z ∈ st_M p V k := by
  refine ⟨hz.1, fun l hl hk => ?_⟩
  have h := hz.2 (fun v : V => SenOperatorDepthTwo.Top.padicIntToComplexPadic p (l v))
    ⟨⟨(SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (continuousOn_iff_continuous_domRestrict.1 hl.1),
      fun u v => by rw [← map_add, ← hl.2 u u.2 v v.2]; rfl⟩, fun r hr => by
        show SenOperatorDepthTwo.Top.padicIntToComplexPadic p (l r) = 0
        rw [show l r = 0 from hk r hr]; exact map_zero _⟩
  have h2 : l z = 0 := by
    rw [← norm_eq_zero, ← SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, norm_eq_zero]; exact h
  rw [h2]; exact dvd_zero _

theorem isOpen_level_subgroup (hC : Ctx p ρ) (hVo : IsOpen (V : Set F)) (k : ℕ) : IsOpen (st_M p V k : Set F) := by
  obtain ⟨hPV, RV, bV, μV, hbV, hμV⟩ := hC.2.2 V hVo
  exact Subgroup.isOpen_mono (FirstOrderJetsCompleteCurves.InductionSteps.st_M_ge p V k)
    (SenOperatorOnFunctions.FunctionNormBounds.nrm_N_open p (SenOperatorOnFunctions.MagnusCoordinates.magnusExpansion_holds₂ p) V hVo hPV hbV hμV k)

variable {k : ℕ} {D : Set (ℕ × ℕ)} {ψ : V → ℂ_[p]}

theorem piecewisePolynomial_mono {k' : ℕ} {D' : Set (ℕ × ℕ)} (hk : k ≤ k') (hD : D ⊆ D') (h : ψ ∈ piecewisePolynomials ρ V k D) :
    ψ ∈ piecewisePolynomials ρ V k' D' := fun y => by
  obtain ⟨q, h1, h2⟩ := h y
  exact ⟨q, bidegreeSpan_mono p ρ V hD h1, fun m hm => h2 m (level_subgroup_antitone hk hm)⟩

theorem piecewisePolynomial_of_mem_QQ (hD : IsLowerSet D) (h : ψ ∈ BidegreeSpan p ρ V D) (k : ℕ) : ψ ∈ piecewisePolynomials ρ V k D :=
  fun y => ⟨_, translate_mem_bidegreeSpan_of_isLowerSet p ρ V D hD h y, fun _ _ => rfl⟩

theorem piecewisePolynomials_eq_of_hom_eq (h : ψ ∈ piecewisePolynomials ρ V k D) {u v : V} (e : ∀ φ ∈ HomsKillingCusps p V, φ u = φ v) : ψ u = ψ v := by
  have hz : ((u * v⁻¹ : V) : F) ∈ AbelianisationKernel p V := ⟨(u * v⁻¹).2, fun φ hφ => by
    show φ (u * v⁻¹) = 0
    rw [hφ.1.2, padicHom_map_inv₂ p hφ, e φ hφ, add_neg_cancel]⟩
  obtain ⟨q, h1, h2⟩ := h v
  have a1 := h2 _ (mem_level_of_mem_abelianisationKernel hz k)
  have a2 := h2 1 (one_mem _)
  have a3 := polynomial_apply_kernel_mul p ρ h1 _ 1 hz
  rw [inv_mul_cancel_right] at a1
  rw [one_mul] at a2
  rw [mul_one] at a3
  rw [a1, a2, a3]

theorem continuous_of_mem_piecewisePolynomials (hM : IsOpen (st_M p V k : Set F)) (h : ψ ∈ piecewisePolynomials ρ V k D) : Continuous ψ := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨q, h1, h2⟩ := h y
  have hc : Continuous fun w : V => w * y⁻¹ := continuous_id.mul continuous_const
  refine ((continuous_of_mem_bidegreeSpan p ρ V D h1).comp hc).continuousAt.congr ?_
  filter_upwards [(hM.preimage (continuous_subtype_val.comp hc)).mem_nhds
    (show ((y * y⁻¹ : V) : F) ∈ st_M p V k by rw [mul_inv_cancel]; exact one_mem _)] with w hw
  have := h2 _ hw
  rw [inv_mul_cancel_right] at this
  exact this.symm

theorem operatorT_mem_piecewisePolynomial (u : V) (h : ψ ∈ piecewisePolynomials ρ V k D) : rightTranslationEnd u ψ ∈ piecewisePolynomials ρ V k D := fun y => by
  obtain ⟨q, h1, h2⟩ := h (y * u)
  exact ⟨q, h1, fun m hm => by rw [← h2 m hm, ← mul_assoc]; rfl⟩

variable {g : ℕ} (β : Fin g × Bool → V)

theorem operatorD_mem_piecewisePolynomial (r : Fin g × Bool) (h : ψ ∈ piecewisePolynomials ρ V k D) : generatorDifference β r ψ ∈ piecewisePolynomials ρ V k D :=
  sub_mem (operatorT_mem_piecewisePolynomial _ h) h

theorem relatorCoordinate_eq_smul {G K : Type} [Group G] [Field K] (b : Fin g × Bool → G) (r : Fin g × Bool) :
    (relatorCoordinate b r : Module.End K (G → K)) = (if r.2 then (1 : K) else -1) • generatorDifference b (r.1, !r.2) := by
  obtain ⟨i, _ | _⟩ := r <;> simp [relatorCoordinate]

theorem operatorR_mem_piecewisePolynomial (r : Fin g × Bool) (h : ψ ∈ piecewisePolynomials ρ V k D) : relatorCoordinate β r ψ ∈ piecewisePolynomials ρ V k D := by
  rw [relatorCoordinate_eq_smul]; exact Submodule.smul_mem _ _ (operatorD_mem_piecewisePolynomial β _ h)

theorem operatorM_mem_piecewisePolynomial (r s t : Fin g × Bool) (h : ψ ∈ piecewisePolynomials ρ V k D) : curlComponent β r s t ψ ∈ piecewisePolynomials ρ V k D := by
  unfold curlComponent
  refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact operatorR_mem_piecewisePolynomial β _ h | exact zero_mem _

theorem operatorD_comm_piecewisePolynomial (r s : Fin g × Bool) (h : ψ ∈ piecewisePolynomials ρ V k D) : generatorDifference β r (generatorDifference β s ψ) = generatorDifference β s (generatorDifference β r ψ) := by
  funext w
  show ψ (w * β r * β s) - ψ (w * β r) - (ψ (w * β s) - ψ w) = ψ (w * β s * β r) - ψ (w * β s) - (ψ (w * β r) - ψ w)
  rw [piecewisePolynomials_eq_of_hom_eq h (u := w * β r * β s) (v := w * β s * β r) fun φ hφ => by simp only [hφ.1.2]; ring]
  ring

theorem operatorR_operatorD_comm_piecewisePolynomial (r s : Fin g × Bool) (h : ψ ∈ piecewisePolynomials ρ V k D) : relatorCoordinate β r (generatorDifference β s ψ) = generatorDifference β s (relatorCoordinate β r ψ) := by
  simp only [relatorCoordinate_eq_smul, LinearMap.smul_apply, map_smul, operatorD_comm_piecewisePolynomial β _ s h]

theorem operatorR_comm_piecewisePolynomial (r s : Fin g × Bool) (h : ψ ∈ piecewisePolynomials ρ V k D) : relatorCoordinate β r (relatorCoordinate β s ψ) = relatorCoordinate β s (relatorCoordinate β r ψ) := by
  rw [relatorCoordinate_eq_smul β s, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, operatorR_operatorD_comm_piecewisePolynomial β _ _ h]

theorem sum_relatorCoordinate_generatorDifference (h : ψ ∈ piecewisePolynomials ρ V k D) : ∑ r, relatorCoordinate β r (generatorDifference β r ψ) = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [relatorCoordinate, operatorD_comm_piecewisePolynomial β (i, false) (i, true) h]

theorem sum_operatorR_operatorM_eq_zero (r s : Fin g × Bool) (h : ψ ∈ piecewisePolynomials ρ V k D) : ∑ t, relatorCoordinate β t (curlComponent β r s t ψ) = 0 := by
  simp [curlComponent, apply_ite (fun A : Module.End ℂ_[p] (V → ℂ_[p]) => A ψ), apply_ite (relatorCoordinate β _), operatorR_comm_piecewisePolynomial β r s h]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
