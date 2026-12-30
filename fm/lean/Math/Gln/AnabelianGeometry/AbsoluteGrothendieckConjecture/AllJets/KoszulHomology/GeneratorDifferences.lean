import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Curl.AbelianPolynomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Generators.PrescribedDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.DegreeBound

namespace AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂ AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Ctx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] {V : Subgroup F} {g : ℕ} (α β : Fin g → V)
local notation "ab" => Abelianization.of

def koszulRelatorCoordinate (p : ℕ) [Fact p.Prime] (α β : Fin g → V) (r : Fin g × Bool) : MonoidAlgebra ℂ_[p] (Abelianization V) :=
  if r.2 then MonoidAlgebra.of _ _ (ab (α r.1)) - 1 else -(MonoidAlgebra.of _ _ (ab (β r.1)) - 1)

theorem exists_prefix_ab_eq_one (i : ℕ) : ∃ P : V, (P : F) = pf α β i ∧ ab P = 1 := by
  have : pf α β i ∈ (ab : V →* Abelianization V).ker.map V.subtype := Subgroup.list_prod_mem _ fun y hy => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hy)
    exact ⟨α k * β k * (α k)⁻¹ * (β k)⁻¹, by
      show ab _ = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel], rfl⟩
  obtain ⟨P, h1, h2⟩ := this
  exact ⟨P, h2, h1⟩

theorem fox_eq_sum_act_apply_ab {n : Fin g × Bool → Abelianization V → ℂ_[p]} {m : Fin g × Bool → F → ℂ_[p]}
    (h : ∀ r (v : V), m r v = n r (ab v)) (w : V) :
    foxRelatorSum₂ α β m w = (∑ i, translationAction _ _ (koszulRelatorCoordinate p α β i) (n i)) (ab w) := by
  rw [foxRelatorSum₂, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨P, h1, h2⟩ := exists_prefix_ab_eq_one α β i
  have e1 := h (i, false) (w * P)
  have e2 := h (i, true) (w * P * α i)
  have e3 := h (i, false) (w * P * α i * β i * (α i)⁻¹)
  have e4 := h (i, true) (w * P * (α i * β i * (α i)⁻¹ * (β i)⁻¹))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, h1, map_mul, map_inv, h2, mul_one] at e1 e2 e3 e4
  rw [e1, e2, e3, cm, e4, mul_right_comm _ (ab (β i)), mul_inv_cancel_right, mul_inv_cancel_comm, mul_inv_cancel,
    mul_one]
  simp only [Fintype.sum_bool, koszulRelatorCoordinate, if_true, Bool.false_eq_true, if_false, map_neg, map_sub, map_one,
    LinearMap.neg_apply, LinearMap.sub_apply, Module.End.one_apply, Pi.neg_apply, Pi.sub_apply, translationAction_of]
  ring

variable [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem translationAction_generatorDifference_eq {f : F → ℂ_[p]} {n : Abelianization V → ℂ_[p]} {x : F} (h : ∀ v : V, n (ab v) = f (v * x) - f v)
    (r : Fin g × Bool) (v : V) : translationAction _ _ (groupAlgebraGeneratorDifference p α β r) n (ab v) =
      (tr (gn α β r) f (v * x) - f (v * x)) - (tr (gn α β r) f v - f v) := by
  simp only [groupAlgebraGeneratorDifference, map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, translationAction_of]
  rw [mul_comm, ← map_mul, h, h, Subgroup.coe_mul, b_coe]
  simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
  ring

variable {α β}

theorem exists_closed_differences_of_functional (hG : Gen p ρ V g α β) {D : Set (ℕ × ℕ)} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V D) :
    ∃ n : Fin g × Bool → Abelianization V → ℂ_[p], (∀ i, n i ∈ abelianBidegreePolynomials ρ V D) ∧
      (∀ i (v : V), n i (ab v) = f (v * gn α β i) - f v) ∧ ∑ i, translationAction _ _ (koszulRelatorCoordinate p α β i) (n i) = 0 := by
  choose n hn e using fun i => exists_descend_abelianBidegreePolynomials (hf.1.2.2 (gn α β i))
  refine ⟨n, hn, e, funext_abelianization fun v => ?_⟩
  rw [← fox_eq_sum_act_apply_ab α β (m := fun r w => f (w * gn α β r) - f w) fun r v => (e r v).symm,
    GeneratorDifferences.fox_eq_sub_of_generator_differences α β _ f (fun r w => by ring), hf.2 _ _ hG.rl, sub_self]
  rfl

theorem eq_zero_of_kills_of_invariant_generators (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) {e : F → ℂ_[p]} (hc : Continuous e) (h1 : e 1 = 0) (hk : FactorsThroughCuspQuotient e)
    (h : ∀ r (v : V), e (v * gn α β r) = e v) : ∀ v ∈ V, e v = 0 := fun v hv =>
  (hG.den {y | y ∈ V ∧ e y = 0} ((V.isClosed_of_isOpen hV.2.1).inter (isClosed_eq hc continuous_const)) ⟨V.one_mem, h1⟩
    (fun w hw r => ⟨V.mul_mem hw.1 (b_coe α β r ▸ (surfaceGenerator α β r).2), (h r ⟨w, hw.1⟩).trans hw.2⟩)
    (fun w hw n hn => ⟨V.mul_mem hw.1 (hV.2.2 hn), (hk w n hn).trans hw.2⟩) v hv).2

theorem exists_functional_of_closed_differences (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (j b : ℕ)
    {n : Fin g × Bool → Abelianization V → ℂ_[p]} (hn : ∀ i, n i ∈ abelianBidegreePolynomials ρ V (TotalAndWeightOneDegreeBelow j b))
    (h0 : ∑ i, translationAction _ _ (koszulRelatorCoordinate p α β i) (n i) = 0) :
    ∃ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b), ∀ i (v : V), n i (ab v) = f (v * gn α β i) - f v := by
  classical
  obtain ⟨hfin, hcont, -, htr, -⟩ := FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV.1 hV.2.1
  have hx : ∀ (h : V → ℂ_[p]) (v : V), xt p V 1 h v = h v := fun h v => by simp [xt]
  obtain ⟨f, hc, h1, hk, hd, hy, -⟩ := hG.cr (fun r => xt p V 1 fun v => n r (ab v))
    (fun r => (continuous_extendByZero p V hV.2.1 1 (hcont _ _ (hn r))).continuousOn)
    (fun r w hw z hz => by
      refine (hx _ (⟨w, hw⟩ * ⟨z, hV.2.2 hz⟩)).trans (Eq.trans ?_ (hx _ ⟨w, hw⟩).symm)
      rw [map_mul, mul_comm, ← map_mul]
      exact polynomial_apply_kernel_mul p ρ (hn r) _ _ (mem_abelianisationKernel_of_mem_N p hV.2.2 hz))
    fun w hw => by rw [fox_eq_sum_act_apply_ab α β (n := n) (fun r v => hx _ v) ⟨w, hw⟩, h0]; rfl
  have e : ∀ i (v : V), n i (ab v) = f (v * gn α β i) - f v := fun i v => ((hd i v v.2).trans (hx _ v)).symm
  have lo : IsLowerSet (TotalAndWeightOneDegreeBelow j b) := fun a b h ha => ⟨lt_of_le_of_lt (add_le_add h.1 h.2) ha.1, lt_of_le_of_lt h.2 ha.2⟩
  have := hfin (TotalAndWeightOneDegreeBelow j b) (((Set.finite_Iio j).prod (Set.finite_Iio j)).subset fun d hd =>
    ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hd.1, lt_of_le_of_lt (Nat.le_add_left _ _) hd.1⟩)
  have hV' : ∀ y ∈ V, dy p V f y ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow j b) := fun y hy =>
    (hG.den {y | y ∈ V ∧ dy p V f y ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow j b)} ((V.isClosed_of_isOpen hV.2.1).inter
      ((Submodule.closed_of_finiteDimensional _).preimage (continuous_pi fun w =>
        (hc.comp (continuous_const.mul continuous_id)).sub continuous_const)))
      ⟨V.one_mem, by
        rw [show dy p V f 1 = 0 from funext fun w => by simp [dy]]
        exact zero_mem _⟩
      (fun w hw r => ⟨V.mul_mem hw.1 (b_coe α β r ▸ (surfaceGenerator α β r).2), by
        convert add_mem (htr _ lo _ (hn r) ⟨w, hw.1⟩) hw.2 using 1
        funext v
        simp only [dy, Pi.add_apply, LinearMap.funLeft_apply, e, Subgroup.coe_mul, mul_assoc]
        ring⟩)
      (fun w hw z hz => ⟨V.mul_mem hw.1 (hV.2.2 hz), by
        convert hw.2 using 1
        funext v
        simp only [dy, ← mul_assoc, hk _ z hz]⟩) y hy).2
  refine ⟨f, ⟨⟨hc, h1, fun y => ?_⟩, hk⟩, e⟩
  obtain ⟨v0, hv0, e0⟩ := hy y
  convert hV' v0 hv0 using 1
  funext v
  simp only [dy, e0 v v.2]
end
end AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
