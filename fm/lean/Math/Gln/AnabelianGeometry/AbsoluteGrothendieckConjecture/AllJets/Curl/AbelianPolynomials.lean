import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Curl.DivergenceFree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.AbelianisationKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.SupportCriterion

namespace AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan cj)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

open MvPolynomial

theorem exists_dual_ne_zero_of_not_mem {K M : Type} [Field K] [AddCommGroup M] [Module K M] {I : Submodule K M} {x : M} (h : x ∉ I) :
    ∃ l : M →ₗ[K] K, l x ≠ 0 ∧ ∀ y ∈ I, l y = 0 := by
  obtain ⟨l, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  exact ⟨l, h1, fun y hy => (Submodule.mem_bot K).1 (h2 ▸ Submodule.mem_map_of_mem hy)⟩

local notation "ab" => Abelianization.of

def abelianBidegreePolynomials (ρ : H0 →* MulAut F) (V : Subgroup F) (D : Set (ℕ × ℕ)) : Submodule ℂ_[p] (Abelianization V → ℂ_[p]) :=
  (BidegreeSpan p ρ V D).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] ab)
def surfaceGenerator {g : ℕ} (α β : Fin g → V) (r : Fin g × Bool) : V := if r.2 then β r.1 else α r.1
def groupAlgebraGeneratorDifference (p : ℕ) [Fact p.Prime] {g : ℕ} (α β : Fin g → V) (r : Fin g × Bool) : MonoidAlgebra ℂ_[p] (Abelianization V) :=
  MonoidAlgebra.of _ _ (ab (surfaceGenerator α β r)) - 1

theorem b_coe {g : ℕ} (α β : Fin g → V) (r : Fin g × Bool) : (surfaceGenerator α β r : F) = gn α β r := by
  unfold surfaceGenerator gn; split_ifs <;> rfl

theorem mem_abelianBidegreePolynomials {D : Set (ℕ × ℕ)} {m : Abelianization V → ℂ_[p]} :
    m ∈ abelianBidegreePolynomials ρ V D ↔ (fun v : V => m (ab v)) ∈ BidegreeSpan p ρ V D := Iff.rfl

theorem exists_ab_eq (z : Abelianization V) : ∃ v : V, ab v = z := QuotientGroup.mk_surjective z

theorem funext_abelianization {m m' : Abelianization V → ℂ_[p]} (h : ∀ v : V, m (ab v) = m' (ab v)) : m = m' := funext fun z => by
  obtain ⟨v, rfl⟩ := exists_ab_eq z
  exact h v

theorem exists_descend_abelianBidegreePolynomials {D : Set (ℕ × ℕ)} {h : V → ℂ_[p]} (hh : h ∈ BidegreeSpan p ρ V D) : ∃ m ∈ abelianBidegreePolynomials ρ V D, ∀ v : V, m (ab v) = h v := by
  choose s hs using exists_ab_eq (V := V)
  have e : ∀ v, h (s (ab v)) = h v := fun v => by
    rw [← inv_mul_cancel_right (s (ab v)) v]
    refine polynomial_apply_kernel_mul p ρ hh _ v ⟨Subtype.coe_prop _, fun φ hφ => ?_⟩
    let t : V →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun y => Multiplicative.ofAdd (φ y)) fun a b => by
      rw [hφ.1.2, ofAdd_add]
    have h1 : t (s (ab v) * v⁻¹) = 1 := by
      rw [← Abelianization.lift_apply_of t, map_mul, map_inv, hs, mul_inv_cancel, map_one]
    exact h1
  exact ⟨fun z => h (s z), by rw [mem_abelianBidegreePolynomials, funext e]; exact hh, e⟩

variable (hC : Ctx p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F))
include hC hV hVo

theorem translationAction_mem_abelianBidegreePolynomials {D : Set (ℕ × ℕ)} (hD : IsLowerSet D) (a : MonoidAlgebra ℂ_[p] (Abelianization V)) :
    ∀ m ∈ abelianBidegreePolynomials ρ V D, translationAction _ _ a m ∈ abelianBidegreePolynomials ρ V D := by
  intro m hm
  induction a using MonoidAlgebra.induction_on with
  | of z =>
    obtain ⟨u, rfl⟩ := exists_ab_eq z
    rw [mem_abelianBidegreePolynomials]
    simp only [translationAction_of, ← map_mul]
    exact (FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV hVo).2.2.2.1 D hD _ hm u
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem translationAction_sub_one_lowers_degree (j b : ℕ) (u : V) : ∀ m ∈ abelianBidegreePolynomials ρ V (TotalAndWeightOneDegreeBelow (j + 1) b),
    translationAction _ _ (MonoidAlgebra.of _ _ (ab u) - 1) m ∈ abelianBidegreePolynomials ρ V (TotalAndWeightOneDegreeBelow j b) := by
  have h1 : ∀ h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow (j + 1) b), (fun v => h (v * u) - h v) ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow j b) := fun h hh => by
    induction hh using Submodule.span_induction with
    | mem h hm =>
      obtain ⟨d, hd, hm⟩ := hm
      refine Submodule.span_mono ?_ ((FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV hVo).2.2.2.2.1 d h hm u)
      rintro _ ⟨d', hd', h'⟩
      refine ⟨d', ?_, h'⟩
      have := Prod.lt_iff.1 hd'
      simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq] at hd ⊢
      omega
    | zero => simp only [Pi.zero_apply, sub_self]; exact zero_mem _
    | add a b _ _ ha hb =>
      convert Submodule.add_mem _ ha hb using 1
      funext v; simp only [Pi.add_apply]; ring
    | smul c a _ ha =>
      convert Submodule.smul_mem _ c ha using 1
      funext v; simp only [Pi.smul_apply, smul_sub]
  intro m hm
  rw [mem_abelianBidegreePolynomials]
  simp only [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, translationAction_of, ← map_mul]
  exact h1 _ hm

theorem finiteDimensional_abelianBidegreePolynomials (j : ℕ) : FiniteDimensional ℂ_[p] (abelianBidegreePolynomials ρ V (TotalDegreeBelow j)) := by
  have := (FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV hVo).1 (TotalDegreeBelow j) (((Set.finite_Iio j).prod (Set.finite_Iio j)).subset fun d hd =>
    ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hd, lt_of_le_of_lt (Nat.le_add_left _ _) hd⟩)
  exact FiniteDimensional.of_injective ((LinearMap.funLeft ℂ_[p] ℂ_[p] ab).restrict
    (p := abelianBidegreePolynomials ρ V (TotalDegreeBelow j)) (q := BidegreeSpan p ρ V (TotalDegreeBelow j)) fun _ h => h) fun a b h =>
      Subtype.ext (funext_abelianization fun v => congrFun (congrArg Subtype.val h) v)

theorem exists_mem_span_translationAction_eq {g : ℕ} {α β : Fin g → V} (hG : Gen p ρ V g α β) (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) (j : ℕ) (u : V) :
    ∃ X ∈ Ideal.span (Set.range (groupAlgebraGeneratorDifference p α β)), ∀ m ∈ abelianBidegreePolynomials ρ V (TotalDegreeBelow j),
      translationAction _ _ X m = translationAction _ _ (MonoidAlgebra.of _ _ (ab u) - 1) m := by
  have := finiteDimensional_abelianBidegreePolynomials hC hV hVo j
  have lo : IsLowerSet (TotalDegreeBelow j) := fun a b h ha => lt_of_le_of_lt (add_le_add h.1 h.2) ha
  let W := abelianBidegreePolynomials ρ V (TotalDegreeBelow j)
  let E : MonoidAlgebra ℂ_[p] (Abelianization V) →ₗ[ℂ_[p]] (W →ₗ[ℂ_[p]] W) :=
    { toFun := fun a => (translationAction _ _ a).restrict (translationAction_mem_abelianBidegreePolynomials hC hV hVo lo a)
      map_add' := fun a b => by ext; simp
      map_smul' := fun r a => by ext; simp }
  let I := ((Ideal.span (Set.range (groupAlgebraGeneratorDifference p α β))).restrictScalars ℂ_[p]).map E
  suffices h : E (MonoidAlgebra.of _ _ (ab u) - 1) ∈ I by
    obtain ⟨X, hX, e⟩ := h
    exact ⟨X, hX, fun m hm => congrArg Subtype.val (LinearMap.congr_fun e ⟨m, hm⟩)⟩
  by_contra hn
  obtain ⟨l, h1, h3⟩ := exists_dual_ne_zero_of_not_mem hn
  let ψ : V → ℂ_[p] := fun v => l (E (MonoidAlgebra.of _ _ (ab v)))
  let Bw := Module.finBasis ℂ_[p] W
  have hc : Continuous ψ := by
    have e : ∀ x : W →ₗ[ℂ_[p]] W, x = ∑ k, ∑ k', Bw.coord k' (x (Bw k)) • (Bw.coord k).smulRight (Bw k') := fun x =>
      Bw.ext fun i => by
        simp [Finsupp.single_apply, LinearMap.sum_apply]
    have e2 : ψ = fun v => ∑ k, ∑ k', Bw.coord k' (E (MonoidAlgebra.of _ _ (ab v)) (Bw k)) *
        l ((Bw.coord k).smulRight (Bw k')) := funext fun v => by
      show l _ = _
      conv_lhs => rw [e (E _)]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [e2]
    refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun k' _ => Continuous.mul ?_ continuous_const
    refine linearMap_comp_mem_of_eval_mem (W := W) (continuousSubmodule V ℂ_[p] ℂ_[p]) _ (fun z => ?_) (Bw.coord k')
    obtain ⟨w, rfl⟩ := exists_ab_eq z
    refine (((FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV hVo).2.1 _ _ (Bw k).2).comp (continuous_const_mul w)).congr fun v => ?_
    show _ = translationAction _ _ _ _ _
    rw [translationAction_of, ← map_mul]; rfl
  obtain ⟨v, hv, e⟩ := hG.den (Subtype.val '' {v : V | ψ v = ψ 1})
    ((V.isClosed_of_isOpen hVo).isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq hc continuous_const))
    ⟨1, rfl, rfl⟩ (by
      rintro _ ⟨v, hv, rfl⟩ r
      refine ⟨v * surfaceGenerator α β r, Eq.trans ?_ hv, by rw [Subgroup.coe_mul, b_coe]⟩
      have := h3 _ ⟨_, Ideal.mul_mem_left _ (MonoidAlgebra.of _ _ (ab v)) (Ideal.subset_span ⟨r, rfl⟩), rfl⟩
      rwa [groupAlgebraGeneratorDifference, mul_sub, mul_one, ← map_mul, ← map_mul, map_sub, map_sub, sub_eq_zero] at this) (by
      rintro _ ⟨v, hv, rfl⟩ n hn
      refine ⟨v * ⟨n, hN hn⟩, Eq.trans (congrArg l (LinearMap.ext fun m => Subtype.ext (funext_abelianization fun w => ?_))) hv, rfl⟩
      show translationAction _ _ _ _ _ = translationAction _ _ _ _ _
      rw [translationAction_of, translationAction_of, map_mul, ← mul_assoc, mul_comm, ← map_mul, ← map_mul]
      exact polynomial_apply_kernel_mul p ρ m.2 _ _ (mem_abelianisationKernel_of_mem_N p hN hn)) u u.2
  obtain rfl : v = u := Subtype.ext e
  refine h1 ?_
  rw [map_sub, map_sub, sub_eq_zero]
  exact hv

end
end AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
