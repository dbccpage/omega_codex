import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.Functionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.FamilyExistence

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

variable {k : ℕ} {D : Set (ℕ × ℕ)} {f : F → ℂ_[p]} {g : ℕ} {α β : Fin g → V} {γ : Fin g × Bool → V}

theorem level_function_mono {k' : ℕ} {D' : Set (ℕ × ℕ)} (hk : k ≤ k') (hD : D ⊆ D') (h : f ∈ Lev p ρ V k D) :
    f ∈ Lev p ρ V k' D' := ⟨h.1, h.2.1, h.2.2.1, fun y => by
  obtain ⟨q, h1, h2⟩ := h.2.2.2 y
  exact ⟨q, bidegreeSpan_mono p ρ V hD h1, fun m hm => h2 m (level_subgroup_antitone hk hm)⟩⟩

variable (ρ V) in
def allLevelFunctions (b : ℕ) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := {f | ∃ k n : ℕ, f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow n b)}
  zero_mem' := ⟨0, 0, continuous_const, rfl, fun _ _ _ => rfl, fun _ => ⟨0, zero_mem _, fun _ _ => by simp⟩⟩
  add_mem' := by
    rintro f f' ⟨k, n, h⟩ ⟨k', n', h'⟩
    obtain ⟨a1, a2, a3, a4⟩ := level_function_mono (le_max_left k k') (dg_mono_left (le_max_left n n') b) h
    obtain ⟨b1, b2, b3, b4⟩ := level_function_mono (le_max_right k k') (dg_mono_left (le_max_right n n') b) h'
    refine ⟨max k k', max n n', a1.add b1, by simp [a2, b2], fun y r hr => by simp [a3 y r hr, b3 y r hr], fun y => ?_⟩
    obtain ⟨q, q1, q2⟩ := a4 y
    obtain ⟨q', q3, q4⟩ := b4 y
    exact ⟨q + q', add_mem q1 q3, fun v hv => by
      simp only [Pi.add_apply, ← q2 v hv, ← q4 v hv]; ring⟩
  smul_mem' := by
    rintro c f ⟨k, n, a1, a2, a3, a4⟩
    refine ⟨k, n, a1.const_smul c, by simp [a2], fun y r hr => by simp [a3 y r hr], fun y => ?_⟩
    obtain ⟨q, q1, q2⟩ := a4 y
    exact ⟨c • q, Submodule.smul_mem _ c q1, fun v hv => by
      simp only [Pi.smul_apply, ← q2 v hv, smul_eq_mul]; ring⟩

theorem lev_sk (h : f ∈ QuotientBidegreeFunctionals p ρ V D) (k : ℕ) : f ∈ Lev p ρ V k D :=
  ⟨h.1.1, h.1.2.1, h.2, fun y => ⟨_, h.1.2.2 y, fun _ _ => rfl⟩⟩

theorem translate_mem_level_functions (hV : V.Normal) (h : f ∈ Lev p ρ V k D) (w : V) : tr (w : F) f ∈ Lev p ρ V k D := by
  refine ⟨FunctionalWeights.continuous_translate₂ h.1 w, by simp [tr], fun y n hn => ?_, fun y => ?_⟩
  · show f (w * (y * n)) - _ = f (w * y) - _
    rw [← mul_assoc, h.2.2.1 _ n hn]
  · obtain ⟨q, q1, q2⟩ := h.2.2.2 (w * y)
    obtain ⟨q', q3, q4⟩ := h.2.2.2 w
    refine ⟨q - q', sub_mem q1 q3, fun v hv => ?_⟩
    have hm : ((w * v * w⁻¹ : V) : F) ∈ st_M p V k := (FirstOrderJetsCompleteCurves.InductionSteps.st_M_normal p V hV k).conj_mem _ hv w
    have a1 := q2 _ hm
    have a2 := q4 _ hm
    rw [bidegreeSpan_apply_mul_comm p ρ V D q1, inv_mul_cancel_left] at a1
    rw [bidegreeSpan_apply_mul_comm p ρ V D q3, inv_mul_cancel_left] at a2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at a1 a2
    show f (w * (v * y)) - f w - (f (w * v) - f w) = q v - q' v
    linear_combination a1 - a2

def differencesAlongGenerators (γ : Fin g × Bool → V) : (F → ℂ_[p]) →ₗ[ℂ_[p]] (Fin g × Bool → V → ℂ_[p]) :=
  LinearMap.pi fun r => generatorDifference γ r ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val

theorem generatorDifference_apply (r : Fin g × Bool) (w : V) : differencesAlongGenerators γ f r w = f (w * γ r) - f w := rfl

theorem eq_zero_of_invariant_generators (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hγ : ∀ r, (γ r : F) = gn α β r) (e : V → ℂ_[p])
    (hc : Continuous e) (h1 : e 1 = 0) (hN : ∀ w n : V, (n : F) ∈ (ClosedNormalSubgroupData.N : Subgroup F) → e (w * n) = e w)
    (hb : ∀ w r, e (w * γ r) = e w) (v : V) : e v = 0 := by
  have hcl : IsClosed (V : Set F) := V.isClosed_of_isOpen hV.2.1
  obtain ⟨u, hu, e1⟩ := hG.den (Subtype.val '' {v : V | e v = 0})
    (hcl.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq hc continuous_const)) ⟨1, h1, rfl⟩
    (by rintro _ ⟨w, hw, rfl⟩ r; exact ⟨w * γ r, (hb w r).trans hw, by rw [← hγ]; rfl⟩)
    (by rintro _ ⟨w, hw, rfl⟩ n hn; exact ⟨w * ⟨n, hV.2.2 hn⟩, (hN w _ hn).trans hw, rfl⟩) v v.2
  rwa [← Subtype.ext e1]

theorem exists_differencesAlongGenerators_eq (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) (hγ : ∀ r, (γ r : F) = gn α β r) {n b : ℕ}
    (m : Fin g × Bool → V → ℂ_[p]) (hm : ∀ r, m r ∈ piecewisePolynomials ρ V k (TotalAndWeightOneDegreeBelow n b)) (h0 : ∑ r, relatorCoordinate γ r (m r) = 0) :
    ∃ f ∈ Lev p ρ V k (TotalAndWeightOneDegreeBelow n b), differencesAlongGenerators γ f = m ∧
      ∀ C : ℝ, 0 ≤ C → (∀ r w, ‖m r w‖ ≤ C) → ∀ y : F, ‖f y‖ ≤ C := by
  classical
  let m' : Fin g × Bool → F → ℂ_[p] := fun r w => if h : w ∈ V then m r ⟨w, h⟩ else 0
  have hm' : ∀ r (w : V), m' r w = m r w := fun r w => dif_pos w.2
  have ha : ∀ i, γ (i, false) = α i := fun i => Subtype.ext (hγ _)
  have hb : ∀ i, γ (i, true) = β i := fun i => Subtype.ext (hγ _)
  obtain ⟨f, c1, c2, c3, c4, c5, c6⟩ := hG.cr m'
    (fun r => continuousOn_iff_continuous_domRestrict.2
      ((continuous_of_mem_piecewisePolynomials (isOpen_level_subgroup hC hV.2.1 k) (hm r)).congr fun w => (hm' r w).symm))
    (fun r w hw z hz => (hm' r (⟨w, hw⟩ * ⟨z, hV.2.2 hz⟩)).trans ((piecewisePolynomials_eq_of_hom_eq (hm r) fun φ hφ => by
      rw [hφ.1.2, hφ.2 ⟨z, hV.2.2 hz⟩ hz, add_zero]).trans (hm' r ⟨w, hw⟩).symm)) fun w hw => by
      rw [← show (∑ r, relatorCoordinate γ r (m r)) ⟨w, hw⟩ = 0 from congrFun h0 _, Finset.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨hP, hP0⟩ := QuadraticFormVanishing.relatorPrefix_mem_abelianisationKernel (p := p) (α := α) (β := β) i
      have e : ∀ r (u u' : V), (∀ φ ∈ HomsKillingCusps p V, φ u = φ u') → m' r u = m r u' := fun r u u' h =>
        (hm' r u).trans (piecewisePolynomials_eq_of_hom_eq (hm r) h)
      have e1 := e (i, false) (⟨w, hw⟩ * ⟨_, hP⟩) ⟨w, hw⟩ fun φ hφ => by simp only [hφ.1.2, hP0 φ hφ]; ring
      have e2 := e (i, true) (⟨w, hw⟩ * ⟨_, hP⟩ * α i) (⟨w, hw⟩ * α i) fun φ hφ => by
        simp only [hφ.1.2, hP0 φ hφ]; ring
      have e3 := e (i, false) (⟨w, hw⟩ * ⟨_, hP⟩ * α i * β i * (α i)⁻¹) (⟨w, hw⟩ * β i) fun φ hφ => by
        simp only [hφ.1.2, hP0 φ hφ, padicHom_map_inv₂ p hφ]; ring
      have e4 := e (i, true) (⟨w, hw⟩ * ⟨_, hP⟩ * (α i * β i * (α i)⁻¹ * (β i)⁻¹)) ⟨w, hw⟩ fun φ hφ => by
        simp only [hφ.1.2, hP0 φ hφ, padicHom_map_inv₂ p hφ]; ring
      refine (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) e1 e2) e3) e4).trans ?_
      simp [relatorCoordinate, generatorDifference, rightTranslationEnd, ha, hb]
      ring
  have c7 : ∀ r (w : V), f (w * γ r) - f w = m r w := fun r w => by rw [hγ, c4 r w w.2, hm']
  refine ⟨f, ⟨c1, c2, c3, fun y => ?_⟩, funext fun r => funext fun w => c7 r w,
    fun C hC0 h => c6 C hC0 fun r w hw => (hm' r ⟨w, hw⟩).symm ▸ h r _⟩
  obtain ⟨v0, hv0, e0⟩ := c5 y
  have : FiniteDimensional ℂ_[p] (BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow n b)) := (bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV.1 hV.2.1).1 _
    ((Set.finite_Iic (n, n)).subset fun d hd => ⟨by have := hd.1; omega, by have := hd.1; omega⟩)
  let S := (BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow n b)).map (LinearMap.funLeft ℂ_[p] ℂ_[p]
    (Subtype.val : {v : V // (v : F) ∈ st_M p V k} → V))
  have hS := Submodule.closed_of_finiteDimensional S
  obtain ⟨-, q, q1, q2⟩ := hG.den {y | y ∈ V ∧ (fun v : {v : V // (v : F) ∈ st_M p V k} => f (v * y) - f v) ∈ S}
    ((V.isClosed_of_isOpen hV.2.1).inter (hS.preimage (continuous_pi fun v =>
      (c1.comp (continuous_const.mul continuous_id)).sub continuous_const)))
    ⟨V.one_mem, by simp only [mul_one, sub_self]; exact S.zero_mem⟩
    (fun w hw r => ⟨V.mul_mem hw.1 (QuadraticFormVanishing.surface_generator_mem r), by
      obtain ⟨q, q1, q2⟩ := hm r ⟨w, hw.1⟩
      convert S.add_mem hw.2 (Submodule.mem_map_of_mem q1) using 1
      funext v
      have := c7 r (v.1 * ⟨w, hw.1⟩)
      rw [q2 v.1 v.2, hγ] at this
      show f (v * (w * gn α β r)) - f v = f (v * w) - f v + q v
      rw [← this, ← mul_assoc]
      show _ = _ + (f (v * w * gn α β r) - f (v * w))
      ring⟩)
    (fun w hw z hz => ⟨V.mul_mem hw.1 (hV.2.2 hz), by simpa only [← mul_assoc, c3 _ z hz] using hw.2⟩) v0 hv0
  exact ⟨q, q1, fun v hv => by rw [e0 v v.2]; exact (congrFun q2 ⟨v, hv⟩).symm⟩

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators
