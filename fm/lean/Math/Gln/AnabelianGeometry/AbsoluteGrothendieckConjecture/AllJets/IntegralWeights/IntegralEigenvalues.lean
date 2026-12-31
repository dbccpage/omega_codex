import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.HomomorphismWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.HomologyWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.CuspDifference
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CrossedHomomorphisms.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac TotalDegreeBelow auxiliaryTransform Pol)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData CuspQuotientBidegreeFunctionals FactorsThroughCuspQuotient IsStableFunctionSpace DifferencesInSpace)
open AbsoluteGrothendieck.InnerNilpotentPart AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : ClosedSurfaceGroupGalois.L0.Base p} {c : ClosedSurfaceGroupGalois.L0.Cap p B}

theorem wp_lift {K N : Type} [Field K] [AddCommGroup N] [Module K N] (E : Module.End K N) (S Z : Submodule K N)
    [FiniteDimensional K S] (hZ : Z ≤ S) (hE : ∀ z ∈ Z, E z ∈ Z) {f : N} (hf : f ∈ S) (h0 : f ∉ Z) (h1 : E f ∈ Z) :
    ∃ g ∈ S, g ≠ 0 ∧ E g = 0 := by
  by_contra hn
  have hi : ∀ g ∈ S, E g = 0 → g = 0 := fun g hg h => by_contra fun h' => hn ⟨g, hg, h', h⟩
  have := Submodule.finiteDimensional_of_le hZ
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (f := E.restrict hE) ((injective_iff_map_eq_zero _).2
    fun z hz => Subtype.ext (hi z (hZ z.2) (congrArg Subtype.val hz))) ⟨E f, h1⟩
  have e : E z = E f := congrArg Subtype.val hz
  rw [sub_eq_zero.1 (hi (f - z) (S.sub_mem hf (hZ z.2)) (by rw [map_sub, e, sub_self]))] at h0
  exact h0 z.2

variable {T : Module.End ℂ_[p] (c.F → ℂ_[p])} {V : Subgroup c.F}

theorem wp_base (hc : One c) (hT : IsSen p (ac p c.ρ) T) (hV : IsOpenNormalOverN V) {f : c.F → ℂ_[p]}
    (hf : f ∈ CuspQuotientBidegreeFunctionals p c.ρ V (TotalDegreeBelow 1)) (h0 : f ≠ 0) {μ : ℂ_[p]} (hμ : T f = μ • f) : μ = 0 ∨ μ = 1 := by
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c
  have hn := hV.1
  have hI := FirstOrderJetsCompleteCurves.U.killsQuotientFunctions_holds p _ _ _ hC T hT V hn hV.2.1
  obtain ⟨hF, S, hS, hSe⟩ := FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim p _ _ _ hC T hT V hn hV.2.1 1
  have ha := FirstOrderJetsCompleteCurves.CuspsJetsWeights.first_jet_map_mul_left ((FirstOrderJetsCompleteCurves.CuspsJetsWeights.mem_polyDifference_iff_jet_functional (FirstOrderJetsCompleteCurves.U.frameExists_holds p) hC hn hV.2.1 hV.2.2 1 f).1 hf)
  let W : Submodule ℂ_[p] (c.F → ℂ_[p]) :=
    { carrier := {m | ∀ v ∈ V, ∀ y, m (v * y) = m y}
      add_mem' := fun {a b} ha hb v hv y => by simp only [Pi.add_apply, ha v hv, hb v hv]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun t a ha v hv y => by simp only [Pi.smul_apply, ha v hv] }
  have hP : ∀ m ∈ W, m ∈ Pol p V 1 := fun m hm => SenOperatorOnFunctions.OrderOneCase.mem_Pol_one_of_left_invariant p V m hm (SenOperatorOnFunctions.OrderOneCase.tgt_cont p V hV.2.1 m hm)
  have hr : ∀ m ∈ W, ∀ y, ∀ v ∈ V, m (y * v) = m y := fun m hm y v hv => by
    rw [← hm _ (hn.conj_mem v hv y) y, inv_mul_cancel_right]
  have hW : IsStableFunctionSpace p T W :=
    { fin := Submodule.finiteDimensional_of_le (S₂ := S) fun m hm => by
        rw [← SetLike.mem_coe, hSe]; exact hP m hm
      pol := ⟨V, 1, hn, hV.2.1, hP⟩
      factorsThroughCuspQuotientOfMem := fun m hm y r h => hr m hm y r (hV.2.2 h)
      one := fun _ _ _ => rfl
      lft := fun m hm y v hv w => by
        show m (y * (v * w)) = m (y * w)
        rw [← hm _ (hn.conj_mem v hv y) (y * w)]
        congr 1; group
      rgt := fun m hm y v hv w => by
        show m (v * w * y) = m (w * y)
        rw [mul_assoc, hm v hv]
      inv := fun m hm v hv w => by
        show m (v * w)⁻¹ = m w⁻¹
        rw [mul_inv_rev, hr m hm _ _ (V.inv_mem hv)]
      st := fun m hm => by rw [hI m hm]; exact W.zero_mem }
  have hE : f ∈ DifferencesInSpace p W := ⟨hf.1, hf.2.1, fun y v hv w => by
    show f (v * w * y) - f (v * w) = f (w * y) - f w
    rw [mul_assoc, ha v hv, ha v hv]; ring⟩
  let i0 : Fin c.n := ⟨0, by rw [hc.1]; exact Nat.one_pos⟩
  obtain ⟨h1, h2⟩ := FirstOrderJetsCompleteCurves.CuspsJetsWeights.cuspDifferenceLowersWeight_of_jetSpacesBasicFacts FirstOrderJetsCompleteCurves.CrossedHomomorphisms.jetSpacesBasicFacts_holds B c hc.1 hc.2 T hT hC W hW f hE i0
  by_contra hne
  rw [not_or] at hne
  rw [hI (fun w => f (w * c.x i0) - f w) (hE.2.2 (c.x i0)), zero_add, hμ] at h1
  have hk : FactorsThroughCuspQuotient f := h2 fun w => by
    have := congrFun h1 w
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 (show (μ - 1) * (f (w * c.x i0) - f w) = 0 by
      linear_combination this)).resolve_left (sub_ne_zero.2 hne.2))
  have hFn := ((FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim p _ _ _ hC T hT V hn hV.2.1 2).1 f
    ((FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p _ _ _ hC V hn hV.2.1).2.2.2.2.2.2.2.2.1 1 hf)).1
  obtain ⟨φ0, e0, φ1, e1, e⟩ := exists_weight_decomp_of_mem_homsKillingCusps hC hn hV.2.1 (φ := fun v : V => f v)
    ⟨⟨hf.1.comp continuous_subtype_val, fun u v => ha u u.2 v⟩, fun r h => by
      have := hk 1 r h
      rwa [one_mul, hf.2.1] at this⟩
  have e2 := derivative_eq_weightOne_part hC hT hn hV.2.1 e0 e1 hFn (congrFun e)
  have e3 := derivative_eq_weight_mul hC hT hn hV.2.1 (Submodule.smul_mem _ μ⁻¹ e1) hFn fun v => by
    rw [Pi.smul_apply, ← e2, hμ, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hne.1, one_smul]
  have e4 : ∀ v : V, f v = 0 := fun v => by
    have h3 := e3 v
    rw [Pi.smul_apply, ← e2, hμ, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hne.1, one_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.1 (show (μ - 1) * f v = 0 by push_cast at h3; linear_combination h3)).resolve_left
      (sub_ne_zero.2 hne.2)
  rw [hI f fun v hv y => by rw [ha v hv, e4 ⟨v, hv⟩, zero_add]] at hμ
  exact h0 ((smul_eq_zero.1 hμ.symm).resolve_left hne.1)

theorem wp_eig (hc : One c) (hT : IsSen p (ac p c.ρ) T) (hV : IsOpenNormalOverN V) (j : ℕ) : ∀ f ∈ CuspQuotientBidegreeFunctionals p c.ρ V (TotalDegreeBelow j), f ≠ 0 →
    ∀ μ : ℂ_[p], T f = μ • f → ∃ k : ℤ, μ = k := by
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c
  obtain ⟨-, -, -, -, -, -, hd, -, -, hsub⟩ := FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p _ _ _ hC V hV.1 hV.2.1
  induction j with
  | zero =>
    intro f hf h0
    refine absurd (funext fun y => ?_) h0
    simpa [SenOperatorTraceBound.dif, SenOperatorOnFunctions.dy, hf.2.1] using hd 0 _ (hf.2.2 y) [] rfl
  | succ j ih =>
    intro f hf h0 μ hμ
    obtain ⟨R, w, L, -, h1, h2, h3⟩ := FirstOrderJetsCompleteCurves.U.directionalLeibnizRule_holds p _ _ _ hC T hT V hV.1 hV.2.1 (j + 1)
    by_cases hL : ∀ i, L i f = 0
    · have := h3 Set.univ (TotalDegreeBelow 1) f hf (fun i _ => by
        obtain ⟨S, hS⟩ := hsub (auxiliaryTransform (w i) (TotalDegreeBelow 1))
        rw [hL, ← hS]; exact S.zero_mem) fun d _ a b => by
          simp [TotalDegreeBelow, a trivial, b trivial]
      rcases wp_base hc hT hV this h0 hμ with h | h
      exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
    · obtain ⟨i, hi⟩ := not_forall.1 hL
      have e : auxiliaryTransform (w i) (TotalDegreeBelow (j + 1)) = TotalDegreeBelow j := by
        ext d
        simp only [auxiliaryTransform, TotalDegreeBelow, Set.mem_ofPred_eq]
        split_ifs <;> dsimp only <;> omega
      obtain ⟨k, hk⟩ := ih _ (e ▸ (h1 _ le_rfl f hf).2 i) hi (μ - w i) (by
        have := h2 f hf i
        rw [hμ, map_smul] at this
        rw [sub_smul, this, add_sub_cancel_right])
      exact ⟨k + w i, by push_cast; rw [← hk]; ring⟩
end
end AbsoluteGrothendieck.DepthThreeToAllJets.IntegralWeights
