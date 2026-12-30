import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.CorrectedDerivation

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorTraceBound (dif)
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas HasBilinearPart om)
open AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {l y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
  {g : ℕ} {α β : Fin g → V}

omit [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] in
theorem surfaceGenerator_mem_subgroup (α β : Fin g → V) (r : Fin g × Bool) : gn α β r ∈ V := by
  unfold gn; split_ifs; exacts [(β _).2, (α _).2]

def of_res (α β : Fin g → V) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (Fin g × Bool → ℂ_[p]) :=
  LinearMap.funLeft ℂ_[p] ℂ_[p] fun r => ⟨gn α β r, surfaceGenerator_mem_subgroup α β r⟩
def cubicLeadingForm (α β : Fin g → V) : (F → ℂ_[p]) →ₗ[ℂ_[p]] (Fin g × Bool → Fin g × Bool → Fin g × Bool → ℂ_[p]) where
  toFun f := fun r s t => dif [gn α β r, gn α β s, gn α β t] f
  map_add' f f' := by funext r s t; simp only [dif, Pi.add_apply]; ring
  map_smul' a f := by funext r s t; simp only [dif, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem cubicLeadingForm_apply (f : F → ℂ_[p]) (r s t : Fin g × Bool) :
    cubicLeadingForm α β f r s t = dif [gn α β r, gn α β s, gn α β t] f := rfl

theorem intersectionFormOnCoords_restrict (φ ψ : V → ℂ_[p]) : intersectionFormOnCoords (of_res α β φ) (of_res α β ψ) = om p α β φ ψ := rfl

theorem of_tri (hV : IsOpenNormalOverN V) {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V 4) (u v : V) :
    (fun w : V => dif [(w : F), u, v] f) ∈ HomsKillingCusps p V ∧ (fun w : V => dif [(u : F), w, v] f) ∈ HomsKillingCusps p V ∧
      (fun w : V => dif [(u : F), v, w] f) ∈ HomsKillingCusps p V := by
  refine ⟨?_, ?_, ?_⟩
  · convert of_hom2 (rightDifference_mem_quotientFunctionsDegreeLT hV (rightDifference_mem_quotientFunctionsDegreeLT hV hf v.2) u.2) using 2
    simp only [dif, mul_one, one_mul, mul_assoc]; ring
  · convert of_hom2 (leftDifference_mem_quotientFunctionsDegreeLT hV (rightDifference_mem_quotientFunctionsDegreeLT hV hf v.2) u.2) using 2
    simp only [dif, mul_one, one_mul, mul_assoc]; ring
  · convert of_hom2 (leftDifference_mem_quotientFunctionsDegreeLT hV (leftDifference_mem_quotientFunctionsDegreeLT hV hf u.2) v.2) using 2
    simp only [dif, mul_one]

variable (cx : nilpotentPartDerivationHypotheses ρ T l y V g α β)
include cx

theorem of_inj {φ ψ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) (hψ : ψ ∈ HomsKillingCusps p V) (h : of_res α β φ = of_res α β ψ) : φ = ψ := by
  funext v
  have := cx.gen.surface₃.bd _ ((homsKillingCuspsSubmodule p V).sub_mem hφ hψ) 0 le_rfl (fun i =>
    ⟨norm_le_zero_iff.2 (sub_eq_zero.2 (congrFun h (i, false))),
      norm_le_zero_iff.2 (sub_eq_zero.2 (congrFun h (i, true)))⟩) v
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem of_form {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V 4) (τ : V → V → V → ℂ_[p])
    (h1 : ∀ u v : V, (fun w => τ w u v) ∈ HomsKillingCusps p V ∧ (fun w => τ u w v) ∈ HomsKillingCusps p V ∧ τ u v ∈ HomsKillingCusps p V)
    (h : ∀ r s t, cubicLeadingForm α β f r s t = τ ⟨_, surfaceGenerator_mem_subgroup α β r⟩ ⟨_, surfaceGenerator_mem_subgroup α β s⟩ ⟨_, surfaceGenerator_mem_subgroup α β t⟩) (u v w : V) :
    dif [(u : F), v, w] f = τ u v w :=
  congrFun (of_inj cx (of_tri cx.op hf v w).1 (h1 v w).1 (funext fun r =>
    congrFun (of_inj cx (of_tri cx.op hf ⟨_, surfaceGenerator_mem_subgroup α β r⟩ w).2.1 (h1 _ w).2.1 (funext fun s =>
      congrFun (of_inj cx (of_tri cx.op hf ⟨_, surfaceGenerator_mem_subgroup α β r⟩ ⟨_, surfaceGenerator_mem_subgroup α β s⟩).2.2 (h1 _ _).2.2
        (funext fun t => h r s t)) w)) v)) u

theorem of_ker {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V 4) (h : cubicLeadingForm α β f = 0) : ∀ z ∈ V, of_E T y f z = 0 := by
  have h0 := of_form cx hf (fun _ _ _ => 0)
    (fun _ _ => ⟨(homsKillingCuspsSubmodule p V).zero_mem, (homsKillingCuspsSubmodule p V).zero_mem, (homsKillingCuspsSubmodule p V).zero_mem⟩) fun r s t => by rw [h]; rfl
  obtain ⟨e, e1, e2, e3, e4⟩ := of_ext cx.op hf
  have he : e ∈ quotientFunctionsDegreeLT p V 3 := ⟨⟨e1, fun L hL hn z => by
    obtain ⟨u, hu, e5⟩ := e4 z
    match L, hL, hn with
    | [a, b, c], hL, _ =>
      have ha := hL a (by simp)
      have hb := hL b (by simp)
      have hc := hL c (by simp)
      have k1 := h0 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
      have k2 := iteratedDifference_eq_zero_of_quotientFunctionsDegreeLT hf (l := [a, b, c, u]) (by simpa using ⟨ha, hb, hc, hu⟩) rfl
      simp only [dif, mul_one, e5 _ (V.mul_mem ha (V.mul_mem hb hc)), e5 _ (V.mul_mem hb hc), e5 _ (V.mul_mem ha hc),
        e5 _ (V.mul_mem ha hb), e5 a ha, e5 b hb, e5 c hc, e5 1 V.one_mem]
      simp only [dif, mul_one, one_mul, mul_assoc] at k1 k2 ⊢
      linear_combination k1 + k2⟩, e2⟩
  exact fun z hz => (correctedDerivative_congr_of_eqOn cx (of_mono cx.op (by omega) he) hf e3 z hz).symm.trans (correctedDerivation_eq_zero_of_degree_lt_three cx he z hz)

theorem of_n : ∃ n : (Fin g × Bool → Fin g × Bool → Fin g × Bool → ℂ_[p]) →ₗ[ℂ_[p]] (Fin g × Bool → ℂ_[p]),
    ∀ f ∈ quotientFunctionsDegreeLT p V 4, n (cubicLeadingForm α β f) = fun r => of_E T y f (gn α β r) :=
  of_fac (quotientFunctionsDegreeLT p V 4) (cubicLeadingForm α β) (LinearMap.funLeft ℂ_[p] ℂ_[p] (gn α β) ∘ₗ of_E T y) fun _ hf h =>
    funext fun r => of_ker cx hf h _ (surfaceGenerator_mem_subgroup α β r)

theorem contraction_quadraticLeadingForm_eq_zero {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V 3) : of_con (fun r s => dif [gn α β r, gn α β s] f) = 0 := by
  refine of_rel α β f (fun u v => dif [u, v] f) (fun u _ v _ => ?_) (fun u hu u' hu' v hv => ?_) ?_
  · simp only [dif, mul_one]; ring
  · have := iteratedDifference_eq_zero_of_quotientFunctionsDegreeLT hf (l := [u, u', v]) (by simpa using ⟨hu, hu', hv⟩) rfl
    simp only [dif, mul_one, mul_assoc] at this ⊢
    linear_combination this
  · simpa using hf.2 1 _ cx.gen.rl

theorem contraction_cubicLeadingForm_eq_zero {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V 4) :
    (∀ c, of_con (fun a b => cubicLeadingForm α β f a b c) = 0) ∧ ∀ a, of_con (cubicLeadingForm α β f a) = 0 :=
  ⟨fun c => (of_con_congr fun a b => by simp only [cubicLeadingForm_apply, dif, mul_one, one_mul, mul_assoc]; ring).trans
    (contraction_quadraticLeadingForm_eq_zero cx (rightDifference_mem_quotientFunctionsDegreeLT cx.op hf (surfaceGenerator_mem_subgroup α β c))), fun a => contraction_quadraticLeadingForm_eq_zero cx (leftDifference_mem_quotientFunctionsDegreeLT cx.op hf (surfaceGenerator_mem_subgroup α β a))⟩

theorem exists_cubicLeadingForm_eq_of_contraction_eq_zero (τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → ℂ_[p]) (h1 : ∀ c, of_con (fun a b => τ a b c) = 0)
    (h2 : ∀ a, of_con (τ a) = 0) : ∃ f ∈ quotientFunctionsDegreeLT p V 4, f 1 = 0 ∧ cubicLeadingForm α β f = τ := by
  obtain ⟨f, f1, f2, f3, f4⟩ := cx.real 3 (fun L => match L with | [a, b, c] => τ a b c | _ => 0) (by omega)
    (fun u v h => match u, v, h with
      | [], [c], _ => h1 c
      | [a], [], _ => h2 a
      | [], [], h => by simp at h
      | [], _ :: _ :: _, h => by simp at h
      | [_], _ :: _, h => by simp at h
      | _ :: _ :: _, _, h => by simp at h; omega)
  exact ⟨f, ⟨f1, f2⟩, f3 (by omega), by funext r s t; exact f4 [r, s, t] rfl⟩

theorem of_key {n : (Fin g × Bool → Fin g × Bool → Fin g × Bool → ℂ_[p]) →ₗ[ℂ_[p]] (Fin g × Bool → ℂ_[p])}
    (hn : ∀ f ∈ quotientFunctionsDegreeLT p V 4, n (cubicLeadingForm α β f) = fun r => of_E T y f (gn α β r)) : of_Key n := by
  intro σ h1 h2 h3
  obtain ⟨f, f1, f2, -, f4⟩ := cx.real 4 (fun L => match L with | [a, b, c, d] => σ a b c d | _ => 0) le_rfl
    (fun u v h => match u, v, h with
      | [], [c, d], _ => h1 c d
      | [a], [d], _ => h2 a d
      | [a, b], [], _ => h3 a b
      | [], [], h => by simp at h
      | [], [_], h => by simp at h
      | [], _ :: _ :: _ :: _, h => by simp at h
      | [_], [], h => by simp at h
      | [_], _ :: _ :: _, h => by simp at h; omega
      | [_, _], _ :: _, h => by simp at h
      | _ :: _ :: _ :: _, _, h => by simp at h; omega)
  have hf : f ∈ quotientFunctionsDegreeLT p V 5 := ⟨f1, f2⟩
  have h := of_rel α β (of_E T y f) (fun u v => of_E T y (fun z => f (z * v) - f z) u +
      of_E T y (fun z => f (u * z) - f z) v) (fun u hu v hv => by
    rw [correctedDerivative_mul cx hf hu hv, correctedDerivation_eq_zero_of_mem_normalSubgroup cx hf (Subgroup.one_mem _), sub_zero]) (fun u hu u' hu' v hv => by
    have e : (fun z => f (u * u' * z) - f z) = (fun z => f (u * z) - f z) + (fun z => f (u' * z) - f z) +
        fun z => f (u * (u' * z)) - f (u' * z) - (f (u * z) - f z) := by
      funext z; simp only [Pi.add_apply, mul_assoc]; ring
    rw [correctedDerivation_mul_of_degree_lt_four cx (rightDifference_mem_quotientFunctionsDegreeLT cx.op hf hv) hu hu', e, map_add, map_add, Pi.add_apply, Pi.add_apply,
      correctedDerivation_eq_zero_of_degree_lt_three cx (leftDifference_mem_quotientFunctionsDegreeLT cx.op (leftDifference_mem_quotientFunctionsDegreeLT cx.op hf hu) hu') v hv]
    ring) (by rw [correctedDerivation_eq_zero_of_mem_normalSubgroup cx hf cx.gen.rl, correctedDerivation_eq_zero_of_mem_normalSubgroup cx hf (Subgroup.one_mem _)])
  refine (of_con_congr fun r s => ?_).trans h
  have e1 : (fun a b c => σ a b c s) = cubicLeadingForm α β fun z => f (z * gn α β s) - f z := by
    funext a b c
    refine (f4 [a, b, c, s] rfl).symm.trans ?_
    simp only [List.map, cubicLeadingForm_apply, dif, mul_one, one_mul, mul_assoc]; ring
  have e2 : σ r = cubicLeadingForm α β fun z => f (gn α β r * z) - f z := by
    funext a b c
    exact (f4 [r, a, b, c] rfl).symm
  rw [e1, e2, hn _ (rightDifference_mem_quotientFunctionsDegreeLT cx.op hf (surfaceGenerator_mem_subgroup α β s)), hn _ (leftDifference_mem_quotientFunctionsDegreeLT cx.op hf (surfaceGenerator_mem_subgroup α β r))]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
