import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.LeadingForms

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
  {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ} {κ : Fin R → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem weightHom_mem_monomials {k : ℕ} (hk : k ≤ 1) {φ : V → ℂ_[p]} (hφ : φ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V k) : φ ∈ Mon p ρ V (1 - k, k) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · exact ⟨[φ], [], rfl, rfl, by simpa using hφ, by simp, by simp⟩
  · exact ⟨[], [φ], rfl, rfl, by simp, by simpa using hφ, by simp⟩

theorem weightHom_mul_weightHom_mem_monomials {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) {φ ψ : V → ℂ_[p]} (hφ : φ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V a)
    (hψ : ψ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V b) : φ * ψ ∈ Mon p ρ V (2 - (a + b), a + b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · exact ⟨[φ, ψ], [], rfl, rfl, by simpa using ⟨hφ, hψ⟩, by simp, by simp⟩
  · exact ⟨[φ], [ψ], rfl, rfl, by simpa using hφ, by simpa using hψ, by simp⟩
  · exact ⟨[ψ], [φ], rfl, rfl, by simpa using hψ, by simpa using hφ, by simp [mul_comm]⟩
  · exact ⟨[], [φ, ψ], rfl, rfl, by simp, by simpa using ⟨hφ, hψ⟩, by simp⟩

theorem mul_mem_QQ_two_zero {φ ψ : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V 0) (hψ : ψ ∈ WeightHomSpan p ρ V 0) : φ * ψ ∈ BidegreeSpan p ρ V {(2, 0)} := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    induction hψ using Submodule.span_induction with
    | mem ψ hψ => exact Submodule.subset_span ⟨_, rfl, weightHom_mul_weightHom_mem_monomials (a := 0) (b := 0) (by simp) (by simp) hφ hψ⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hb
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hb

theorem of_ge (h : TlA p ρ T V) {j b a : ℕ} {m : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hm : SupportedInBidegrees p ρ V {d | d.2 = a} m)
    {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) {c : ℂ_[p]} (hc : f ∈ T.maxGenEigenspace c) :
    DifferenceContractionEnd m f ∈ T.maxGenEigenspace (c - a) := by
  rw [Module.End.mem_maxGenEigenspace] at hc ⊢
  obtain ⟨k, hk⟩ := hc
  refine ⟨k, ?_⟩
  induction k generalizing f with
  | zero => simp only [pow_zero, Module.End.one_apply] at hk ⊢; rw [hk, map_zero]
  | succ k ih =>
    have h1 := (h.functionalCondition j f (quotientBidegreeFunctionals_mono p ρ V (fun d hd => hd.1) hf).1 m hm.1).2 a hm
    have h2 : (T - c • 1) f ∈ bidegreeFunctionalsSubmodule ρ V (TotalAndWeightOneDegreeBelow j b) :=
      Submodule.sub_mem _ (h.st j b f hf).1 (Submodule.smul_mem (bidegreeFunctionalsSubmodule ρ V (TotalAndWeightOneDegreeBelow j b)) c hf)
    have h3 := ih h2 (by rwa [pow_succ, Module.End.mul_apply] at hk)
    rw [pow_succ, Module.End.mul_apply, ← h3]
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, h1]
    module

variable (cx : nilpotentPartDerivationHypotheses ρ T l y V g α β)
include cx

theorem sub_smul_one_mem_quotientFunctionsDegreeLT {j : ℕ} {e : F → ℂ_[p]} (he : e ∈ quotientFunctionsDegreeLT p V j) (c : ℂ_[p]) : (T - c • 1) e ∈ quotientFunctionsDegreeLT p V j :=
  Submodule.sub_mem _ ⟨(cx.bas.st j e he.1).1, (cx.bas.st j e he.1).2.2 he.2⟩ (Submodule.smul_mem _ c he)

theorem pow_sub_smul_one_vanishes_on_subgroup {j : ℕ} (c : ℂ_[p]) (n : ℕ) : ∀ e ∈ quotientFunctionsDegreeLT p V j, (∀ v ∈ V, e v = 0) → ∀ v ∈ V, ((T - c • 1) ^ n) e v = 0 := by
  induction n with
  | zero => intro e _ h; simpa using h
  | succ n ih =>
    intro e he h
    rw [pow_succ, Module.End.mul_apply]
    refine ih _ (sub_smul_one_mem_quotientFunctionsDegreeLT cx he c) fun v hv => ?_
    simp [h v hv, cx.bas.loc j V cx.op.2.1 e he.1 h v hv]

theorem of_Thom {j : ℕ} {e : F → ℂ_[p]} (he : e ∈ quotientFunctionsDegreeLT p V (j + 2)) {φ ψ : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V 0)
    (hψ : ψ ∈ WeightHomSpan p ρ V 1) (h : ∀ v : V, e v = φ v + ψ v) (v : V) : T e v = ψ v := by
  have h1 := of_mono cx.op (Nat.le_add_left 2 j) (cx.bas.ext φ (ew_le_homSubmodule 0 hφ))
  have h2 := cx.bas.wt _ 1 ψ hψ _ (Submodule.sub_mem _ he h1).1 (fun v => by simp [h, xt_one_apply_coe]) v
  have h3 := cx.bas.wt _ 0 φ hφ _ h1.1 (xt_one_apply_coe φ) v
  rw [map_sub, Pi.sub_apply, h3] at h2
  simpa using h2

theorem mem_weightSpace_zero_or_one_of_eigenvalue_ne {j : ℕ} {e : F → ℂ_[p]} (he : e ∈ quotientFunctionsDegreeLT p V (j + 2)) (hm : (fun v : V => e v) ∈ HomsKillingCusps p V) {c : ℂ_[p]}
    {n : ℕ} (h : ∀ v ∈ V, ((T - c • 1) ^ n) e v = 0) :
    (c ≠ 1 → (fun v : V => e v) ∈ WeightHomSpan p ρ V 0) ∧ (c ≠ 0 → (fun v : V => e v) ∈ WeightHomSpan p ρ V 1) ∧
      (c ≠ 0 → c ≠ 1 → (fun v : V => e v) = 0) := by
  obtain ⟨φ, hφ, ψ, hψ, e0⟩ := cx.bas.dec _ hm
  have key : ∀ n : ℕ, ((T - c • 1) ^ n) e ∈ quotientFunctionsDegreeLT p V (j + 2) ∧
      ∀ v : V, ((T - c • 1) ^ n) e v = ((-c) ^ n • φ) v + ((1 - c) ^ n • ψ) v := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using he, fun v => by simpa using congrFun e0 v⟩
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨sub_smul_one_mem_quotientFunctionsDegreeLT cx ih.1 c, fun v => ?_⟩
      have := of_Thom cx ih.1 (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hψ) ih.2 v
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, Pi.smul_apply, this,
        ih.2 v, smul_eq_mul]
      ring
  have k1 : (1 - c) ^ n • ψ = 0 := funext fun v =>
    (of_Thom cx (key n).1 (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hψ) (key n).2 v).symm.trans
      (cx.bas.loc _ V cx.op.2.1 _ (key n).1.1 h v v.2)
  have k0 : (-c) ^ n • φ = 0 := funext fun v => by
    have := (key n).2 v
    rw [k1, h v v.2, Pi.zero_apply, add_zero] at this
    exact this.symm
  have z1 : c ≠ 1 → ψ = 0 := fun hc => (smul_eq_zero.1 k1).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hc.symm))
  have z0 : c ≠ 0 → φ = 0 := fun hc => (smul_eq_zero.1 k0).resolve_left (pow_ne_zero _ (neg_ne_zero.2 hc))
  rw [e0]
  exact ⟨fun h => by rwa [z1 h, add_zero], fun h => by rwa [z0 h, zero_add], fun h h' => by rw [z0 h, z1 h', add_zero]⟩

theorem leftAction_frame_mem_maxGenEigenspace_sub (fr : of_Fr ρ V x w κ) {j b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) {c : ℂ_[p]}
    (hc : f ∈ T.maxGenEigenspace c) (i : Fin R) : DifferenceContractionEnd (κ i) f ∈ T.maxGenEigenspace (c - w i) :=
  of_ge cx.tl.toTlA (supportedInBidegrees_mono p ρ (fr.hg i) (by rintro _ rfl; rfl)) hf hc

theorem leftAction_leftAction_mem_weightSpace (fr : of_Fr ρ V x w κ) {b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 b)) {c : ℂ_[p]}
    (hc : f ∈ T.maxGenEigenspace c) (i j : Fin R) :
    (c - w i - w j ≠ 1 → (fun v : V => DifferenceContractionEnd (κ j) (DifferenceContractionEnd (κ i) f) v) ∈ WeightHomSpan p ρ V 0) ∧
      (c - w i - w j ≠ 0 → (fun v : V => DifferenceContractionEnd (κ j) (DifferenceContractionEnd (κ i) f) v) ∈ WeightHomSpan p ρ V 1) ∧
      (c - w i - w j ≠ 0 → c - w i - w j ≠ 1 → (fun v : V => DifferenceContractionEnd (κ j) (DifferenceContractionEnd (κ i) f) v) = 0) := by
  have h1 := of_C cx.tl.toTlA fr hf i
  have h2 := of_C cx.tl.toTlA fr h1 j
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 (leftAction_frame_mem_maxGenEigenspace_sub cx fr h1 (leftAction_frame_mem_maxGenEigenspace_sub cx fr hf hc i) j)
  exact mem_weightSpace_zero_or_one_of_eigenvalue_ne cx (j := 0) (mem_boundedDegree_succ_of_mem_filtration cx h2) (by simpa only [h2.1.2.1, sub_zero] using of_hom2 (mem_boundedDegree_succ_of_mem_filtration cx h2))
    (n := n) fun v _ => by rw [hn]; rfl

theorem cubicLeadingForm_eq_sum_pureTensor (fr : of_Fr ρ V x w κ) {b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 b)) :
    cubicLeadingForm α β f = ∑ i, ∑ j, pureTripleTensor (of_res α β (x i)) (of_res α β (x j))
      (of_res α β fun v : V => DifferenceContractionEnd (κ j) (DifferenceContractionEnd (κ i) f) v) := by
  funext r s t
  have := congrFun (secondDifference_eq_sum_leftAction_leftAction cx.tl.toTlA fr hf ⟨_, surfaceGenerator_mem_subgroup α β r⟩ ⟨_, surfaceGenerator_mem_subgroup α β s⟩) (gn α β t)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  refine Eq.trans ?_ this
  simp only [cubicLeadingForm_apply, dif, tr, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, mul_one, hf.1.2.1]
  ring

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
