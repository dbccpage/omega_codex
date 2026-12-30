import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.SecondOrderExpansion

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

structure nilpotentPartDerivationHypotheses (ρ : H0 →* MulAut F) (T : Module.End ℂ_[p] (F → ℂ_[p])) (l y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (V : Subgroup F) (g : ℕ) (α β : Fin g → V) : Prop where
  op : IsOpenNormalOverN V
  tl : DerivativeWeightProps p ρ T V
  bas : Bas p ρ T V
  gen : Gen p ρ V g α β
  ts : IsSemisimplePart₂ T (SemisimplePart T)
  der : ∀ j : ℕ, ∀ f ∈ Pol p V j, FactorsThroughCuspQuotient f → FactorsThroughCuspQuotient ((T - SemisimplePart T) f) ∧ (T - SemisimplePart T) f 1 = 0 ∧
      ((∀ v ∈ V, f v = 0) → ∀ v ∈ V, (T - SemisimplePart T) f v = 0) ∧
      (∀ u ∈ V, ∀ v ∈ V, (T - SemisimplePart T) f (u * v) =
        (T - SemisimplePart T) (fun z : F => f (z * v)) u + (T - SemisimplePart T) (fun z : F => f (u * z)) v) ∧
      ∀ j' : ℕ, ∀ f' ∈ Pol p V j', FactorsThroughCuspQuotient f' → (T - SemisimplePart T) (f * f') = (T - SemisimplePart T) f * f' + f * (T - SemisimplePart T) f'
  real : ∀ (n : ℕ) (τ : List (Fin g × Bool) → ℂ_[p]), n ≤ 4 →
    (∀ u v : List (Fin g × Bool), u.length + v.length + 2 = n →
      ∑ i : Fin g, (τ (u ++ (i, false) :: (i, true) :: v) - τ (u ++ (i, true) :: (i, false) :: v)) = 0) →
    ∃ f ∈ Pol p V (n + 1), FactorsThroughCuspQuotient f ∧ (0 < n → f 1 = 0) ∧
      ∀ u : List (Fin g × Bool), u.length = n → dif (u.map (gn α β)) f = τ u
  hl : SupportedInBidegrees p ρ V {(1, 0)} l
  y31 : PYy p ρ T l V y (TotalAndWeightOneDegreeBelow 3 1)
  y2 : PYy p ρ T l V y (TotalDegreeBelow 2)
  yk : ∀ f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 2 2), ∀ k : ℂ_[p], k ≠ 0 → f ∈ T.maxGenEigenspace k → y f = 0
  yq : ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ BidegreeSpan p ρ V (TotalDegreeBelow 3) → y (fun w => m w - m 1) = -l m

def of_Ad (y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Module.End ℂ_[p] (F → ℂ_[p]) where
  toFun f := fun z => y fun w => f (w * z) - f (z * w)
  map_add' f g := by
    funext z
    rw [Pi.add_apply, ← map_add]
    congr 1
    funext w
    simp only [Pi.add_apply]; ring
  map_smul' a f := by
    funext z
    rw [RingHom.id_apply, Pi.smul_apply, ← map_smul]
    congr 1
    funext w
    simp only [Pi.smul_apply, smul_eq_mul]; ring
def of_E (T : Module.End ℂ_[p] (F → ℂ_[p])) (y : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Module.End ℂ_[p] (F → ℂ_[p]) :=
  T - SemisimplePart T + of_Ad y

theorem of_E_app (f : F → ℂ_[p]) (z : F) : of_E T y f z = (T - SemisimplePart T) f z + y fun w => f (w * z) - f (z * w) := rfl

theorem weightSpace_le_filtrationQuotient {k : ℕ} (hk : k ≤ 1) {D : Set (ℕ × ℕ)} (hD : (1 - k, k) ∈ D) : WeightHomSpan p ρ V k ≤ BidegreeSpan p ρ V D :=
  Submodule.span_mono fun φ hφ => ⟨_, hD, by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · exact ⟨[φ], [], rfl, rfl, by simpa using hφ, by simp, by simp⟩
    · exact ⟨[], [φ], rfl, rfl, by simp, by simpa using hφ, by simp⟩⟩

theorem mem_monomialSpan_of_sub_const_mem_homs (h : Bas p ρ T V) {j : ℕ} (hj : 2 ≤ j) {m : V → ℂ_[p]} {a : ℂ_[p]} (hm : (fun v : V => m v - a) ∈ HomsKillingCusps p V) :
    m ∈ BidegreeSpan p ρ V (TotalDegreeBelow j) := by
  obtain ⟨φ, h0, ψ, h1, e⟩ := h.dec _ hm
  have h2 : (1 : V → ℂ_[p]) ∈ BidegreeSpan p ρ V (TotalDegreeBelow j) := Submodule.subset_span
    ⟨(0, 0), by simp only [TotalDegreeBelow, Set.mem_ofPred_eq]; omega, [], [], rfl, rfl, by simp, by simp, by simp⟩
  convert Submodule.add_mem _ (Submodule.add_mem _ (weightSpace_le_filtrationQuotient (k := 0) (by simp) (show _ ∈ TotalDegreeBelow j from hj) h0)
    (weightSpace_le_filtrationQuotient (k := 1) (by simp) (show _ ∈ TotalDegreeBelow j from hj) h1)) (Submodule.smul_mem _ a h2) using 1
  funext v
  simp [← e]

theorem of_toResidueSubringTrunc (hV : IsOpenNormalOverN V) {j : ℕ} {D : Set (ℕ × ℕ)} {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V j) (h1 : f 1 = 0)
    (h : ∀ u ∈ V, (fun v : V => f (v * u) - f v) ∈ BidegreeSpan p ρ V D) : ∃ e ∈ QuotientBidegreeFunctionals p ρ V D, ∀ v ∈ V, e v = f v := by
  obtain ⟨e, e1, e2, e3, e4⟩ := of_ext hV hf
  refine ⟨e, ⟨⟨e1, (e3 1 V.one_mem).trans h1, fun z => ?_⟩, e2⟩, e3⟩
  obtain ⟨u, hu, e5⟩ := e4 z
  convert h u hu using 1
  funext v
  simp only [dy, e5 v v.2, e3 v v.2]

variable (cx : nilpotentPartDerivationHypotheses ρ T l y V g α β)
include cx

theorem mem_boundedDegree_succ_of_mem_filtration {j b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) : f ∈ quotientFunctionsDegreeLT p V (j + 1) :=
  ⟨(cx.tl.st j b f hf).2.1, hf.2⟩

theorem correctedDerivative_congr_of_eqOn {j : ℕ} {f f' : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V j) (hf' : f' ∈ quotientFunctionsDegreeLT p V j) (h : ∀ v ∈ V, f v = f' v) :
    ∀ z ∈ V, of_E T y f z = of_E T y f' z := by
  intro z hz
  have h1 := (quotientFunctionsDegreeLT p V j).sub_mem hf hf'
  have h2 := (cx.der j _ h1.1 h1.2).2.2.1 (fun v hv => sub_eq_zero.2 (h v hv)) z hz
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at h2
  rw [of_E_app, of_E_app, h2, of_sup cx.y2.1 fun v hv => ?_]
  simp only [h _ (V.mul_mem hv hz), h _ (V.mul_mem hz hv)]

theorem of_Esk {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalDegreeBelow 3)) (z : F) : of_E T y f z = CorrectedNilpotentPart T l f z - RightDefectOperator y f z := by
  have h := cx.yq (fun w => f (w * z) - f w) (hf.1.2.2 z)
  have e : (fun w => f (w * z) - f (z * w)) =
      (fun w => f (w * z) - f w - (f (1 * z) - f 1)) - fun w => f (z * w) - f z - f w := by
    funext w; simp only [Pi.sub_apply, one_mul, hf.1.2.1]; ring
  rw [of_E_app, e, map_sub, h]
  show _ = (T - SemisimplePart T) f z - l _ - y _
  ring

theorem correctedDerivative_const (a : ℂ_[p]) : of_E T y (fun _ => a) = 0 := by
  have h := of_cst (p := p) cx.op 1 0
  have h1 := (cx.der _ _ h.1 h.2).2.2.2.2 _ _ h.1 h.2
  have h2 : (T - SemisimplePart T) (1 : F → ℂ_[p]) = 0 := by
    change (T - SemisimplePart T) ((1 : F → ℂ_[p]) * 1) = (T - SemisimplePart T) 1 * 1 + 1 * (T - SemisimplePart T) 1 at h1
    simpa only [mul_one, one_mul, left_eq_add] using h1
  funext z
  have e : (fun _ : F => a) = a • (1 : F → ℂ_[p]) := by funext w; simp
  rw [of_E_app, show (fun w : F => a - a) = 0 from funext fun _ => sub_self a, map_zero, e, map_smul, h2]
  simp

theorem correctedDerivation_eq_zero_of_degree_lt_three {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V 3) : ∀ z ∈ V, of_E T y f z = 0 := by
  intro z hz
  have h1 := (quotientFunctionsDegreeLT p V 3).sub_mem hf (of_cst cx.op (f 1) 2)
  obtain ⟨e, he, e1⟩ := of_toResidueSubringTrunc (ρ := ρ) (D := TotalDegreeBelow 2) cx.op h1 (by simp) fun u hu =>
    mem_monomialSpan_of_sub_const_mem_homs cx.bas le_rfl (of_hom2 (rightDifference_mem_quotientFunctionsDegreeLT cx.op h1 hu))
  have h2 := correctedDerivative_congr_of_eqOn cx (mem_boundedDegree_succ_of_mem_filtration cx (dg_self_eq_dj 2 ▸ he)) h1 e1 z hz
  rw [of_Esk cx (quotientBidegreeFunctionals_mono p ρ V (fun d hd => Nat.lt_succ_of_lt hd) he), cx.y2.2 e he z hz, sub_self, map_sub,
    correctedDerivative_const cx, sub_zero] at h2
  exact h2.symm

theorem correctedDerivative_mul {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V j) {u v : F} (hu : u ∈ V) (hv : v ∈ V) :
    of_E T y f (u * v) = of_E T y f u + of_E T y f v + (of_E T y (fun z => f (z * v) - f z) u +
      of_E T y (fun z => f (u * z) - f z) v) := by
  have h : of_E T y f (u * v) = of_E T y (fun z => f (z * v)) u + of_E T y (fun z => f (u * z)) v := by
    have e : (fun w => f (w * (u * v)) - f (u * v * w)) =
        (fun w => f (w * u * v) - f (u * w * v)) + fun w => f (u * (w * v)) - f (u * (v * w)) := by
      funext w; simp only [Pi.add_apply, mul_assoc]; ring
    rw [of_E_app, of_E_app, of_E_app, (cx.der j f hf.1 hf.2).2.2.2.1 u hu v hv, e, map_add]
    ring
  rw [h, show (fun z => f (z * v) - f z) = (fun z => f (z * v)) - f from rfl,
    show (fun z => f (u * z) - f z) = (fun z => f (u * z)) - f from rfl, map_sub, map_sub]
  simp only [Pi.sub_apply]
  ring

theorem correctedDerivation_mul_of_degree_lt_four {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V 4) {u v : F} (hu : u ∈ V) (hv : v ∈ V) :
    of_E T y f (u * v) = of_E T y f u + of_E T y f v := by
  rw [correctedDerivative_mul cx hf hu hv, correctedDerivation_eq_zero_of_degree_lt_three cx (rightDifference_mem_quotientFunctionsDegreeLT cx.op hf hv) u hu, correctedDerivation_eq_zero_of_degree_lt_three cx (leftDifference_mem_quotientFunctionsDegreeLT cx.op hf hu) v hv]
  ring

theorem correctedDerivation_eq_zero_of_mem_normalSubgroup {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ quotientFunctionsDegreeLT p V j) {r : F} (hr : r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) :
    of_E T y f r = 0 := by
  have h := cx.der j f hf.1 hf.2
  have h1 := h.1 1 r hr
  rw [one_mul, h.2.1] at h1
  have e : (fun w => f (w * r) - f (r * w)) = 0 := by
    funext w
    have := hf.2 w _ (ClosedNormalSubgroupData.nrm.conj_mem r hr w⁻¹)
    simp only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] at this
    simp [hf.2 w r hr, this]
  rw [of_E_app, h1, e, map_zero, add_zero]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
