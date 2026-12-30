import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.AbelianisationKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Transfer.RestrictionIndices

namespace AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas cj)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F}

omit [IsTopologicalGroup F] in
theorem mem_hom_of_mem_weightSpace {k : ℤ} {φ : V → ℂ_[p]} (h : φ ∈ WeightHomSpan p ρ V k) : φ ∈ HomsKillingCusps p V := by
  induction h using Submodule.span_induction with
  | mem m hm => exact mem_hm_of_mem_hw p ρ hm
  | zero => exact ⟨⟨continuous_const, fun _ _ => by simp⟩, fun _ _ => rfl⟩
  | add x y _ _ hx hy =>
    exact ⟨⟨hx.1.1.add hy.1.1, fun u v => by simp only [Pi.add_apply, hx.1.2, hy.1.2]; ring⟩,
      fun r hr => by simp [hx.2 r hr, hy.2 r hr]⟩
  | smul a x _ hx => exact InnerNilpotentPart.TransferCorestriction.smul_mem_hm a hx

omit [IsTopologicalGroup F] in
theorem kl_mono {D D' : Set (ℕ × ℕ)} (h : D ⊆ D') : BidegreeSpan p ρ V D ≤ BidegreeSpan p ρ V D' :=
  Submodule.span_mono fun _ ⟨d, hd, hm⟩ => ⟨d, h hd, hm⟩

omit [IsTopologicalGroup F] in
theorem kl_pow {φ : V → ℂ_[p]} (hφ : φ ∈ WeightHomSpan p ρ V 0) (i : ℕ) : φ ^ i ∈ BidegreeSpan p ρ V {(i, 0)} := by
  induction i with
  | zero => exact Submodule.subset_span ⟨_, rfl, [], [], rfl, rfl, by simp, by simp, by simp⟩
  | succ i ih =>
    have h1 : WeightHomSpan p ρ V 0 ≤ (BidegreeSpan p ρ V {(i + 1, 0)}).comap (LinearMap.mulRight ℂ_[p] (φ ^ i)) :=
      Submodule.span_le.2 fun ψ hψ => by
        have h2 : BidegreeSpan p ρ V {(i, 0)} ≤ (BidegreeSpan p ρ V {(i + 1, 0)}).comap (LinearMap.mulLeft ℂ_[p] ψ) :=
          Submodule.span_le.2 (by
            rintro _ ⟨_, rfl, l0, l1, e0, e1, m0, m1, rfl⟩
            refine Submodule.subset_span ⟨_, rfl, ψ :: l0, l1, by simpa using e0, e1, ?_, m1, by simp [mul_assoc]⟩
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hψ
            · exact m0 x hx)
        exact h2 ih
    rw [pow_succ']
    exact h1 hφ

def extendByZeroLinear₂ (p : ℕ) [Fact p.Prime] {F : Type} [Group F] (V : Subgroup F) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) where
  toFun := xt p V 1
  map_add' f g := by funext y; simp only [xt, Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by funext y; simp only [xt, Pi.smul_apply]; split_ifs <;> simp

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem extendByZeroLinear_apply (φ : V → ℂ_[p]) (v : V) : extendByZeroLinear₂ p V φ v = φ v := by simp [extendByZeroLinear₂, xt]

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem kl_sup {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (h : Sup V κ) {m m' : F → ℂ_[p]} (e : ∀ v ∈ V, m v = m' v) :
    κ m = κ m' := by
  rw [← sub_eq_zero, ← map_sub]
  exact h _ fun v hv => by simp [e v hv]

omit [IsTopologicalGroup F] in
theorem form_eq_zero_of_monomials {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (h : Sup V κ) {D : Set (ℕ × ℕ)}
    (hD : ∀ d ∈ D, ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ Mon p ρ V d → κ m = 0) {m : F → ℂ_[p]}
    (hm : (fun v : V => m v) ∈ BidegreeSpan p ρ V D) : κ m = 0 := by
  have h1 : BidegreeSpan p ρ V D ≤ LinearMap.ker (κ ∘ₗ extendByZeroLinear₂ p V) := Submodule.span_le.2 (by
    rintro x ⟨d, hd, hx⟩
    exact hD d hd _ (by simpa only [extendByZeroLinear_apply] using hx))
  rw [kl_sup h (m' := extendByZeroLinear₂ p V fun v : V => m v) fun v hv => (extendByZeroLinear_apply (fun v : V => m v) ⟨v, hv⟩).symm]
  exact h1 hm

omit [IsTopologicalGroup F] in
theorem kl_hg {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {S : Set (ℕ × ℕ)} (h : SupportedInBidegrees p ρ V S κ) {ψ : F → ℂ_[p]}
    (hψ : (fun v : V => ψ v) ∈ WeightHomSpan p ρ V 0) {i : ℕ} (hi : (i, 0) ∉ S) : κ (ψ ^ i) = 0 :=
  form_eq_zero_of_monomials h.1 (D := {(i, 0)}) (fun d hd => h.2 d (by rw [hd]; exact hi)) (kl_pow hψ i)

structure kl_Fam (ρ : H0 →* MulAut F) (V : Subgroup F) (ψ : F → ℂ_[p]) (Φ : ℕ → F → ℂ_[p]) : Prop where
  ew : (fun v : V => ψ v) ∈ WeightHomSpan p ρ V 0
  sk : ∀ n, Φ n ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow n 1)
  z0 : ∀ y ∈ V, Φ 0 y = 0
  ex : ∀ n, ∀ w ∈ V, ∀ y ∈ V, Φ n (w * y) - Φ n w =
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ_[p]) * ψ w ^ i * Φ (n - i) y

variable {ψ : F → ℂ_[p]} {Φ : ℕ → F → ℂ_[p]}

omit [IsTopologicalGroup F] in
theorem contraction_family_eq_sum_choose (h : kl_Fam ρ V ψ Φ) {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) (n : ℕ) {y : F} (hy : y ∈ V) :
    DifferenceContractionEnd κ (Φ n) y = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ_[p]) * κ (ψ ^ i) * Φ (n - i) y := by
  have : DifferenceContractionEnd κ (Φ n) y = κ (∑ i ∈ Finset.range (n + 1), ((n.choose i : ℂ_[p]) * Φ (n - i) y) • ψ ^ i) :=
    kl_sup hκ fun w hw => by
      rw [h.ex n w hw y hy, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul]; ring
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring

omit [IsTopologicalGroup F] in
theorem contraction_family_eq_choose_mul (h : kl_Fam ρ V ψ Φ) {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {S : Set (ℕ × ℕ)} (hκ : SupportedInBidegrees p ρ V S κ) {a : ℕ}
    (hS : ∀ i, i ≠ a → (i, 0) ∉ S) (n : ℕ) {y : F} (hy : y ∈ V) :
    DifferenceContractionEnd κ (Φ n) y = (n.choose a : ℂ_[p]) * κ (ψ ^ a) * Φ (n - a) y := by
  rw [contraction_family_eq_sum_choose h hκ.1 n hy, Finset.sum_eq_single a (fun i _ hi => by rw [kl_hg hκ h.ew (hS i hi)]; ring)
    fun ha => by rw [Nat.choose_eq_zero_of_lt (by simpa using ha)]; simp]

omit [IsTopologicalGroup F] in
theorem functional_family_one_map_mul (h : kl_Fam ρ V ψ Φ) {w y : F} (hw : w ∈ V) (hy : y ∈ V) : Φ 1 (w * y) = Φ 1 w + Φ 1 y := by
  have := h.ex 1 w hw y hy
  simp [Finset.sum_range_succ, h.z0 y hy] at this
  linear_combination this

omit [IsTopologicalGroup F] in
theorem kl_hm1 (h : kl_Fam ρ V ψ Φ) : (fun v : V => Φ 1 v) ∈ HomsKillingCusps p V :=
  ⟨⟨(h.sk 1).1.1.comp continuous_subtype_val, fun u v => functional_family_one_map_mul h u.2 v.2⟩, fun r hr => by
    simpa [(h.sk 1).1.2.1] using (h.sk 1).2 1 r hr⟩

omit [IsTopologicalGroup F] in
theorem kl_cm (h : kl_Fam ρ V ψ Φ) {u v : F} (hu : u ∈ V) (hv : v ∈ V) :
    Φ 2 (cm u v) = 2 * (ψ u * Φ 1 v - ψ v * Φ 1 u) := by
  have e1 := h.ex 2 u hu v hv
  have e2 := h.ex 2 v hv u hu
  have e3 := map_mul_of_mem_abelianisationKernel p ρ (h.sk 2).1 (commutator_mem_abelianisationKernel p hu hv) (v * u)
  rw [show cm u v * (v * u) = u * v by simp [cm, mul_assoc]] at e3
  simp [Finset.sum_range_succ, h.z0 _ hu, h.z0 _ hv] at e1 e2
  linear_combination e1 - e2 - e3
end
end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
