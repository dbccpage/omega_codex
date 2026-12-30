import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.BoundedDegreeFunctions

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
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

def bidegreeFunctionalsSubmodule (ρ : H0 →* MulAut F) (V : Subgroup F) (D : Set (ℕ × ℕ)) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := QuotientBidegreeFunctionals p ρ V D
  add_mem' {f g} hf hg := ⟨⟨hf.1.1.add hg.1.1, by simp [hf.1.2.1, hg.1.2.1], fun y => by
    convert (BidegreeSpan p ρ V D).add_mem (hf.1.2.2 y) (hg.1.2.2 y) using 1
    funext v; simp only [dy, Pi.add_apply]; ring⟩, fun y r hr => by simp only [Pi.add_apply, hf.2 y r hr, hg.2 y r hr]⟩
  zero_mem' := ⟨⟨continuous_const, rfl, fun y => by
    convert (BidegreeSpan p ρ V D).zero_mem using 1
    funext v; simp [dy]⟩, fun _ _ _ => rfl⟩
  smul_mem' c f hf := ⟨⟨hf.1.1.const_smul c, by simp [hf.1.2.1], fun y => by
    convert (BidegreeSpan p ρ V D).smul_mem c (hf.1.2.2 y) using 1
    funext v; simp only [dy, Pi.smul_apply, smul_eq_mul]; ring⟩, fun y r hr => by simp only [Pi.smul_apply, hf.2 y r hr]⟩

theorem quotientBidegreeFunctionals_eq_zero_of_bound_eq_zero {j b : ℕ} (h : j = 0 ∨ b = 0) {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b)) : f = 0 := by
  funext y
  have h1 : BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow j b) ≤ ⊥ := Submodule.span_le.2 (by
    rintro _ ⟨d, hd, -⟩
    simp only [TotalAndWeightOneDegreeBelow, Set.mem_ofPred_eq] at hd
    omega)
  simpa [dy, hf.1.2.1] using congrFun ((Submodule.mem_bot _).1 (h1 (hf.1.2.2 y))) 1

theorem of_sup {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) {m m' : F → ℂ_[p]} (h : ∀ v ∈ V, m v = m' v) :
    κ m = κ m' := sub_eq_zero.1 ((map_sub κ m m').symm.trans (hκ _ fun v hv => sub_eq_zero.2 (h v hv)))

theorem of_span {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) {S : Set (V → ℂ_[p])}
    (hS : ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ S → κ m = 0) {m : F → ℂ_[p]}
    (hm : (fun v : V => m v) ∈ Submodule.span ℂ_[p] S) : κ m = 0 := by
  have h : Submodule.span ℂ_[p] S ≤ LinearMap.ker (κ ∘ₗ extendByZeroLinear p V) := Submodule.span_le.2 fun h hh =>
    hS (xt p V 1 h) (by simpa only [xt_one_apply_coe] using hh)
  exact (of_sup hκ fun v hv => (xt_one_apply_coe (fun v : V => m v) ⟨v, hv⟩).symm).trans (h hm)

theorem exists_list_homs_prod_eq_monomial {d : ℕ × ℕ} {m : V → ℂ_[p]} (hm : m ∈ Mon p ρ V d) :
    ∃ L : List (V → ℂ_[p]), L.length = d.1 + d.2 ∧ (∀ φ ∈ L, φ ∈ HomsKillingCusps p V) ∧ m = L.prod := by
  obtain ⟨l0, l1, h0, h1, h2, h3, rfl⟩ := hm
  refine ⟨l0 ++ l1, by simp [h0, h1], fun φ hφ => ?_, by simp⟩
  rcases List.mem_append.1 hφ with h | h
  exacts [mem_hm_of_mem_hw p ρ (h2 φ h), mem_hm_of_mem_hw p ρ (h3 φ h)]

structure of_Fr (ρ : H0 →* MulAut F) (V : Subgroup F) {R : ℕ} (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ)
    (κ : Fin R → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop where
  le : ∀ i : Fin R, w i ≤ 1
  hw : ∀ i : Fin R, x i ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V (w i)
  hg : ∀ i : Fin R, SupportedInBidegrees p ρ V {(1 - w i, w i)} (κ i)
  ex : ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ HomsKillingCusps p V → ∀ u : V, m u = ∑ i, x i u * κ i m

theorem of_fr (h : TlA p ρ T V) : ∃ (R : ℕ) (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ)
    (κ : Fin R → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]), of_Fr ρ V x w κ := by
  classical
  obtain ⟨H, R, x, w, ⟨h1, h2, -, h3, ⟨h4, h5⟩, -⟩, κ, k1, k2⟩ := h.coef
  refine ⟨R, x, w, fun i => κ (Finsupp.single i 1), fun i => (h3 i).1, fun i => ⟨⟨H, h1, h2, (h3 i).2⟩, h4 i⟩,
    fun i => ?_, fun m hm u => ?_⟩
  · have e : exponentBidegree w (Finsupp.single i 1) = (1 - w i, w i) := by
      have := (h3 i).1
      rw [exponentBidegree, Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp),
        Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
      by_cases h0 : w i = 0
      · simp [h0]
      · simp [h0]; omega
    exact e ▸ k1 _
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (h5 _ hm.1 hm.2)
    have e : ∀ v : V, m v = ∑ i, a i * x i v := fun v => by simpa using (congrFun ha v).symm
    rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [k2 _ (∑ j, MvPolynomial.C (a j) * MvPolynomial.X j) m fun v => by simp [e], mul_comm]
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_X, Finsupp.single_left_inj]

variable {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ} {κ : Fin R → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem of_C (h : TlA p ρ T V) (fr : of_Fr ρ V x w κ) {j b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b))
    (i : Fin R) : DifferenceContractionEnd (κ i) f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j - 1) (b - w i)) :=
  ((h.st j b f hf).2.2.2 1 _ (supportedInBidegrees_mono p ρ (fr.hg i) (by
    rintro _ rfl; have := fr.le i; simp only [Set.mem_ofPred_eq]; omega))).2 _
    (supportedInBidegrees_mono p ρ (fr.hg i) (by rintro _ rfl; simp))

abbrev of_ev (z : F) : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := LinearMap.proj z

theorem of_eps (fr : of_Fr ρ V x w κ) (z : V) :
    SupportedInBidegrees p ρ V {d | 2 ≤ d.1 + d.2} (of_ev (z : F) - of_ev (1 : F) - ∑ i, x i z • κ i) ∧
    SupportedInBidegrees p ρ V {d | 3 ≤ d.1 + d.2} ((2 : ℂ_[p]) • (of_ev (z : F) - of_ev (1 : F) - ∑ i, x i z • κ i) -
      (of_ev ((z : F) * z) - (2 : ℂ_[p]) • of_ev (z : F) + of_ev (1 : F))) := by
  have k0 : ∀ d : ℕ × ℕ, d.1 + d.2 ≠ 1 → ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ Mon p ρ V d → ∀ i, κ i m = 0 :=
    fun d hd m hm i => (fr.hg i).2 d (by rintro rfl; have := fr.le i; simp only at hd; omega) m hm
  have key : ∀ d : ℕ × ℕ, ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ Mon p ρ V d →
      (d.1 + d.2 < 2 → m z - m 1 - ∑ i, x i z * κ i m = 0) ∧
      (d.1 + d.2 < 3 → 2 * (m z - m 1 - ∑ i, x i z * κ i m) - (m (z * z) - 2 * m z + m 1) = 0) := by
    intro d m hm
    obtain ⟨L, h1, h2, h3⟩ := exists_list_homs_prod_eq_monomial hm
    have e1 := congrFun h3 1
    have e2 := congrFun h3 z
    have e3 := congrFun h3 (z * z)
    simp only [OneMemClass.coe_one, Subgroup.coe_mul] at e1 e3
    match L, h1, h2, h3, e1, e2, e3 with
    | [], h1, _, _, e1, e2, e3 =>
      simp only [k0 d (by simp at h1; omega) m hm, e1, e2, e3]
      exact ⟨fun _ => by simp, fun _ => by simp; ring⟩
    | [φ], h1, h2, h3, e1, e2, e3 =>
      have hφ := h2 φ (by simp)
      rw [← fr.ex m (by rw [h3]; simpa using hφ) z, e1, e2, e3]
      simp only [List.prod_singleton, hφ.1.2, padicHom_map_one₂ p hφ]
      exact ⟨fun _ => by ring, fun _ => by ring⟩
    | [φ, ψ], h1, h2, _, e1, e2, e3 =>
      have hφ := h2 φ (by simp)
      have hψ := h2 ψ (by simp)
      simp only [k0 d (by simp at h1; omega) m hm, e1, e2, e3]
      refine ⟨fun h => by simp at h1; omega, fun _ => ?_⟩
      simp [hφ.1.2, hψ.1.2, padicHom_map_one₂ p hφ]
      ring
    | _ :: _ :: _ :: _, h1, _, _, _, _, _ => exact ⟨fun h => by simp at h1; omega, fun h => by simp at h1; omega⟩
  refine ⟨⟨fun m hm => ?_, fun d hd m hm => ?_⟩, ⟨fun m hm => ?_, fun d hd m hm => ?_⟩⟩
  · simp [hm z z.2, hm 1 V.one_mem, fun i => (fr.hg i).1 m hm]
  · simpa using (key d m hm).1 (by simpa using hd)
  · simp [hm z z.2, hm 1 V.one_mem, fun i => (fr.hg i).1 m hm, hm _ (V.mul_mem z.2 z.2)]
  · simpa using (key d m hm).2 (by simpa using hd)

theorem translate_sub_firstOrder_mem_quotientBidegreeFunctionals (h : TlA p ρ T V) (fr : of_Fr ρ V x w κ) {j b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow j b))
    (z : V) : tr (z : F) f - f - ∑ i, x i z • DifferenceContractionEnd (κ i) f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow (j - 2) b) := by
  convert ((h.st j b f hf).2.2.2 2 _ (of_eps fr z).1).1 using 1
  funext y
  simp [tr, DifferenceContractionEnd, hf.1.2.1]

theorem secondDifference_eq_sum_leftAction_leftAction (h : TlA p ρ T V) (fr : of_Fr ρ V x w κ) {b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 b))
    (u v : V) : tr (v : F) (tr (u : F) f - f) - (tr (u : F) f - f) =
      ∑ i, ∑ j, (x i u * x j v) • DifferenceContractionEnd (κ j) (DifferenceContractionEnd (κ i) f) := by
  have h1 := quotientBidegreeFunctionals_eq_zero_of_bound_eq_zero (Or.inl rfl) ((h.st _ _ _ (translate_sub_firstOrder_mem_quotientBidegreeFunctionals h fr hf u)).2.2.1 v v.2).2
  have h2 := fun i => sub_eq_zero.1 (quotientBidegreeFunctionals_eq_zero_of_bound_eq_zero (Or.inl rfl) (translate_sub_firstOrder_mem_quotientBidegreeFunctionals h fr (of_C h fr hf i) v))
  rw [map_sub _ (tr (u : F) f - f), map_sum] at h1
  simp only [mul_smul, ← Finset.smul_sum, ← h2, smul_sub, Finset.sum_sub_distrib, map_smul] at h1 ⊢
  linear_combination (exp := 1) h1

theorem of_tay (h : TlA p ρ T V) (fr : of_Fr ρ V x w κ) {b : ℕ} {f : F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 3 b))
    (z : V) : tr (z : F) f - f = ∑ i, x i z • DifferenceContractionEnd (κ i) f +
      (2 : ℂ_[p])⁻¹ • ∑ i, ∑ j, (x i z * x j z) • DifferenceContractionEnd (κ j) (DifferenceContractionEnd (κ i) f) := by
  have h1 := quotientBidegreeFunctionals_eq_zero_of_bound_eq_zero (Or.inl rfl) ((h.st 3 b f hf).2.2.2 3 _ (of_eps fr z).2).1
  rw [← secondDifference_eq_sum_leftAction_leftAction h fr hf]
  funext y
  have h2 := congrFun h1 y
  simp [tr, DifferenceContractionEnd, hf.1.2.1, mul_assoc] at h2 ⊢
  linear_combination 2⁻¹ * h2

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
