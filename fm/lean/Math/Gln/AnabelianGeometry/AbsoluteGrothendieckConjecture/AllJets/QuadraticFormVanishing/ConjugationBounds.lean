import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.KernelEquations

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
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {ψ : F → ℂ_[p]} {Φ : ℕ → F → ℂ_[p]}

theorem kl_proj (hQ : ∀ D D', BidegreeSpan p ρ V D ⊓ BidegreeSpan p ρ V D' = BidegreeSpan p ρ V (D ∩ D')) {a : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (ha : SupportedInBidegrees p ρ V {(1, 0), (0, 1)} a) : ∃ a' : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], SupportedInBidegrees p ρ V {(1, 0)} a' ∧
      ∀ f ∈ kl_S ρ V, DifferenceContractionEnd a f = DifferenceContractionEnd a' f := by
  have hd : Disjoint (BidegreeSpan p ρ V {d | d.2 ≠ 0}) (BidegreeSpan p ρ V {d | d.2 = 0}) := by
    rw [disjoint_iff, hQ]
    exact Submodule.span_eq_bot.2 fun _ ⟨_, hd, _⟩ => absurd hd.2 hd.1
  obtain ⟨Q, hle, hc⟩ := hd.exists_isCompl
  let a' := a ∘ₗ extendByZeroLinear₂ p V ∘ₗ (BidegreeSpan p ρ V {d | d.2 = 0}).projection Q hc.symm ∘ₗ
    LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → F)
  have e : ∀ m : F → ℂ_[p], a' m = a (extendByZeroLinear₂ p V ((BidegreeSpan p ρ V {d | d.2 = 0}).projection Q hc.symm fun v : V => m v)) :=
    fun _ => rfl
  have e1 : ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ BidegreeSpan p ρ V {d | d.2 = 0} → a' m = a m := fun m hm => by
    rw [e, Submodule.projection_apply_of_mem_left _ hm]
    exact kl_sup ha.1 fun v hv => extendByZeroLinear_apply _ ⟨v, hv⟩
  refine ⟨a', ⟨fun m hm => ?_, fun d hd m hm => ?_⟩, fun f hf => funext fun y => ?_⟩
  · rw [e, show (fun v : V => m v) = 0 from funext fun v => hm v v.2]
    simp
  · by_cases h2 : d.2 = 0
    · rw [e1 m (Submodule.subset_span ⟨d, h2, hm⟩)]
      refine ha.2 d ?_ m hm
      rintro (h | h)
      · exact hd h
      · rw [h] at h2
        simp at h2
    · rw [e, Submodule.projection_apply_of_mem_right _ (hle (Submodule.subset_span ⟨d, h2, hm⟩))]
      simp
  · exact (e1 _ (kl_mono (fun d hd => Nat.lt_one_iff.1 hd.2) (hf.1.2.2 y))).symm

omit [IsTopologicalGroup F] in
theorem functional_family_conj (hV : V.Normal) (h : kl_Fam ρ V ψ Φ) (q : F)
    (h1 : (fun v : V => ψ (q * v * q⁻¹)) ∈ WeightHomSpan p ρ V 0) (h2 : ∀ n, (fun y => Φ n (q * y * q⁻¹)) ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow n 1)) :
    kl_Fam ρ V (fun y => ψ (q * y * q⁻¹)) fun n y => Φ n (q * y * q⁻¹) :=
  ⟨h1, h2, fun y hy => h.z0 _ (hV.conj_mem y hy q), fun n w hw y hy => by
    rw [← h.ex n _ (hV.conj_mem w hw q) _ (hV.conj_mem y hy q)]
    simp [mul_assoc]⟩

theorem kernel_equation_conj (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (h : kl_Fam ρ V ψ Φ) (q : F)
    (h' : kl_Fam ρ V (fun y => ψ (q * y * q⁻¹)) fun n y => Φ n (q * y * q⁻¹))
    {a : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (ha : SupportedInBidegrees p ρ V {(1, 0)} a)
    (hc : ∀ f ∈ kl_S ρ V, (fun y => f (q * y * q⁻¹)) ∈ kl_S ρ V ∧ ∀ z ∈ AbelianisationKernel p V,
      T f (q * z * q⁻¹) = T (fun y => f (q * y * q⁻¹)) z + DifferenceContractionEnd a f (q * z * q⁻¹))
    {x k : ℂ_[p]} (e : kl_E T V Φ x k) : kl_E T V (fun n y => Φ n (q * y * q⁻¹)) (x - a ψ) k := by
  have hK : ∀ z ∈ AbelianisationKernel p V, q * z * q⁻¹ ∈ AbelianisationKernel p V := fun z hz => ⟨hV.1.conj_mem z hz.1 q, fun φ hφ => by
    simpa [cj] using hz.2 _ (InnerNilpotentPart.TransferCorestriction.cj_mem_hm_of_normal hV.1 q⁻¹ hφ)⟩
  have A : ∀ n ≤ 3, ∀ z ∈ AbelianisationKernel p V, T (Φ (n + 1)) (q * z * q⁻¹) =
      T (fun y => Φ (n + 1) (q * y * q⁻¹)) z + (n + 1) * a ψ * Φ n (q * z * q⁻¹) := fun n hn z hz => by
    rw [(hc _ (kl_mem h (by omega))).2 z hz, kl_L1 h ha n (hK z hz).1]
  have B : ∀ n ≤ 2, ∀ z ∈ AbelianisationKernel p V, T (T (Φ (n + 2))) (q * z * q⁻¹) =
      T (T fun y => Φ (n + 2) (q * y * q⁻¹)) z + 2 * (n + 2) * a ψ * T (fun y => Φ (n + 1) (q * y * q⁻¹)) z +
        (n + 2) * (n + 1) * a ψ ^ 2 * Φ n (q * z * q⁻¹) := fun n hn z hz => by
    have m := kl_T hA (kl_mem h (n := n + 2) (by omega))
    have b := operator_congr_on_abelianisationKernel hV hA (hc _ m).1 (Submodule.add_mem _ (kl_T hA (kl_mem h' (n := n + 2) (by omega)))
      (Submodule.smul_mem _ (((n + 1 : ℕ) + 1) * a ψ) (kl_mem h' (n := n + 1) (by omega))))
      (fun y hy => A (n + 1) (by omega) y hy) z hz
    rw [(hc _ m).2 z hz, b, (operator_contraction_family_succ hV hA h ha (n := n + 1) (by omega) (hK z hz).1).2, A n (by omega) z hz,
      map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  intro z hz
  obtain ⟨e2, e3, e4⟩ := e _ (hK z hz)
  obtain ⟨a1, a2, -⟩ := kl_z1 hV hA h' hz
  have a0 := h'.z0 z hz.1
  have A1 := A 1 (by omega) z hz
  have A2 := A 2 (by omega) z hz
  have A3 := A 3 (by omega) z hz
  have B0 := B 0 (by omega) z hz
  have B1 := B 1 (by omega) z hz
  have B2 := B 2 (by omega) z hz
  simp only [Nat.reduceAdd, zero_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at A1 A2 A3 B0 B1 B2 a0 a1 a2
  rw [B0, A1, a0, a1, a2] at e2
  rw [B1, A2, A1, a1] at e3
  rw [B2, A3, A2] at e4
  exact ⟨by linear_combination e2, by linear_combination e3, by linear_combination e4⟩

theorem padicComplex_norm_add_le {u v : ℂ_[p]} {C : ℝ} (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) : ‖u + v‖ ≤ C :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
theorem padicComplex_norm_intCast_mul_le (n : ℤ) {u : ℂ_[p]} {C : ℝ} (hu : ‖u‖ ≤ C) : ‖n * u‖ ≤ C := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ n)).trans hu

theorem kl_bd (hV : IsOpenNormalOverN V) (hA : TlA p ρ T V) (h : kl_Fam ρ V ψ Φ) {x k : ℂ_[p]} (e : kl_E T V Φ x k) {A : ℝ}
    (hA1 : 1 ≤ A) (hN : ∀ f ∈ Pol p V 5, ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ y, ‖T f y‖ ≤ A * C)
    (hb : ∀ n y, ‖Φ n y‖ ≤ 1) {z : F} (hz : z ∈ AbelianisationKernel p V) (h0 : ‖Φ 2 z‖ = 1) : ‖54 * k‖ ≤ A ^ 6 := by
  have hT : ∀ f ∈ kl_S ρ V, ∀ i : ℕ, (∀ y, ‖f y‖ ≤ A ^ i) → ∀ y, ‖T f y‖ ≤ A ^ (i + 1) := fun f hf i hi y => by
    rw [pow_succ']
    exact hN f (hA.st 4 1 f hf).2.1 _ hi y
  have up : ∀ {u : ℂ_[p]} (i j : ℕ), i ≤ j → ‖u‖ ≤ A ^ i → ‖u‖ ≤ A ^ j := fun i j hij hu =>
    hu.trans (pow_le_pow_right₀ hA1 hij)
  have t0 : ∀ n y, ‖Φ n y‖ ≤ A ^ 0 := by simpa using hb
  have t1 := fun n (hn : n ≤ 4) => hT _ (kl_mem h hn) 0 (t0 n)
  have t2 := fun n (hn : n ≤ 4) => hT _ (kl_T hA (kl_mem h hn)) 1 (t1 n hn)
  have t3 := fun n (hn : n ≤ 4) => hT _ (kl_T hA (kl_T hA (kl_mem h hn))) 2 (t2 n hn)
  have m2 := kl_mem h (n := 2) (by omega)
  have m3 := kl_T hA (kl_mem h (n := 3) (by omega))
  have b := operator_congr_on_abelianisationKernel hV hA (Submodule.sub_mem _ (kl_T hA m3) m3)
    (Submodule.smul_mem _ (3 * x) (Submodule.sub_mem _ (Submodule.smul_mem _ 2 (kl_T hA m2)) m2))
    (fun y hy => (e y hy).2.1) z hz
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at b
  obtain ⟨e2, e3, e4⟩ := e z hz
  have hx : ‖3 * x‖ ≤ A ^ 3 := by
    have : 3 * x * Φ 2 z = (2 : ℤ) * T (T (T (Φ 3))) z + ((-3 : ℤ) * T (T (Φ 3)) z + T (Φ 3) z) := by
      rw [e2] at b
      push_cast
      linear_combination e3 - 2 * b
    rw [← mul_one ‖3 * x‖, ← h0, ← norm_mul, this]
    exact padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (t3 3 (by omega) z)) (padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 2 3 (by omega) (t2 3 (by omega) z)))
      (up 1 3 (by omega) (t1 3 (by omega) z)))
  have hm : ∀ {u : ℂ_[p]} (i : ℕ), ‖u‖ ≤ A ^ i → ‖3 * x * u‖ ≤ A ^ (3 + i) := fun i hu => by
    rw [norm_mul, pow_add]
    exact mul_le_mul hx hu (norm_nonneg _) (by positivity)
  have : 54 * k * Φ 2 z = (9 : ℤ) * T (T (Φ 4)) z + ((-9 : ℤ) * T (Φ 4) z + ((-24 : ℤ) * (3 * x * T (Φ 3) z) +
      ((12 : ℤ) * (3 * x * Φ 3 z) + (12 : ℤ) * (3 * x * (3 * x * Φ 2 z))))) := by
    push_cast
    linear_combination -9 * e4
  rw [← mul_one ‖54 * k‖, ← h0, ← norm_mul, this]
  exact padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 2 6 (by omega) (t2 4 le_rfl z))) (padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 1 6 (by omega) (t1 4 le_rfl z)))
    (padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 4 6 (by omega) (hm 1 (t1 3 (by omega) z))))
      (padicComplex_norm_add_le (padicComplex_norm_intCast_mul_le _ (up 3 6 (by omega) (hm 0 (t0 3 z)))) (padicComplex_norm_intCast_mul_le _ (hm 3 (hm 0 (t0 2 z)))))))
end
end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
