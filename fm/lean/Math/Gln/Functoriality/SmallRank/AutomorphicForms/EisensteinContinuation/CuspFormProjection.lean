import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.AdelicCoverTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.BumpPoincareSeries
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Basic
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer
theorem mem_int {X U : Type} (T : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ T] [MeasurableSpace U] {ν : Measure U}
    {g : U → X → ℂ} (h1 : ∀ u, g u ∈ T) (h2 : ∀ k, Integrable (fun u => g u k) ν) :
    (fun k => ∫ u, g u k ∂ν) ∈ T := by
  have e : Submodule.span ℂ (Set.range (Subtype.val : T → X → ℂ)) = T := by simp
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (Subtype.val : T → X → ℂ))) := by rwa [e]
  obtain ⟨k, τ, c, b⟩ := E4.exists_lagrange_dual_expansion (Subtype.val : T → X → ℂ)
  rw [e] at b
  have : (fun k => ∫ u, g u k ∂ν) = ∑ j, (∫ u, ∑ x ∈ (c j).support, c j x * g u x ∂ν) • (τ j).1 := funext fun k => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← integral_mul_const]
    rw [← integral_finsetSum _ fun j _ => (integrable_finsetSum _ fun x _ => (h2 x).const_mul _).mul_const _]
    refine integral_congr_ae (.of_forall fun u => (congrFun (b _ (h1 u)) k).trans ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.sum]
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (τ j).2
section idem
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsHaarMeasure]
theorem idem (T : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ T] (hc : ∀ τ ∈ T, Continuous τ)
    (hl : ∀ τ ∈ T, ∀ k, (fun k' => τ (k * k')) ∈ T) : ∃ e : K → ℂ, Continuous e ∧
    (∀ τ ∈ T, ∫ k, e k * τ k ∂ν = τ 1) ∧ (∀ k, (fun k' => e (k'⁻¹ * k)) ∈ T) ∧ ∀ k, star (e k⁻¹) = e k := by
  have ci : ∀ a b : T, Continuous fun k => a.1 k * starRingEnd ℂ (b.1 k) := fun a b =>
    (hc _ a.2).mul (Complex.continuous_conj.comp (hc _ b.2))
  obtain ⟨E, he⟩ := riesz (V := T) (fun a b => ∫ k, a.1 k * starRingEnd ℂ (b.1 k) ∂ν)
    (fun a b c => by
      simp only [Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (cont_int _ (ci a c)) (cont_int _ (ci b c)))
    (fun z a c => by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul])
    (fun a b => by rw [← integral_conj]; simp [mul_comm])
    (fun a h => Subtype.ext ((Continuous.ae_eq_iff_eq ν (hc _ a.2) continuous_zero).1
      (Data.ae_eq_zero_of_integral_mul_conj_eq_zero (cont_int _ (ci a a)) h))) (LinearMap.proj 1 ∘ₗ T.subtype)
  have rep : ∀ τ ∈ T, ∫ k, starRingEnd ℂ (E.1 k) * τ k ∂ν = τ 1 := fun τ h =>
    (integral_congr_ae (.of_forall fun k => mul_comm _ _)).trans (he ⟨τ, h⟩).symm
  have sym : ∀ k, starRingEnd ℂ (E.1 k⁻¹) = E.1 k := fun k => by
    have h1 := rep _ (hl _ E.2 k)
    have h2 := rep _ (hl _ E.2 k⁻¹)
    rw [mul_one] at h1 h2
    rw [← h1, ← h2, ← integral_conj, ← integral_mul_left_eq_self _ k]
    simp [mul_comm]
  refine ⟨fun k => starRingEnd ℂ (E.1 k), Complex.continuous_conj.comp (hc _ E.2), rep, fun k => ?_, fun k => ?_⟩
  · convert hl _ E.2 k⁻¹ using 2 with k'
    rw [← sym (k⁻¹ * k'), mul_inv_rev, inv_inv]
  · exact congrArg star (sym k)
end idem
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)}
def innerProductOn (μ : Measure H) (D : Set H) (a b : H → ℂ) : ℂ := ∫ g in D, a g * starRingEnd ℂ (b g) ∂μ
theorem integrable_mul_conj_of_memLp_two {a b : H → ℂ} (ha : MemLp a 2 (μ.restrict D)) (hb : MemLp b 2 (μ.restrict D)) :
    Integrable (fun g => a g * starRingEnd ℂ (b g)) (μ.restrict D) := ha.integrable_mul hb.star
theorem innerProductOn_add_left {a a' b : H → ℂ} (ha : MemLp a 2 (μ.restrict D)) (ha' : MemLp a' 2 (μ.restrict D))
    (hb : MemLp b 2 (μ.restrict D)) : innerProductOn μ D (a + a') b = innerProductOn μ D a b + innerProductOn μ D a' b := by
  simp only [innerProductOn, Pi.add_apply, add_mul]; exact integral_add (integrable_mul_conj_of_memLp_two ha hb) (integrable_mul_conj_of_memLp_two ha' hb)
theorem innerProductOn_smul_left (c : ℂ) (a b : H → ℂ) : innerProductOn μ D (c • a) b = c * innerProductOn μ D a b := by
  simp only [innerProductOn, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem innerProductOn_conj_symm (a b : H → ℂ) : innerProductOn μ D a b = starRingEnd ℂ (innerProductOn μ D b a) := by
  rw [innerProductOn, innerProductOn, ← integral_conj]; simp [mul_comm]
theorem innerProductOn_sub_right {a b b' : H → ℂ} (ha : MemLp a 2 (μ.restrict D)) (hb : MemLp b 2 (μ.restrict D))
    (hb' : MemLp b' 2 (μ.restrict D)) : innerProductOn μ D a (b - b') = innerProductOn μ D a b - innerProductOn μ D a b' := by
  simp only [innerProductOn, Pi.sub_apply, map_sub, mul_sub]; exact integral_sub (integrable_mul_conj_of_memLp_two ha hb) (integrable_mul_conj_of_memLp_two ha hb')
theorem innerProductOn_smul_right (c : ℂ) (a b : H → ℂ) : innerProductOn μ D a (c • b) = starRingEnd ℂ c * innerProductOn μ D a b := by
  rw [innerProductOn_conj_symm, innerProductOn_smul_left, map_mul, ← innerProductOn_conj_symm]
def ContinuousInvariantL2 (Γ : Subgroup H) (μ : Measure H) (D : Set H) : Submodule ℂ (H → ℂ) where
  carrier := {φ | Continuous φ ∧ (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) ∧ MemLp φ 2 (μ.restrict D)}
  zero_mem' := ⟨continuous_zero, fun _ _ _ => rfl, MemLp.zero⟩
  add_mem' a b := ⟨a.1.add b.1, fun γ h g => by simp [a.2.1 γ h, b.2.1 γ h], a.2.2.add b.2.2⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, fun γ h g => by simp [a.2.1 γ h], a.2.2.const_smul c⟩
theorem mem_continuousL2_of_mem_cuspidal {φ} (h : φ ∈ C2 Γ 𝒩 μ D) : φ ∈ ContinuousInvariantL2 Γ μ D := ⟨h.1, h.2.1, h.2.2.1⟩
theorem eq_zero_of_innerProductOn_self_eq_zero (hD : IsFundamentalDomain Γ D μ) {a : H → ℂ} (ha : a ∈ ContinuousInvariantL2 Γ μ D) (h : innerProductOn μ D a a = 0) : a = 0 :=
  WhittakerL2Bounds.zero_of_norm hD ha.1 ha.2.1 (by
    rw [lintegral_congr_ae ((Data.ae_eq_zero_of_integral_mul_conj_eq_zero (integrable_mul_conj_of_memLp_two ha.2.2 ha.2.2) h).mono fun g hg => by
      show ‖a g‖ₑ ^ 2 = 0
      rw [hg]; simp)]
    simp)
theorem innerProductOn_rightTranslation (hD : IsFundamentalDomain Γ D μ) {a b : H → ℂ} (ha : a ∈ ContinuousInvariantL2 Γ μ D) (hb : b ∈ ContinuousInvariantL2 Γ μ D) (y) :
    innerProductOn μ D (rt y a) (rt y b) = innerProductOn μ D a b :=
  WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right hD (f := fun g => a g * starRingEnd ℂ (b g)) (fun γ h g => by rw [ha.2.1 γ h, hb.2.1 γ h]) y
theorem rightTranslation_mem_continuousL2 (hD : IsFundamentalDomain Γ D μ) {a : H → ℂ} (ha : a ∈ ContinuousInvariantL2 Γ μ D) (y) : rt y a ∈ ContinuousInvariantL2 Γ μ D :=
  ⟨ha.1.comp (continuous_mul_const y), fun γ h g => by rw [rt, rt, mul_assoc, ha.2.1 γ h],
    (WhittakerL2Bounds.eLpNorm_mul_right_restrict hD ha.2.1 y).trans_lt ha.2.2⟩
theorem proj_abs (hD : IsFundamentalDomain Γ D μ) (K : Subgroup H) [CompactSpace K] {ρ ρ' : Submodule ℂ (H → ℂ)}
    (hρ : ClosedInv Γ 𝒩 μ D ρ) (hρ' : ClosedInv Γ 𝒩 μ D ρ')
    (adm : ∀ σ, σ = ρ ∨ σ = ρ' → ∀ T : Submodule ℂ (K → ℂ), FiniteDimensional ℂ T → ∃ W : Submodule ℂ (H → ℂ),
      FiniteDimensional ℂ W ∧ ∀ φ ∈ σ, (∀ a, (fun κ : K => φ (a * κ.1)) ∈ T) → φ ∈ W)
    {c} (hc : c ∈ ContinuousInvariantL2 Γ μ D) (T : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ T]
    (hT : ∀ a, (fun κ : K => c (a * κ.1)) ∈ T) : ∃ u ∈ ρ ⊔ ρ', ∀ χ ∈ ρ ⊔ ρ', innerProductOn μ D χ (c - u) = 0 := by
  set T0 : Submodule ℂ (K → ℂ) := Submodule.span ℂ (Set.range fun a (κ : K) => c (a * κ.1)) with hT0
  have : FiniteDimensional ℂ T0 := Submodule.finiteDimensional_of_le (S₂ := T)
    (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hT a))
  obtain ⟨e, ce, rep, lef, sym⟩ := idem (Measure.haar : Measure K) T0 (fun τ h => by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨a, rfl⟩ := h; exact hc.1.comp (by fun_prop)
    | zero => exact continuous_zero
    | add _ _ _ _ a b => exact a.add b
    | smul z _ _ a => exact a.const_smul z) (fun τ h k => by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨a, rfl⟩ := h; exact Submodule.subset_span ⟨a * k.1, by simp [mul_assoc]⟩
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul z _ _ a => exact Submodule.smul_mem _ z a)
  let Ty : Submodule ℂ (H → ℂ) := ⨅ a, T0.comap (LinearMap.funLeft ℂ ℂ fun κ : K => a * κ.1)
  have mTy : ∀ φ, φ ∈ Ty ↔ ∀ a, (fun κ : K => φ (a * κ.1)) ∈ T0 := fun φ => Submodule.mem_iInf _
  have fd : ∀ σ, σ = ρ ∨ σ = ρ' → FiniteDimensional ℂ (σ ⊓ Ty : Submodule ℂ (H → ℂ)) := fun σ h => by
    obtain ⟨W, h1, h2⟩ := adm σ h T0 inferInstance
    exact Submodule.finiteDimensional_of_le (S₂ := W) fun φ hφ => h2 φ hφ.1 ((mTy φ).1 hφ.2)
  have := fd ρ (.inl rfl)
  have := fd ρ' (.inr rfl)
  set U := (ρ ⊓ Ty) ⊔ (ρ' ⊓ Ty)
  have U1 : U ≤ ρ ⊔ ρ' := sup_le_sup inf_le_left inf_le_left
  have U2 : U ≤ Ty := sup_le inf_le_right inf_le_right
  have S1 : ρ ⊔ ρ' ≤ ContinuousInvariantL2 Γ μ D := sup_le (fun _ h => mem_continuousL2_of_mem_cuspidal (hρ.1 h)) fun _ h => mem_continuousL2_of_mem_cuspidal (hρ'.1 h)
  have L : ∀ a : U, MemLp a.1 2 (μ.restrict D) := fun a => (S1 (U1 a.2)).2.2
  obtain ⟨u, hu⟩ := riesz (V := U) (fun a b => innerProductOn μ D a.1 b.1) (fun a b c => innerProductOn_add_left (L a) (L b) (L c))
    (fun z a c => innerProductOn_smul_left z _ _) (fun a b => innerProductOn_conj_symm _ _)
    (fun a h => Subtype.ext (eq_zero_of_innerProductOn_self_eq_zero hD (S1 (U1 a.2)) h))
    ⟨⟨fun a => innerProductOn μ D a.1 c, fun a b => innerProductOn_add_left (L a) (L b) hc.2.2⟩, fun z a => innerProductOn_smul_left z _ _⟩
  have m := (ContinuousInvariantL2 Γ μ D).sub_mem hc (S1 (U1 u.2))
  have cs := HasCompactSupport.of_compactSpace e
  have fix : WhittakerL2Bounds.conv (Measure.haar : Measure K) Subtype.val e (c - u.1) = c - u.1 := funext fun g => by
    have := rep _ ((mTy _).1 (Ty.sub_mem ((mTy c).2 fun a => Submodule.subset_span ⟨a, rfl⟩) (U2 u.2)) g)
    simpa [WhittakerL2Bounds.conv] using this
  have key : ∀ σ, ClosedInv Γ 𝒩 μ D σ → σ ⊓ Ty ≤ U → ∀ χ ∈ σ, innerProductOn μ D χ (c - u.1) = 0 := fun σ hσ le χ hχ => by
    have x := mem_continuousL2_of_mem_cuspidal (hσ.1 hχ)
    have a := E2.adj (ν := (Measure.haar : Measure K)) hD continuous_subtype_val ce cs m.1 m.2.1 m.2.2
      x.1 x.2.1 x.2.2
    have e1 : WhittakerL2Bounds.conv (Measure.haar : Measure K) (fun x : K => (x.1)⁻¹) (star e) χ =
        WhittakerL2Bounds.conv (Measure.haar : Measure K) Subtype.val e χ := funext fun g => by
      rw [WhittakerL2Bounds.conv, WhittakerL2Bounds.conv, ← integral_inv_eq_self]
      simp [sym]
    rw [fix, e1] at a
    have mem : WhittakerL2Bounds.conv (Measure.haar : Measure K) Subtype.val e χ ∈ σ ⊓ Ty := by
      refine ⟨WhittakerL2Bounds.conv_mem hD continuous_subtype_val.measurable (cont_int _ ce)
        (E2.lb continuous_subtype_val cs x.1) hσ hχ, (mTy _).2 fun g => ?_⟩
      have : (fun κ : K => WhittakerL2Bounds.conv (Measure.haar : Measure K) Subtype.val e χ (g * κ.1)) =
          fun κ => ∫ k : K, (χ (g * k.1) • fun k' : K => e (k'⁻¹ * k)) κ ∂Measure.haar := funext fun κ => by
        rw [WhittakerL2Bounds.conv, ← integral_mul_left_eq_self _ κ⁻¹]
        simp [mul_assoc, mul_comm (χ _)]
      rw [this]
      have xc := x.1
      exact mem_int T0 (fun k => T0.smul_mem _ (lef k)) fun κ => cont_int _ (by
        simp only [Pi.smul_apply]; fun_prop)
    rw [innerProductOn, ← a]
    exact (innerProductOn_sub_right (L ⟨_, le mem⟩) hc.2.2 (L u)).trans (sub_eq_zero.2 (hu ⟨_, le mem⟩))
  refine ⟨u.1, U1 u.2, fun χ hχ => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hχ
  rw [innerProductOn_add_left (mem_continuousL2_of_mem_cuspidal (hρ.1 ha)).2.2 (mem_continuousL2_of_mem_cuspidal (hρ'.1 hb)).2.2 m.2.2, key ρ hρ le_sup_left a ha,
    key ρ' hρ' le_sup_right b hb, add_zero]
end EisensteinContinuation.D
