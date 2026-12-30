import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E2
open WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H}
theorem lf (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) {K : Set H} (hK : IsCompact K) :
    LocallyFinite fun γ : Γ => {g | γ.1 * g ∈ K} := fun g => by
  obtain ⟨N, hN, hg⟩ := exists_compact_mem_nhds g
  refine ⟨N, hg, ((hΓ _ (hK.mul hN.inv)).preimage Subtype.val_injective.injOn).subset ?_⟩
  rintro γ ⟨x, h1, h2⟩
  exact ⟨⟨_, h1, x⁻¹, Set.inv_mem_inv.2 h2, by simp⟩, γ.2⟩
theorem poincare_exists_invariant_bounded_extension (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) {B : Set H} (hB : IsCompact B)
    (h1 : ∀ γ ∈ Γ, ∀ b ∈ B, γ * b ∈ B → γ = 1) {θ : H → ℂ} (hθ : Continuous θ) :
    ∃ Ψ : H → ℂ, Continuous Ψ ∧ (∀ γ ∈ Γ, ∀ g, Ψ (γ * g) = Ψ g) ∧ (∃ C, ∀ g, ‖Ψ g‖ ≤ C) ∧
      ∀ b ∈ B, Ψ b = θ b := by
  have cl : IsClosed (⋃ γ : {γ : Γ // γ ≠ 1}, {g | γ.1.1 * g ∈ B}) :=
    ((lf hΓ hB).comp_injective Subtype.val_injective).isClosed_iUnion fun γ =>
      hB.isClosed.preimage (continuous_const_mul _)
  obtain ⟨f, f1, f0, fc, -⟩ := exists_continuous_one_zero_of_isCompact hB cl (Set.disjoint_left.2
    fun b hb hb' => by
      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hb'
      exact γ.2 (Subtype.ext (h1 _ γ.1.2 b hb hγ)))
  let Ψ : H → ℂ := fun g => ∑ᶠ γ : Γ, (f (γ.1 * g) : ℂ) * θ (γ.1 * g)
  have hc : Continuous Ψ := continuous_finsum (fun γ => by fun_prop) ((lf hΓ fc).subset fun γ g hg =>
    subset_tsupport f fun h => hg (by simp [h]))
  have hi : ∀ γ ∈ Γ, ∀ g, Ψ (γ * g) = Ψ g := fun γ hγ g => by
    simp only [Ψ]
    rw [← finsum_comp_equiv (Equiv.mulRight (⟨γ, hγ⟩ : Γ)) (f := fun δ : Γ => (f (δ.1 * g) : ℂ) * θ (δ.1 * g))]
    simp [mul_assoc]
  obtain ⟨C, hC⟩ := fc.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨Ψ, hc, hi, ⟨max C 0, fun g => ?_⟩, fun b hb => ?_⟩
  · by_cases h : ∃ γ : Γ, f (γ.1 * g) ≠ 0
    · obtain ⟨γ, h⟩ := h
      rw [← hi _ γ.2]; exact (hC _ (subset_tsupport f h)).trans (le_max_left _ _)
    · push Not at h
      simp [Ψ, h]
  · refine (finsum_eq_single _ 1 fun γ hγ => ?_).trans (by simp [f1 hb])
    rw [f0 (Set.mem_iUnion.2 ⟨⟨γ⁻¹, inv_ne_one.2 hγ⟩, by simpa using hb⟩)]; simp
section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
  [IsFiniteMeasureOnCompacts ν] [SFinite ν] {j : X → H} {α : X → ℂ} {φ Ψ : H → ℂ}
theorem lb (hj : Continuous j) (h : HasCompactSupport α) (hc : Continuous φ) : LocallyBoundedOnSupport j α φ := fun K hK => by
  obtain ⟨C, hC⟩ := (hK.mul (h.isCompact.image hj)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun g hg x hx => hC _ (Set.mul_mem_mul hg ⟨x, subset_tsupport _ hx, rfl⟩)⟩
variable [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
theorem conv_L2 (hD : IsFundamentalDomain Γ D μ) (hj : Continuous j) (hα : Continuous α)
    (hs : HasCompactSupport α) (c : Continuous φ) (i : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g)
    (l : MemLp φ 2 (μ.restrict D)) : Continuous (WhittakerL2Bounds.conv ν j α φ) ∧
      (∀ γ ∈ Γ, ∀ g, WhittakerL2Bounds.conv ν j α φ (γ * g) = WhittakerL2Bounds.conv ν j α φ g) ∧ MemLp (WhittakerL2Bounds.conv ν j α φ) 2 (μ.restrict D) :=
  have := conv_C2 (ν := ν) (𝒩 := ∅) hD hj.measurable (hα.integrable_of_hasCompactSupport hs) (lb hj hs c)
    ⟨c, i, l, fun _ h => h.elim⟩
  ⟨this.1, this.2.1, this.2.2.1⟩
theorem adj (hD : IsFundamentalDomain Γ D μ) (hj : Continuous j) (hα : Continuous α)
    (hs : HasCompactSupport α) (c : Continuous φ) (i : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g)
    (l : MemLp φ 2 (μ.restrict D)) (c' : Continuous Ψ) (i' : ∀ γ ∈ Γ, ∀ g, Ψ (γ * g) = Ψ g)
    (l' : MemLp Ψ 2 (μ.restrict D)) :
    ∫ g in D, WhittakerL2Bounds.conv ν (fun x => (j x)⁻¹) (star α) Ψ g * starRingEnd ℂ (φ g) ∂μ =
      ∫ g in D, Ψ g * starRingEnd ℂ (WhittakerL2Bounds.conv ν j α φ g) ∂μ := by
  have hi : Integrable (star α) ν := hα.star.integrable_of_hasCompactSupport (hs.comp_left (star_zero ℂ))
  have h1 := pair (μ := μ.restrict D) hi (measurable_uncurry_mul_right hj.inv.measurable c') l'.eLpNorm_ne_top
    (fun x _ => (eLpNorm_mul_right_restrict hD i' (j x)⁻¹).le) l.star
  have h2 := pair (μ := μ.restrict D) hi (measurable_uncurry_mul_right hj.measurable c.star) l.star.eLpNorm_ne_top
    (fun x _ => (eLpNorm_mul_right_restrict hD (f := star φ) (fun γ h g => congrArg star (i γ h g)) (j x)).le) l'
  refine h1.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h2.symm.trans
    (integral_congr_ae (ae_of_all _ fun g => ?_))))
  · simp only [Pi.inv_apply]
    rw [← setIntegral_fundamentalDomain_mul_right hD (f := fun g => Ψ (g * (j x)⁻¹) * star φ g) (fun γ h g => by
      simp only [mul_assoc, i' γ h, Pi.star_apply, i γ h]) (j x)]
    simp [mul_comm]
  · simp only [WhittakerL2Bounds.conv, ← integral_conj, map_mul]; rw [mul_comm]; rfl
end
theorem cusp_abs (hB : InBruhat) {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsHaarMeasure] [ν.IsInvInvariant] {j : X →* H} (hj : Continuous j) {α : X → ℂ}
    (hα : Continuous α) (hs : HasCompactSupport α) {Ψ : H → ℂ} (c : Continuous Ψ) [Countable Γ]
    (i : ∀ γ ∈ Γ, ∀ g, Ψ (γ * g) = Ψ g) {U : Subgroup H} [LocallyCompactSpace U] {ρ E} (q : IsQ Γ U ρ E)
    {N : Subgroup X} (hN : IsClosed (N : Set X)) (νN : Measure N) [νN.IsHaarMeasure]
    [νN.IsMulRightInvariant] (hjN : ∀ a ∈ N, j a ∈ U) (h0 : ∀ x y, ∫ a, α (x * a.1 * y) ∂νN = 0)
    {g' : H} (hg : ∀ x, g' * j x = j x * g') (y : X) :
    ∫ u in E, WhittakerL2Bounds.conv ν (fun x => (j x)⁻¹) α Ψ (u.1 * (g' * j y)) ∂ρ = 0 := by
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have := fubini_integral_conv_mul_swap (ν := ν) hj.inv.measurable (hα.integrable_of_hasCompactSupport hs) c (lb hj.inv hs c)
    q.2.2.1 hK hEK q.2.1.nullMeasurableSet (c := fun _ => 1) measurable_const (by simp) (g' * j y)
  simp only [mul_one, Pi.inv_apply] at this
  refine this.trans ?_
  rw [← integral_inv_eq_self, ← integral_mul_left_eq_self _ y⁻¹]
  simp only [_root_.mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  have cc : Continuous fun x => ∫ u in E, Ψ (u.1 * (g' * j x)) ∂ρ :=
    ConstantTermBlocks.SymplecticTransfer.IsQ.cont q (f := fun x u => Ψ (u.1 * (g' * j x))) (by fun_prop)
  have c1 : Continuous fun x => α (x⁻¹ * y) := by fun_prop
  have s1 : HasCompactSupport fun x => α (x⁻¹ * y) :=
    hs.comp_homeomorph ((Homeomorph.inv X).trans (Homeomorph.mulRight y))
  refine bruhat hB ν hN νN (c1.mul cc) ((c1.mul cc).integrable_of_hasCompactSupport s1.mul_right) fun x => ?_
  have e : ∀ a : N, ∫ u in E, Ψ (u.1 * (g' * j (a.1 * x))) ∂ρ = ∫ u in E, Ψ (u.1 * (g' * j x)) ∂ρ := fun a => by
    rw [← q.integral_mul_right (f := fun u => Ψ (u.1 * (g' * j x))) (fun γ h u => by
      simp only [Subgroup.coe_mul, mul_assoc, i _ h]) ⟨j a, hjN _ a.2⟩]
    simp only [map_mul, ← mul_assoc g', hg a, Subgroup.coe_mul, mul_assoc]
  have := locallyCompactSpace_closed_subgroup hN
  have := haar_inv_of_right νN
  simp only [e, integral_mul_const]
  rw [← integral_inv_eq_self]
  simp [h0]
end SymplecticTransfer.E2
