import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyVersal Matrix
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev GammaSubgroupOf (D : Setting p) : Subgroup D.K.G := D.Γ.subgroupOf D.K.G

theorem conj_mem_gammaSubgroupOf {D : Setting p} (g : D.K.G) (x : D.K.G) (hx : x ∈ GammaSubgroupOf D) : g * x * g⁻¹ ∈ GammaSubgroupOf D := by
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  exact Γ_conj g.2 hx

theorem natCast_ne_zero (hN : ¬ p ∣ n + 1) : ((n + 1 : ℕ) : AlgebraicClosure (ZMod p)) ≠ 0 := by
  rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
  intro h
  rw [map_eq_zero_iff _ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective, ZMod.natCast_eq_zero_iff] at h
  exact hN h

theorem card_unit (hN : ¬ p ∣ n + 1) : IsUnit ((Fintype.card (Fin (n + 1)) : ℕ) : Kb p) := by
  rw [Fintype.card_fin, ← map_natCast (PowerSeries.C (R := AlgebraicClosure (ZMod p)))]
  exact (isUnit_iff_ne_zero.2 (natCast_ne_zero hN)).map _

theorem eq_X_mul_shift {φ : Kb p} (h : PowerSeries.constantCoeff φ = 0) :
    φ = PowerSeries.X * PowerSeries.mk fun d => PowerSeries.coeff (d + 1) φ := by
  have := PowerSeries.sub_const_eq_X_mul_shift φ
  rwa [h, map_zero, sub_zero] at this

variable {D : Setting p} {Z : Set (Place p)} {j : ℕ} {y : Arc p n}

theorem span_X (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) (hN : ¬ p ∣ n + 1) (m : Mat n (Kb p)) :
    (PowerSeries.X : Kb p) • m ∈ Submodule.span (Kb p) (rho hy '' (GammaSubgroupOf D : Set D.K.G)) := by
  classical
  set W := Submodule.span (Kb p) (rho hy '' (GammaSubgroupOf D : Set D.K.G))
  set W' : Submodule (Kb p) (Mat n (Kb p)) := W.comap ((PowerSeries.X : Kb p) • LinearMap.id)
  set I : Ideal (Kb p) := IsLocalRing.maximalIdeal (Kb p)
  have memW' : ∀ M, M ∈ W' ↔ (PowerSeries.X : Kb p) • M ∈ W := fun M => Iff.rfl
  have hX : (PowerSeries.X : Kb p) ∈ I := by
    show (PowerSeries.X : Kb p) ∈ IsLocalRing.maximalIdeal (PowerSeries (AlgebraicClosure (ZMod p)))
    rw [PowerSeries.maximalIdeal_eq_span_X]; exact Ideal.subset_span rfl
  have one_mem : (1 : Mat n (Kb p)) ∈ W' := by
    rw [memW']
    refine W.smul_mem _ (Submodule.subset_span ⟨1, (GammaSubgroupOf D).one_mem, ?_⟩)
    exact map_one (rho hy)
  let Cm : Mat n (ZMod p) → Mat n (Kb p) := fun A =>
    A.map fun a => PowerSeries.C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)
  have gen : ∀ A : Mat n (ZMod p), Matrix.trace A = 0 → Cm A ∈ W' ⊔ I • ⊤ := by
    intro A hA
    obtain ⟨g, hgΓ, hgA⟩ := hy.onto A hA
    let γ : D.K.G := ⟨g, Γ_le_K hgΓ⟩
    have hγ : γ ∈ GammaSubgroupOf D := hgΓ
    have hγg : (γ : 𝔾 p) = g := rfl
    set E : Mat n (Kb p) := rho hy γ - 1
    have hres : ∀ i k, PowerSeries.constantCoeff (E i k) = 0 := by
      intro i k
      have h := hy.res g (K_le_k γ.2) i k
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at h
      have e : E i k = PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) ((y g - 1) i k) := by
        simp only [E, rho_apply, yb, hγg, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, map_sub]
        split_ifs <;> simp
      rw [e, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_zero]
    have hc1 : ∀ i k, PowerSeries.coeff 1 (E i k) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (A i k) := by
      intro i k
      have := congrFun (congrFun hgA i) k
      simp only [Matrix.map_apply] at this
      simp only [E, rho_apply, yb, hγg, Matrix.sub_apply, Matrix.map_apply, map_sub, PowerSeries.coeff_map, this,
        Matrix.one_apply]
      split_ifs <;> simp [PowerSeries.coeff_one]
    let B : Mat n (Kb p) := Matrix.of fun i k => PowerSeries.mk fun d => PowerSeries.coeff (d + 1) (E i k)
    have hB : (PowerSeries.X : Kb p) • B = E := by
      refine Matrix.ext fun i k => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      exact (eq_X_mul_shift (hres i k)).symm
    have hBW : B ∈ W' := by
      rw [memW', hB]
      refine W.sub_mem (Submodule.subset_span ⟨γ, hγ, rfl⟩) ?_
      rw [memW'] at one_mem
      have : (1 : Mat n (Kb p)) ∈ W := by
        exact Submodule.subset_span ⟨1, (GammaSubgroupOf D).one_mem, map_one (rho hy)⟩
      exact this
    let B₂ : Mat n (Kb p) := Matrix.of fun i k => PowerSeries.mk fun d => PowerSeries.coeff (d + 1) ((B - Cm A) i k)
    have hB₂ : (PowerSeries.X : Kb p) • B₂ = B - Cm A := by
      refine Matrix.ext fun i k => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      have hc : PowerSeries.constantCoeff ((B - Cm A) i k) = 0 := by
        simp only [B, Cm, Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply, map_sub, PowerSeries.constantCoeff_C]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add, hc1, sub_self]
      exact (eq_X_mul_shift hc).symm
    have : Cm A = B - (B - Cm A) := by abel
    rw [this]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left hBW) (Submodule.mem_sup_right ?_)
    rw [← hB₂]
    exact Submodule.smul_mem_smul hX Submodule.mem_top
  have Cm_single : ∀ i k, Cm (single i k 1) = single i k 1 := by
    intro i k
    refine Matrix.ext fun a b => ?_
    simp only [Cm, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  have off : ∀ i k, i ≠ k → single i k (1 : Kb p) ∈ W' ⊔ I • ⊤ := fun i k hik => by
    rw [← Cm_single]; exact gen _ (Matrix.trace_single_eq_of_ne i k 1 hik)
  obtain ⟨o⟩ : Nonempty (Fin (n + 1)) := inferInstance
  have dif : ∀ i, single i i (1 : Kb p) - single o o 1 ∈ W' ⊔ I • ⊤ := fun i => by
    have h := gen (single i i 1 - single o o 1) (by rw [Matrix.trace_sub, Matrix.trace_single_eq_same,
      Matrix.trace_single_eq_same, sub_self])
    have e : Cm (single i i 1 - single o o 1) = single i i 1 - single o o 1 := by
      rw [← Cm_single, ← Cm_single]
      refine Matrix.ext fun a b => ?_
      simp [Cm, Matrix.sub_apply]
    rwa [e] at h
  have oo : single o o (1 : Kb p) ∈ W' ⊔ I • ⊤ := by
    obtain ⟨u, hu⟩ := card_unit (n := n) hN
    have e : (1 : Mat n (Kb p)) = ((n + 1 : ℕ) : Kb p) • single o o 1 + ∑ i, (single i i 1 - single o o 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, sum_single_one]
      rw [Nat.cast_smul_eq_nsmul]
      abel
    have e2 : single o o (1 : Kb p) = (↑u⁻¹ : Kb p) • (1 - ∑ i, (single i i 1 - single o o 1)) := by
      rw [e, add_sub_cancel_right, smul_smul, Fintype.card_fin] at *
      rw [← hu, Units.inv_mul, one_smul]
    rw [e2]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left one_mem) ?_)
    exact Submodule.sum_mem _ fun i _ => dif i
  have all : ∀ i k, single i k (1 : Kb p) ∈ W' ⊔ I • ⊤ := fun i k => by
    by_cases h : i = k
    · subst h
      have : single i i (1 : Kb p) = (single i i 1 - single o o 1) + single o o 1 := by abel
      rw [this]; exact Submodule.add_mem _ (dif i) oo
    · exact off i k h
  have top : (⊤ : Submodule (Kb p) (Mat n (Kb p))) ≤ W' := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := I) (Module.Finite.fg_top) ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · intro M _
      rw [matrix_eq_sum_single M]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
      rw [show single i k (M i k) = M i k • single i k (1 : Kb p) by rw [smul_single, smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (all i k)
  exact top Submodule.mem_top

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
