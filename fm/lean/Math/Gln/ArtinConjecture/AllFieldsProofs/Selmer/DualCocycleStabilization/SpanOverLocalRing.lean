import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.Span
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyVersal Matrix
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem eq_X_mul_shift' {φ : PowerSeries (ZMod p)} (h : PowerSeries.constantCoeff φ = 0) :
    φ = PowerSeries.X * PowerSeries.mk fun d => PowerSeries.coeff (d + 1) φ := by
  have := PowerSeries.sub_const_eq_X_mul_shift φ
  rwa [h, map_zero, sub_zero] at this

theorem map_smul_mat {R : Type} [CommRing R] (ι : PowerSeries (ZMod p) →+* R) (a : PowerSeries (ZMod p))
    (M : Mat n (PowerSeries (ZMod p))) : (a • M).map ι = ι a • M.map ι := by
  ext i k; simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

variable {D : Setting p} {Z : Set (Place p)} {j : ℕ} {y : Arc p n}

theorem span_R (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) (hN : ¬ p ∣ n + 1) {R : Type} [CommRing R] [IsLocalRing R]
    (ι : PowerSeries (ZMod p) →+* R) (hι : IsLocalHom ι) (ρR : D.K.G →* Mat n R)
    (hρR : ∀ g : D.K.G, ρR g = (y ↑g).map ι) (m : Mat n R) :
    ι PowerSeries.X • m ∈ Submodule.span R (ρR '' (GammaSubgroupOf D : Set D.K.G)) := by
  classical
  set W := Submodule.span R (ρR '' (GammaSubgroupOf D : Set D.K.G))
  set W' : Submodule R (Mat n R) := W.comap (ι PowerSeries.X • LinearMap.id)
  set I : Ideal R := IsLocalRing.maximalIdeal R
  have memW' : ∀ M, M ∈ W' ↔ ι PowerSeries.X • M ∈ W := fun M => Iff.rfl
  have hX : ι PowerSeries.X ∈ I := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have := hι.map_nonunit _ h
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at this
    exact not_isUnit_zero this
  have oneW : (1 : Mat n R) ∈ W := Submodule.subset_span ⟨1, (GammaSubgroupOf D).one_mem, map_one ρR⟩
  have one_mem : (1 : Mat n R) ∈ W' := by rw [memW']; exact W.smul_mem _ oneW
  let Cm : Mat n (ZMod p) → Mat n R := fun A => A.map fun a => ι (PowerSeries.C a)
  have gen : ∀ A : Mat n (ZMod p), Matrix.trace A = 0 → Cm A ∈ W' ⊔ I • ⊤ := by
    intro A hA
    obtain ⟨g, hgΓ, hgA⟩ := hy.onto A hA
    let γ : D.K.G := ⟨g, Γ_le_K hgΓ⟩
    have hγ : γ ∈ GammaSubgroupOf D := hgΓ
    have hγg : (γ : 𝔾 p) = g := rfl
    set E : Mat n (PowerSeries (ZMod p)) := y g - 1
    have hres : ∀ i k, PowerSeries.constantCoeff (E i k) = 0 := by
      intro i k
      have h := hy.res g (K_le_k γ.2) i k
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at h
      exact h
    have hc1 : ∀ i k, PowerSeries.coeff 1 (E i k) = A i k := by
      intro i k
      have := congrFun (congrFun hgA i) k
      simp only [Matrix.map_apply] at this
      simp only [E, Matrix.sub_apply, map_sub, this, Matrix.one_apply]
      split_ifs <;> simp [PowerSeries.coeff_one]
    let B : Mat n (PowerSeries (ZMod p)) := Matrix.of fun i k => PowerSeries.mk fun d => PowerSeries.coeff (d + 1) (E i k)
    have hB : (PowerSeries.X : PowerSeries (ZMod p)) • B = E := by
      refine Matrix.ext fun i k => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      exact (eq_X_mul_shift' (hres i k)).symm
    have hBW : B.map ι ∈ W' := by
      rw [memW', ← map_smul_mat, hB]
      have : E.map ι = ρR γ - 1 := by
        rw [hρR, hγg]; ext a b; by_cases hab : a = b <;> simp [E, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, hab]
      rw [this]
      exact W.sub_mem (Submodule.subset_span ⟨γ, hγ, rfl⟩) oneW
    let CA : Mat n (PowerSeries (ZMod p)) := A.map PowerSeries.C
    let B₂ : Mat n (PowerSeries (ZMod p)) := Matrix.of fun i k => PowerSeries.mk fun d => PowerSeries.coeff (d + 1) ((B - CA) i k)
    have hB₂ : (PowerSeries.X : PowerSeries (ZMod p)) • B₂ = B - CA := by
      refine Matrix.ext fun i k => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      have hc : PowerSeries.constantCoeff ((B - CA) i k) = 0 := by
        simp only [B, CA, Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply, map_sub, PowerSeries.constantCoeff_C]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add, hc1, sub_self]
      exact (eq_X_mul_shift' hc).symm
    have hCm : Cm A = CA.map ι := by ext a b; simp [Cm, CA, Matrix.map_apply]
    have : Cm A = B.map ι - (B - CA).map ι := by
      rw [hCm]; ext a b; simp [Matrix.map_apply, Matrix.sub_apply]
    rw [this]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left hBW) (Submodule.mem_sup_right ?_)
    rw [← hB₂, map_smul_mat]
    exact Submodule.smul_mem_smul hX Submodule.mem_top
  have Cm_single : ∀ i k, Cm (single i k 1) = single i k 1 := by
    intro i k
    refine Matrix.ext fun a b => ?_
    simp only [Cm, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  have off : ∀ i k, i ≠ k → single i k (1 : R) ∈ W' ⊔ I • ⊤ := fun i k hik => by
    rw [← Cm_single]; exact gen _ (Matrix.trace_single_eq_of_ne i k 1 hik)
  obtain ⟨o⟩ : Nonempty (Fin (n + 1)) := inferInstance
  have dif : ∀ i, single i i (1 : R) - single o o 1 ∈ W' ⊔ I • ⊤ := fun i => by
    have h := gen (single i i 1 - single o o 1) (by rw [Matrix.trace_sub, Matrix.trace_single_eq_same,
      Matrix.trace_single_eq_same, sub_self])
    have e : Cm (single i i 1 - single o o 1) = single i i 1 - single o o 1 := by
      rw [← Cm_single, ← Cm_single]
      refine Matrix.ext fun a b => ?_
      simp [Cm, Matrix.sub_apply]
    rwa [e] at h
  have hu : IsUnit ((n + 1 : ℕ) : R) := by
    have h0 : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hN
    have h1 : IsUnit ((n + 1 : ℕ) : PowerSeries (ZMod p)) := by
      rw [← map_natCast (PowerSeries.C (R := ZMod p))]; exact (isUnit_iff_ne_zero.2 h0).map _
    have := h1.map ι
    rwa [map_natCast] at this
  have oo : single o o (1 : R) ∈ W' ⊔ I • ⊤ := by
    obtain ⟨u, hu⟩ := hu
    have e : (1 : Mat n R) = ((n + 1 : ℕ) : R) • single o o 1 + ∑ i, (single i i 1 - single o o 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, sum_single_one]
      rw [Nat.cast_smul_eq_nsmul]
      abel
    have e2 : single o o (1 : R) = (↑u⁻¹ : R) • (1 - ∑ i, (single i i 1 - single o o 1)) := by
      rw [e, add_sub_cancel_right, smul_smul, ← hu, Units.inv_mul, one_smul]
    rw [e2]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left one_mem) ?_)
    exact Submodule.sum_mem _ fun i _ => dif i
  have all : ∀ i k, single i k (1 : R) ∈ W' ⊔ I • ⊤ := fun i k => by
    by_cases h : i = k
    · subst h
      have : single i i (1 : R) = (single i i 1 - single o o 1) + single o o 1 := by abel
      rw [this]; exact Submodule.add_mem _ (dif i) oo
    · exact off i k h
  have top : (⊤ : Submodule R (Mat n R)) ≤ W' := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := I) (Module.Finite.fg_top) ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · intro M _
      rw [matrix_eq_sum_single M]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
      rw [show single i k (M i k) = M i k • single i k (1 : R) by rw [smul_single, smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (all i k)
  exact top Submodule.mem_top

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
