import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.HodgeTateWeights.WeightOneLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements

namespace AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
open AbsoluteGrothendieck.L0 (chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)}
variable {F : Type} [Group F] [TopologicalSpace F] {ρ : H0 →* MulAut F}
  {ι : Type} [Fintype ι] {e : ι → (⊤ : Subgroup F)} {π : ι → F → ℤ_[p]}
  {m : ℕ} {A : Fin m → Subgroup F} {f : Fin m → H0 → F}

open Classical in
def ht_ac (hk : ∀ (a : Fin m) (σ : H0), ∀ d ∈ A a, f a σ * ρ σ d * (f a σ)⁻¹ ∈ A a) (σ : padicInertiaSubgroup p)
    (y : Σ a : Fin m, A a) : Σ a : Fin m, A a :=
  if h : σ ∈ H0 then ⟨y.1, ⟨_, hk y.1 ⟨σ, h⟩ y.2 y.2.2⟩⟩ else y

theorem exists_weight_vectors_mod_killing_homs [IsTopologicalGroup F] [T2Space F] (hR : ht_Rep e π)
    (hk : ∀ (a : Fin m) (σ : H0), ∀ d ∈ A a, f a σ * ρ σ d * (f a σ)⁻¹ ∈ A a)
    (hW : ∀ (a : Fin m) (φ : A a → ℂ_[p]), isContinuousHomToCp p (A a) φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : A a → ℂ_[p] | isContinuousHomToCp p (A a) ψ ∧ ∃ w : ℤ, (w = 0 ∨ w = 1) ∧ ∀ (σ : H0) (d d' : A a),
        (d' : F) = f a σ * ρ σ d * (f a σ)⁻¹ →
          ψ d' = chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ w * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ψ d})
    (W : Submodule ℂ_[p] ((⊤ : Subgroup F) → ℂ_[p])) (hWH : W ≤ ContinuousPadicComplexHoms p ⊤)
    (hst : ∀ σ : H0, ∀ φ ∈ W, ht_tw ρ σ φ ∈ W) :
    ∃ (r : ℕ) (φ : Fin r → (⊤ : Subgroup F) → ℂ_[p]) (k : Fin r → ℤ), (∀ i, φ i ∈ W ∧ (k i = 0 ∨ k i = 1) ∧
      ∀ σ : H0, ∀ d ∈ {d : F | ∃ a, d ∈ A a},
        φ i (iso0_t (ρ σ d)) = cyclotomicCharPow p σ (k i) * (σ : padicInertiaSubgroup p) • φ i (iso0_t d)) ∧
      W ≤ ht_K p {d : F | ∃ a, d ∈ A a} ⊔ Submodule.span ℂ_[p] (Set.range φ) := by
  classical
  let R : ((⊤ : Subgroup F) → ℂ_[p]) →ₗ[ℂ_[p]] ((Σ a : Fin m, A a) → ℂ_[p]) :=
    LinearMap.funLeft ℂ_[p] ℂ_[p] fun y => iso0_t (y.2 : F)
  let U : (∀ a : Fin m, A a → ℂ_[p]) →ₗ[ℂ_[p]] ((Σ a : Fin m, A a) → ℂ_[p]) :=
    { toFun := fun v y => v y.1 y.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hac : ∀ φ : (⊤ : Subgroup F) → ℂ_[p], isContinuousHomToCp p ⊤ φ → ∀ (σ : padicInertiaSubgroup p) (h : σ ∈ H0) y,
      R φ (ht_ac hk σ y) = φ (iso0_t (ρ ⟨σ, h⟩ y.2)) := by
    intro φ hφ σ h y
    rw [ht_ac, dif_pos h, ← AbsoluteGrothendieck.CurveSurfaceGroup.wt_quo_conj hφ (iso0_t (f y.1 ⟨σ, h⟩)⁻¹)]
    exact congrArg φ (Subtype.ext (by simp [iso0_t]))
  have := FiniteDimensional.span_of_finite ℂ_[p]
    (Set.finite_range fun j => fun u : (⊤ : Subgroup F) => (rankOneBaseCp p).ι (π j u))
  have : FiniteDimensional ℂ_[p] W := Submodule.finiteDimensional_of_le (hWH.trans (ht_fd hR))
  obtain ⟨r, v, k, hv, -, hsp⟩ := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra.stableSubspaceWeightBasis_holds p (Σ a : Fin m, A a) (ht_ac hk) H0 {k | k = 0 ∨ k = 1}
    (W.map R) inferInstance (by
      rintro _ ⟨φ, hφ, rfl⟩
      have e1 : R φ = U (∑ a, Pi.single a fun d : A a => φ (iso0_t (d : F))) := by
        rw [Finset.univ_sum_single fun a => fun d : A a => φ (iso0_t (d : F))]
        rfl
      rw [e1, map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      have h1 := hW a (fun d => φ (iso0_t (d : F))) ⟨(hWH hφ).1.comp (continuous_subtype_val.subtype_mk _),
        fun u v => (hWH hφ).2 (iso0_t (u : F)) (iso0_t (v : F))⟩
      refine (Submodule.span_le (p := (AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightFunctionSpan p (ht_ac hk) H0 {k | k = 0 ∨ k = 1}).comap
        (U ∘ₗ LinearMap.single ℂ_[p] (fun a => A a → ℂ_[p]) a))).2 ?_ h1
      rintro ψ ⟨-, w, hw, hψ⟩
      refine Submodule.subset_span ⟨w, hw, fun σ hσ y => ?_⟩
      obtain ⟨b, d⟩ := y
      rw [ht_ac, dif_pos hσ]
      change (Pi.single a ψ : ∀ a : Fin m, A a → ℂ_[p]) b _ = _ * σ • (Pi.single a ψ : ∀ a : Fin m, A a → ℂ_[p]) b d
      by_cases h : b = a
      · subst h
        rw [Pi.single_eq_same, chiPow_eq]
        exact hψ ⟨σ, hσ⟩ d _ rfl
      · rw [Pi.single_eq_of_ne h, Pi.zero_apply, Pi.zero_apply, ht_zeroFirstPair, mul_zero]) (by
      rintro σ hσ _ ⟨φ, hφ, rfl⟩
      refine ⟨ht_tw ρ ⟨σ, hσ⟩ φ, hst _ φ hφ, funext fun y => ?_⟩
      rw [hac φ (hWH hφ) σ hσ]
      rfl)
  have hl : ∀ i, ∃ φ ∈ W, R φ = v i := fun i => hsp.le (Submodule.subset_span ⟨i, rfl⟩)
  choose φ hφ hφv using hl
  refine ⟨r, φ, k, fun i => ⟨hφ i, (hv i).1, ?_⟩, fun ψ hψ => ?_⟩
  · rintro σ d ⟨a, hd⟩
    have h := (hv i).2 σ σ.2 ⟨a, ⟨d, hd⟩⟩
    rw [← hφv, hac _ (hWH (hφ i)) σ σ.2] at h
    exact h
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hsp.ge ⟨ψ, hψ, rfl⟩)
    have hs : ∑ i, c i • φ i ∈ W := W.sum_mem fun i _ => W.smul_mem _ (hφ i)
    have h0 : R (ψ - ∑ i, c i • φ i) = 0 := by
      simp only [map_sub, map_sum, map_smul, hφv, hc, sub_self]
    refine Submodule.mem_sup.2 ⟨ψ - ∑ i, c i • φ i, ⟨hWH (W.sub_mem hψ hs), ?_⟩, _,
      (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, rfl⟩, sub_add_cancel _ _⟩
    rintro d ⟨a, hd⟩
    exact congrFun h0 ⟨a, ⟨d, hd⟩⟩

end
end AbsoluteGrothendieck.NodalDataConverse.HodgeTateWeights₂
