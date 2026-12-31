import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.IsotypicPart

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_eigenvector_basis_homPsiPart {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {V U : Subgroup F} (hN : ∀ v ∈ V, ∀ u ∈ U, v * u * v⁻¹ ∈ U) (ψ : V →* ℂ_[p]ˣ)
    [Fintype (V ⧸ U.subgroupOf V)] [FiniteDimensional ℂ_[p] (continuousHomSubmodule p U)]
    (hψN : ∀ n ∈ U.subgroupOf V, ψ n = 1)
    {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) (H1 H2 : Subgroup (padicInertiaSubgroup p))
    (hdec : ∀ φ : U → ℂ_[p], isContinuousHomToCp p U φ →
      ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (g : Fin n → U → ℂ_[p]) (k : Fin n → ℤ),
        (∀ i, isCyclotomicEigenHom p ρ U H1 (k i) (g i)) ∧ φ = fun u => ∑ i, c i * g i u)
    (hH21 : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H2 → (σ : padicInertiaSubgroup p) ∈ H1)
    (hKV : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ u : F, ρ σ u ∈ V ↔ u ∈ V)
    (hKU : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ u : F, ρ σ u ∈ U ↔ u ∈ U)
    (hKψ : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      (ψ ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p])) :
    ∃ (d : ℕ) (fi : Fin d → U → ℂ_[p]) (ks : Fin d → ℤ),
      (∀ i, fi i ∈ homPsiPart p hN ψ) ∧ (∀ i, isCyclotomicEigenHom p ρ U H2 (ks i) (fi i)) ∧
      LinearIndependent ℂ_[p] fi ∧
      ∀ f ∈ homPsiPart p hN ψ, ∃ c : Fin d → ℂ_[p], ∑ i, c i • fi i = f := by
  classical
  set W := homPsiPart p hN ψ with hW
  have : FiniteDimensional ℂ_[p] W :=
    Submodule.finiteDimensional_of_le (homPsiPart_le p hN ψ)
  set E : Set (U → ℂ_[p]) := {f | f ∈ W ∧ ∃ k, isCyclotomicEigenHom p ρ U H2 k f} with hE
  have hWE : W ≤ Submodule.span ℂ_[p] E := by
    intro f hf
    obtain ⟨m, c, g, k, hg, hfg⟩ := hdec f hf.1
    have hPf : characterProjectorOnHom hN ψ f = f := characterProjectorOnHom_fix hf.2
    have hPg : ∀ i, characterProjectorOnHom hN ψ (g i) ∈ E := fun i =>
      ⟨⟨characterProjectorOnHom_hom (hg i).1, characterProjectorOnHom_psi hψN (hg i).1⟩, k i, characterProjectorOnHom_hom (hg i).1,
        fun σ hσ u h => characterProjectorOnHom_eig hψN ρ σ (k i) (hKV σ hσ) (hKU σ hσ) (hKψ σ hσ) (hg i).1
          (fun u h => (hg i).2 σ (hH21 σ hσ) u h) u h⟩
    rw [← hPf, hfg, characterProjectorOnHom_sum]
    have e : (fun u => ∑ i, c i * characterProjectorOnHom hN ψ (g i) u) = ∑ i, c i • characterProjectorOnHom hN ψ (g i) := by
      funext u
      simp [Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hPg i)))
  obtain ⟨b, hbE, hbspan, hbli⟩ := exists_linearIndependent ℂ_[p] E
  have hbW : ∀ f ∈ b, f ∈ W := fun f hf => (hbE hf).1
  have hfin : Finite b := by
    have hli : LinearIndependent ℂ_[p] (fun f : b => (⟨f.1, hbW f.1 f.2⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hbli
    exact hli.finite
  let _ : Fintype b := Fintype.ofFinite b
  let e := (Fintype.equivFin b).symm
  refine ⟨Fintype.card b, fun i => (e i : U → ℂ_[p]),
    fun i => Classical.choose (hbE (e i).2).2, fun i => (hbE (e i).2).1,
    fun i => Classical.choose_spec (hbE (e i).2).2, hbli.comp _ e.injective, fun f hf => ?_⟩
  have hr : Set.range (fun i => ((e i : b) : U → ℂ_[p])) = b := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hf
      exact ⟨e.symm ⟨f, hf⟩, by simp⟩
  have hmem : f ∈ Submodule.span ℂ_[p] (Set.range fun i => ((e i : b) : U → ℂ_[p])) := by
    rw [hr, hbspan]
    exact hWE hf
  exact (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp hmem

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
