import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.HeisenbergCoefficients
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
noncomputable section

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
variable {P : Type} [Group P] (i : F →* D) (W : Subgroup D)

theorem splicedMonomialHom_eq_conj_inducedMonomialHom (ψ η : W →* P) (f1 : F)
    (hk : ∀ q0 ∈ imageCosets i W, ∀ (n : ℤ) (h : (imageCosetSection i W q0)⁻¹ * (i f1) ^ n * imageCosetSection i W q0 ∈ W),
      ψ ⟨_, h⟩ = 1 ∧ η ⟨_, h⟩ = 1) :
    ∃ β : D ⧸ W → P, (∀ q, q ∉ imageCosets i W → β q = 1) ∧
      (∀ q, q ∈ imageCosets i W → ∃ w : W, β q = ψ w * (η w)⁻¹ ∧ (w : D) ∈ Set.range i) ∧
      splicedMonomialHom i W ψ η f1 = monomialPermMk 1 β * inducedMonomialHom W (imageCosetSection i W) (imageCosetSection_coe i W) η (i f1) *
        (monomialPermMk 1 β)⁻¹ := by
  classical
  set z := i f1 with hz
  obtain ⟨g, hg, hgk⟩ := exists_adapted_cosetSection i W z
  set σ := imageCosetSection i W with hσd
  have hσs : ∀ q, ((σ q : D) : D ⧸ W) = q := imageCosetSection_coe i W
  have hOz : ∀ (j : ℤ) q, z ^ j • q ∈ imageCosets i W ↔ q ∈ imageCosets i W := fun j q => by
    rw [hz, ← map_zpow]; exact smul_mem_imageCosets_iff i W _ q
  let β : D ⧸ W → P := fun q => if q ∈ imageCosets i W then ψ ⟨g q, hg q⟩ * (η ⟨g q, hg q⟩)⁻¹ else 1
  have hβ : ∀ q, q ∈ imageCosets i W → β q = ψ ⟨g q, hg q⟩ * (η ⟨g q, hg q⟩)⁻¹ := fun q h => if_pos h
  refine ⟨β, fun q h => if_neg h, fun q h => ⟨⟨g q, hg q⟩, hβ q h, ?_⟩, ?_⟩
  · obtain ⟨q0, n, j, hq0, -, hgq⟩ := hgk q
    have hq0O : q0 ∈ imageCosets i W := (hOz j q0).mp (hq0 ▸ h)
    obtain ⟨f, hf⟩ := sig_O i W h
    obtain ⟨f0, hf0⟩ := sig_O i W hq0O
    refine ⟨f⁻¹ * (f1 ^ j * f0), ?_⟩
    show i (f⁻¹ * (f1 ^ j * f0)) = g q
    rw [hgq, map_mul, map_inv, map_mul, map_zpow, ← hf, ← hf0]
  · rw [splicedMonomialHom_apply, inducedMonomialHom_eq_monomialPermMk]
    apply monomialPermMk_eq_conj
    intro q
    by_cases hq : q ∈ imageCosets i W
    · have hzq : z • q ∈ imageCosets i W := (smul_mem_imageCosets_iff i W f1 q).mpr hq
      obtain ⟨q0, n, j, hq0, hκ, -⟩ := hgk q
      have hq0O : q0 ∈ imageCosets i W := (hOz j q0).mp (hq0 ▸ hq)
      have hc : (σ (z • q))⁻¹ * z * σ q ∈ W := inducedActionCocycle_mem W σ hσs z q
      have hκW : (σ q0)⁻¹ * z ^ n * σ q0 ∈ W := by
        rw [← hκ, show (σ (z • q) * g (z • q))⁻¹ * z * (σ q * g q) =
          (g (z • q))⁻¹ * ((σ (z • q))⁻¹ * z * σ q) * g q by group]
        exact W.mul_mem (W.mul_mem (W.inv_mem (hg _)) hc) (hg q)
      obtain ⟨hψκ, hηκ⟩ := hk q0 hq0O n hκW
      have hdec : (⟨(σ (z • q))⁻¹ * z * σ q, hc⟩ : W) =
          ⟨g (z • q), hg _⟩ * ⟨(σ q0)⁻¹ * z ^ n * σ q0, hκW⟩ * (⟨g q, hg q⟩ : W)⁻¹ := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [← hκ]
        group
      have hval : ∀ θ : W →* P, θ ⟨(σ q0)⁻¹ * z ^ n * σ q0, hκW⟩ = 1 →
          inducedActionCocycle W σ hσs θ z q = θ ⟨g (z • q), hg _⟩ * (θ ⟨g q, hg q⟩)⁻¹ := by
        intro θ hθ
        show θ ⟨(σ (z • q))⁻¹ * z * σ q, hc⟩ = _
        rw [hdec, map_mul, map_mul, map_inv, hθ, mul_one]
      show splicedCocycle i W ψ η f1 q = β (z • q) * inducedActionCocycle W σ hσs η z q * (β q)⁻¹
      unfold splicedCocycle
      rw [if_pos hq]
      show inducedActionCocycle W σ hσs ψ z q = _
      rw [hval ψ hψκ, hval η hηκ, hβ _ hzq, hβ _ hq]
      group
    · have hzq : z • q ∉ imageCosets i W := fun h => hq ((smul_mem_imageCosets_iff i W f1 q).mp h)
      show splicedCocycle i W ψ η f1 q = β (z • q) * inducedActionCocycle W σ hσs η z q * (β q)⁻¹
      unfold splicedCocycle
      rw [if_neg hq]
      simp only [β, if_neg hq, if_neg hzq, one_mul, inv_one, mul_one]
      rfl
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
