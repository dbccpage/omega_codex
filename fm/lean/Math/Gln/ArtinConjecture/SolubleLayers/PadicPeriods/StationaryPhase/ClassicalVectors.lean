import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.ResidueSum

open Filter Topology
open scoped Matrix

namespace ArtinSoluble.P.Cover
open Phase
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d] {Φ Ψ : (d → WittVector p κ) → C}

theorem IsAnalytic.sum {ι : Type} (s : Finset ι) (c : ι → C) {Φ : ι → (d → WittVector p κ) → C}
    (h : ∀ i ∈ s, L.IsAnalytic n (Φ i)) : L.IsAnalytic n fun b => ∑ i ∈ s, c i * Φ i b := by
  have := B.complete; have := B.ultraC
  choose! Ψ H e using fun i hi => LubinTateResidues.exists_ana_comp_zz_of_isAnalytic (h i hi)
  simp +contextual only [e]
  exact (LubinTateResidues.Ana.sum s c H).isAnalytic

theorem IsAnalytic.indicator (hΦ : L.IsAnalytic n Φ) (S : Set (d → WittVector p κ)) (h : ℕ)
    (hS : ∀ b ∈ S, ∀ a : d → WittVector p κ, (∀ i, (p : WittVector p κ) ^ h ∣ a i) → b + a ∈ S) :
    L.IsAnalytic n (S.indicator Φ) := by
  have := B.complete; have := B.ultraC
  obtain ⟨Ψ, H, rfl⟩ := LubinTateResidues.exists_ana_comp_zz_of_isAnalytic hΦ
  obtain ⟨e, le, H⟩ := ((eventually_ge_atTop h).and H).exists
  choose A hA E using H
  refine ⟨S.indicator A, e, fun b => ?_⟩
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem hb]
    refine ⟨hA b, fun a ha => ?_⟩
    rw [Set.indicator_of_mem (hS b hb a fun i => (pow_dvd_pow _ le).trans (ha i)), map_add]
    exact E b _ (LubinTateResidues.norm_zz_le_iff_dvd.2 ha)
  · rw [Set.indicator_of_notMem hb]
    refine ⟨LubinTateResidues.conv_zero, fun a ha => ?_⟩
    rw [LubinTateResidues.sumAt_zero, Set.indicator_of_notMem fun o => hb (by
      simpa using hS _ o (-a) fun i => ((pow_dvd_pow _ le).trans (ha i)).neg_right)]

theorem IsAnalytic.comp (hΦ : L.IsAnalytic n Φ) (g : Matrix d d (WittVector p κ)) (b : d → WittVector p κ) :
    L.IsAnalytic n fun x => Φ (g *ᵥ x + b) := by
  have := B.complete; have := B.ultraC
  obtain ⟨Ψ, H, rfl⟩ := LubinTateResidues.exists_ana_comp_zz_of_isAnalytic hΦ
  simpa only [map_add, LubinTateResidues.zz_mulVec_eq_blockEmbeddingMatrix_mulVec] using (H.comp g b).isAnalytic

variable (hp : 7 ≤ p)
include hp

theorem eventually_testVector_eq_testVectorSum {A} (hA : L.IsTaylor n Φ A) : ∀ᶠ h in atTop, ∀ k α, L.tv n Φ k α = L.testVectorSum n A k α h := by
  have := B.complete; have := B.ultraC
  obtain ⟨Ψ, H, rfl⟩ := LubinTateResidues.exists_ana_comp_zz_of_isAnalytic ⟨A, hA⟩
  filter_upwards [H.tv, H.testVectorSum_eq_residueSum hA] with h e e' k α
  rw [e, e']

theorem testVector_sum {ι : Type} (s : Finset ι) (c : ι → C) {Φ : ι → (d → WittVector p κ) → C}
    (h : ∀ i ∈ s, L.IsAnalytic n (Φ i)) (k : d →₀ ℕ) (α : Idx p d) :
    L.tv n (fun b => ∑ i ∈ s, c i * Φ i b) k α = ∑ i ∈ s, c i * L.tv n (Φ i) k α := by
  have := B.complete; have := B.ultraC
  choose! Ψ H e using fun i hi => LubinTateResidues.exists_ana_comp_zz_of_isAnalytic (h i hi)
  simp +contextual only [e]
  exact LubinTateResidues.Ana.testVector_extension_sum s c H k α

theorem testVector_converges_and_decays (hΦ : L.IsAnalytic n Φ) (h : ℕ) (hs : ∀ b, Φ b ≠ 0 → ∀ i, (p : WittVector p κ) ^ h ∣ b i)
    {ρ : d → B.T} (h1 : ∀ i, ‖(p : WittVector p κ) ^ h • L.ξ‖ < ‖ρ i‖) (h2 : ∀ i, ‖ρ i‖ < 1) (k : d →₀ ℕ) :
    (B.teich n).Conv ρ (L.tv n Φ k) ∧ (B.teich n).Decay f ρ (L.tv n Φ k) := by
  have := B.complete; have := B.ultraC
  obtain ⟨Ψ, H, rfl⟩ := LubinTateResidues.exists_ana_comp_zz_of_isAnalytic hΦ
  obtain ⟨σ, s1, s2, le⟩ : ∃ σ : B.T, ‖(p : WittVector p κ) ^ h • L.ξ‖ < ‖σ‖ ∧ ‖σ‖ < 1 ∧ ∀ i, ‖σ‖ ≤ ‖ρ i‖ := by
    cases isEmpty_or_nonempty d
    · exact ⟨L.rad h, (LubinTateResidues.ann_rad h).cen dvd_rfl, (LubinTateResidues.ann_rad h).lt, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => ‖ρ i‖
      exact ⟨ρ i, h1 i, h2 i, hi⟩
  have s0 (_ : d) := norm_pos_iff.1 ((norm_nonneg _).trans_lt s1)
  exact (H.testVector_extension_converges_and_decays hs s1 s2 k).imp (·.mono s0 le) (·.mono s0 le)

theorem testVector_comp_affine (hΦ : L.IsAnalytic n Φ) (S : Finset d) (g : Matrix d d (WittVector p κ)) (b : d → WittVector p κ)
    (h1 : ∀ i, IsUnit (g i i)) (h2 : ∀ i j, j ≠ i → (i ∉ S ∧ j ∈ S) ∨ (p : WittVector p κ) ∣ g i j)
    {D : ℕ} (k' : Mon d D) (α : Idx p d) :
    L.tv n (fun x => Φ (g *ᵥ x + b)) k'.1 α = ∑ k, sym D (g.map (B.type L.τ₀ n)) k k' *
      L.op (B.tm n) (fun i => L.rad 0 ^ (if i ∈ S then 2 else 1)) (L.aff g b) 1 (L.tv n Φ k.1) α := by
  have := B.complete; have := B.ultraC
  obtain ⟨Ψ, H, rfl⟩ := LubinTateResidues.exists_ana_comp_zz_of_isAnalytic hΦ
  exact H.testVector_extension_comp_affine (by omega) S g b h1 h2 k' α

theorem eq_zero_of_sum_testVector_eq_zero {D : ℕ} {Φ : Mon d D → (d → WittVector p κ) → C} (hΦ : ∀ k, L.IsAnalytic n (Φ k))
    (h : ∀ α, ∑ k, L.tv n (Φ k) k.1 α = 0) : Φ = 0 := by
  have := B.complete; have := B.ultraC
  choose Ψ H e using fun k => LubinTateResidues.exists_ana_comp_zz_of_isAnalytic (hΦ k)
  simp only [e] at h
  ext k b; rw [e]; exact LubinTateResidues.Ana.extension_eq_zero_of_sum_testVector_eq_zero H h k b

end ArtinSoluble.P.Cover
