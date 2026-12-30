import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SupportClass
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.Contragredient
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5e_nondeg
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem transversal (C0 : Finset (x.G n)) : ∃ C : Finset (x.G n), C ⊆ C0 ∧
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) ∧
    ∀ c ∈ C0, ∃ c' ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, c = k * c' := by
  induction C0 using Finset.induction with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨C, hC, hd, hcov⟩ := ih
    by_cases h : ∃ c' ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, a = k * c'
    · refine ⟨C, hC.trans (Finset.subset_insert _ _), hd, fun c hc => ?_⟩
      rcases Finset.mem_insert.1 hc with rfl | hc
      exacts [h, hcov c hc]
    · refine ⟨insert a C, Finset.insert_subset_insert _ hC, ?_, ?_⟩
      · intro c hc c' hc' hne k hk he
        rcases Finset.mem_insert.1 hc with rfl | hc1
        · rcases Finset.mem_insert.1 hc' with rfl | hc2
          · exact hne rfl
          · exact h ⟨c', hc2, k⁻¹, centreCompact_inv_mem hk, by rw [he]; group⟩
        · rcases Finset.mem_insert.1 hc' with rfl | hc2
          · exact h ⟨c, hc1, k, hk, he⟩
          · exact hd c hc1 c' hc2 hne k hk he
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact ⟨c, Finset.mem_insert_self _ _, 1, (ZKs x n).one_mem, (one_mul _).symm⟩
        · obtain ⟨c', hc', r⟩ := hcov c hc
          exact ⟨c', Finset.mem_insert_of_mem hc', r⟩

theorem inCls_right {i j : ℤ} {c s : x.G n} (hc : InCls i c) (hcs : InCls (i + j) (c * s)) : InCls j s := by
  obtain ⟨j₁, h₁⟩ := hc
  obtain ⟨j₂, h₂⟩ := hcs
  refine ⟨j₂ - j₁, ?_⟩
  have hq : (x.q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  rw [Units.val_mul, Matrix.det_mul, norm_mul, h₁] at h₂
  apply mul_left_cancel₀ (zpow_ne_zero (i + (n : ℤ) * j₁) hq)
  rw [h₂, ← zpow_add₀ hq]
  congr 1
  ring

end ArtinGaloisProofs.a5e_nondeg

open LocalCorrespondence ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.a5e_nondeg in
theorem ArtinGalois.EllipticWhittakerLocal.d6Nondeg_holds : ArtinGalois.EllipticWhittakerLocal.D6Nondeg := by
  unfold ArtinGalois.EllipticWhittakerLocal.D6Nondeg NondegSt
  intro _ _ _ hID x n e ϖ ψ₀ β L σ₁ σ₂ T T₂ B i j a b hn he hϖ hψ hβ hL hTi hTr hTe hDi hDr hDe hS hai hbi h0
  by_cases hb : b = 0
  · exact Or.inr hb
  left
  by_contra ha
  have hTa : T a ∈ cIndSet L := hTr ▸ ⟨a, rfl⟩
  obtain ⟨heq, ⟨C0, hC0⟩, -⟩ := hTa
  obtain ⟨C, hCs, hd, hcov⟩ := transversal (C0.filter fun c => T a c ≠ 0)
  have hCne : ∀ c ∈ C, T a c ≠ 0 := fun c hc => (Finset.mem_filter.1 (hCs hc)).2
  have hsupp : ∀ g, T a g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c := by
    intro g hg
    obtain ⟨c, hc, k, hk, rfl⟩ := hC0 g hg
    obtain ⟨c', hc', k', hk', rfl⟩ := hcov c (Finset.mem_filter.2 ⟨hc, fun h => hg (by rw [heq k hk, h, map_zero])⟩)
    exact ⟨c', hc', k * k', centreCompact_mul_mem hk hk', (mul_assoc _ _ _).symm⟩
  have hall : ∀ s : x.G n, B a (σ₂.π s b) = 0 := by
    intro s
    by_cases hs : InCls j s
    · exact h0 s hs
    · rw [hS a _ C hd hsupp]
      refine Finset.sum_eq_zero fun c hc => ?_
      by_contra hne
      have h1 : T₂ b (c * s) ≠ 0 := fun h => hne (by rw [hDe, h, LinearMap.zero_apply])
      exact hs (inCls_right (hai c (hCne c hc)) (hbi _ h1))
  let W : Set σ₂.V := {v | ∀ s : x.G n, B a (σ₂.π s v) = 0}
  have hW : T₂ '' W = cIndDSet L := by
    refine hID x n e ϖ ψ₀ β L _ hn he hϖ hψ hβ hL ?_ ?_ ?_ ?_ ?_
    · rw [← hDr]; exact Set.image_subset_range _ _
    · exact ⟨T₂ b, ⟨b, hall, rfl⟩, fun h => hb (hDi (by rw [h, map_zero]))⟩
    · rintro f ⟨u, hu, rfl⟩ f' ⟨u', hu', rfl⟩
      exact ⟨u + u', fun s => by rw [map_add, map_add, hu s, hu' s, add_zero], map_add _ _ _⟩
    · rintro c f ⟨u, hu, rfl⟩
      exact ⟨c • u, fun s => by rw [map_smul, map_smul, hu s, smul_zero], map_smul _ _ _⟩
    · rintro f ⟨u, hu, rfl⟩ h
      refine ⟨σ₂.π h u, fun s => ?_, funext fun g => hDe h u g⟩
      have h2 := hu (s * h)
      rwa [map_mul] at h2
  obtain ⟨c₀, hc₀⟩ : ∃ c, T a c ≠ 0 := by
    by_contra hN
    push Not at hN
    exact ha (hTi (by rw [map_zero]; exact funext hN))
  obtain ⟨c, hc, -⟩ := hsupp c₀ hc₀
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ L.V, φ (T a c) ≠ 0 := by
    by_contra hN
    push Not at hN
    exact hCne c hc ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hN)
  have hmem : (CosetSupportedFunction (ArtinGaloisProofs.ContragredientInducingRep.dual L) φ : x.G n → Module.Dual ℂ L.V) ∈ cIndDSet L :=
    Fa_mem_cIndSet (ArtinGaloisProofs.ContragredientInducingRep.dual L) φ
  obtain ⟨u, hu, huf⟩ := hW.symm ▸ hmem
  apply hφ
  have h3 := hu c⁻¹
  rw [hS a _ C hd hsupp, Finset.sum_eq_single c ?_ (fun h => absurd hc h)] at h3
  · rw [hDe, huf, mul_inv_cancel] at h3
    simp only [CosetSupportedFunction, if_pos (show (1 : x.G n) ∈ CenterMulIntegralPoints x n from (ZKs x n).one_mem), (ArtinGaloisProofs.ContragredientInducingRep.dual L).one] at h3
    exact h3
  · intro c' hc' hne
    rw [hDe, huf]
    have hn' : c' * c⁻¹ ∉ CenterMulIntegralPoints x n := fun hk => hd c hc c' hc' (Ne.symm hne) _ hk (by group)
    simp only [CosetSupportedFunction, if_neg hn']
    rfl
