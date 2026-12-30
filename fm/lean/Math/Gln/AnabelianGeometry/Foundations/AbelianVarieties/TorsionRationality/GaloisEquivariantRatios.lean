import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.CoveringFamily
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Separation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.CoveringRationality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem normalizedThetaTranslate_ratio_lattice_invariant (hS0b : S0b) (hC0 : C0) {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] {p h : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (m : ℕ) (hm2 : 2 ≤ m) {b b' : T.M}
    (hsb : NormalizedThetaTranslate T m b ∈ T.Sec (k0 K k Ω) (m ^ 2) 0)
    (hsb' : NormalizedThetaTranslate T m b' ∈ T.Sec (k0 K k Ω) (m ^ 2) 0) (W : T.M)
    (hW : NormalizedThetaTranslate T m b' W ≠ 0) (y : T.M) (hy : y ∈ T.Λ) :
    NormalizedThetaTranslate T m b (W + y) / NormalizedThetaTranslate T m b' (W + y) =
      NormalizedThetaTranslate T m b W / NormalizedThetaTranslate T m b' W := by
  obtain ⟨hk0, -, -, -⟩ := hC0 p K k Ω hp hU
  have hn2 : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow two_ne_zero m)
  have hFx0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun τ _ => smul_zero τ
  have := ((((hS0b p K k Ω hp hU h T hT (k0 K k Ω) hk0 (m ^ 2) 0 _ hn2 hFx0 hsb).2.2.2 _
    hsb').1 W hW).2.1 y hy)
  simpa [Pi.div_apply] using this

theorem normalizedThetaTranslate_ratio_galois_equivariant (hsep : ThetaSectionsSeparateJacobian) (hst : ThetaRatiosStableUpToConstant) (hS0b : S0b) (hC0 : C0)
    {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (m : ℕ) (hm : m ∈ ({2, 3} : Finset ℕ)) (hpm : ¬ p ∣ m) {ι : Type}
    [Fintype ι] (c : ι → T.M) (hcov : IsTorsionCoveringFamily k T m c) :
    ∃ F₂ : IntermediateField K Ω, F₂ ≤ k0 K k Ω ∧ F₂.FG ∧ ∀ σ : Ω ≃ₐ[K] Ω, Fix F₂ σ →
      ∀ X j, NormalizedThetaTranslate T m (c j) X ≠ 0 → NormalizedThetaTranslate T m (c j) (σ • X) ≠ 0 ∧
        ∀ i, NormalizedThetaTranslate T m (c i) (σ • X) / NormalizedThetaTranslate T m (c j) (σ • X) =
          σ (NormalizedThetaTranslate T m (c i) X / NormalizedThetaTranslate T m (c j) X) := by
  have hm2 : 2 ≤ m := by simp at hm; omega
  obtain ⟨hk0, hCL, -, -⟩ := hC0 p K k Ω hp hU
  have hfixk0 := (hCL (k0 K k Ω) hk0).2
  obtain ⟨hsec, hnz, -⟩ := hsep p K k Ω hp hU h T hT m hm hpm ι c hcov
  have hpm' : ¬ (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
  obtain ⟨X₀, hX₀F, hX₀⟩ := hT.o11 (Finset.univ.image c) {(m : ℤ)} (by simpa using hpm')
  have hψ₀ : ∀ i, NormalizedThetaTranslate T m (c i) X₀ ≠ 0 := by
    intro i h0
    have := hX₀ (c i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (m : ℤ) (by simp)
    apply this
    unfold NormalizedThetaTranslate at h0
    rcases div_eq_zero_iff.1 h0 with h1 | h1
    · rw [natCast_zsmul, add_comm]; exact h1
    · exact absurd h1 (chix_ne_zero T _ _)
  set R : Finset Ω := Finset.univ.image
    (fun q : ι × ι => NormalizedThetaTranslate T m (c q.1) X₀ / NormalizedThetaTranslate T m (c q.2) X₀) with hR
  have hflX₀ : T.fl X₀ ≤ k0 K k Ω := PadicSections.G.FixedIntegerCombinations.pointField_le_of_isRationalPoint T (k0 K k Ω) hfixk0 hT.o5f hX₀F
  have hflc : ∀ i, T.fl (c i) ≤ k0 K k Ω := fun i =>
    PadicSections.G.FixedIntegerCombinations.pointField_le_of_isRationalPoint T (k0 K k Ω) hfixk0 hT.o5f (hcov.1 i).2
  have hRk : ∀ q : ι × ι,
      NormalizedThetaTranslate T m (c q.1) X₀ / NormalizedThetaTranslate T m (c q.2) X₀ ∈ k0 K k Ω := fun q =>
    normalizedThetaTranslate_div_mem hS0b hC0 hp hU hT m hm2 (hsec q.1) (hsec q.2) hX₀F (hψ₀ q.2)
  refine ⟨(IntermediateField.adjoin K (R : Set Ω) ⊔ T.fl X₀) ⊔ ⨆ i, T.fl (c i), ?_, ?_, ?_⟩
  · refine sup_le (sup_le ?_ hflX₀) (iSup_le hflc)
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact hRk q
  · exact IntermediateField.fg_sup (IntermediateField.fg_sup (IntermediateField.fg_adjoin_finset _)
      (hT.o5a _)) (IntermediateField.fg_iSup fun i => hT.o5a _)
  intro σ hσ X j hj
  have hσR : ∀ q : ι × ι, σ (NormalizedThetaTranslate T m (c q.1) X₀ / NormalizedThetaTranslate T m (c q.2) X₀) =
      NormalizedThetaTranslate T m (c q.1) X₀ / NormalizedThetaTranslate T m (c q.2) X₀ := fun q =>
    hσ _ (le_sup_left (b := ⨆ i, T.fl (c i)) (le_sup_left (b := T.fl X₀)
      (IntermediateField.subset_adjoin K _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))))
  have hσX₀ : σ • X₀ - X₀ ∈ T.Λ := hT.o5e X₀ σ fun a ha =>
    hσ a (le_sup_left (b := ⨆ i, T.fl (c i)) (le_sup_right (a := IntermediateField.adjoin K (R : Set Ω)) ha))
  have hσc : ∀ i, σ • c i - c i ∈ T.Λ := fun i => hT.o5e (c i) σ fun a ha =>
    hσ a (le_sup_right (a := IntermediateField.adjoin K (R : Set Ω) ⊔ T.fl X₀)
      ((le_iSup (fun i => T.fl (c i)) i) ha))
  have hshift : ∀ i, ∃ e : Ω, e ≠ 0 ∧ ∀ W, NormalizedThetaTranslate T m (σ • c i) W = e * NormalizedThetaTranslate T m (c i) W := by
    intro i
    obtain ⟨e, he, hW⟩ := normalizedThetaTranslate_add_lattice T hT.o1 m (hcov.1 i).1 (hσc i)
    exact ⟨e, he, fun W => by rw [← hW, add_sub_cancel]⟩
  choose e he hew using hshift
  obtain ⟨κ, -, hrel⟩ := hst p K k Ω hp hU h T hT m hm hpm ι c hcov σ j
  have hσX₀' : σ • X₀ = X₀ + (σ • X₀ - X₀) := by abel
  have hκ : ∀ i, κ i = e i / e j := by
    intro i
    have h1 := (hrel X₀ (hψ₀ j)).2 i
    rw [hew, hew, hσR (i, j), hσX₀', mul_div_mul_comm,
      normalizedThetaTranslate_ratio_lattice_invariant hS0b hC0 hp hU hT m hm2 (hsec i) (hsec j) X₀ (hψ₀ j) _ hσX₀] at h1
    dsimp only at h1
    have hr := div_ne_zero (hψ₀ i) (hψ₀ j)
    exact (mul_right_cancel₀ hr h1).symm
  obtain ⟨hσXj, hrX⟩ := hrel X hj
  rw [hew] at hσXj
  have hσXj' : NormalizedThetaTranslate T m (c j) (σ • X) ≠ 0 := fun h0 => hσXj (by rw [h0, mul_zero])
  refine ⟨hσXj', fun i => ?_⟩
  have h2 := hrX i
  rw [hew, hew, hκ, mul_div_mul_comm] at h2
  exact mul_left_cancel₀ (div_ne_zero (he i) (he j)) h2

end PadicSections.G.Mv
