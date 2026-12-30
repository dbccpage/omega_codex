import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.Phase

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical
variable (p : ℕ) [Fact p.Prime]

def lt_Wst : Prop :=
  ∀ (ν : Dist p ℤ_[p]) (R : ℝ) (e : ℚ_[p] → ℂ_[p]), Rat p ν → BddInd p ν R → IsAddCharWithIntegerKernel p e →
    (∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ F : LocallyConstant ℤ_[p] ℂ_[p],
      (∀ y, F y = e ((y : ℚ_[p]) / (p : ℚ_[p]) ^ M)) → ‖ν F‖ ≤ ε) → ν = 0

def lt_NuBdd : Prop :=
  ∀ (μ : Dist p (Lat p (Fin 3))) (B : ℝ) (N' N : ℕ) (u : Fin 3 → ℤ_[p]),
    2 ≤ N' → N' ≤ N → HasOrderTwoGrowth p μ → FourierBoundedOnCharacters p μ B → Rat p μ →
    (∀ b : ℤ_[p], ‖b - 1‖ ≤ InvPrimePow₂ p N → Inv p μ (fun x => b • x)) →
    Inv p μ (fun x i => u i * x i) → (∀ i, ‖u i - 1‖ ≤ InvPrimePow₂ p N) → Function.Injective u →
    ∀ (lg : ℤ_[p] → ℤ_[p]), (∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v) →
    (∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) →
    ∀ (h3 : ∀ u ∈ U2 p, ∀ v ∈ U2 p, ‖lg u - lg v‖ = (p : ℝ) ^ 2 * ‖u - v‖)
    (α : Fin 3 → ℤ_[p]), ∑ i, α i = 0 → ∑ i, α i * lg (u i) = 0 → (∀ i, α i ≠ 0) →
    ∀ (f : LocallyConstant (Lat p (Fin 3)) ℂ_[p]), IsInd p f (cell p N' (fun _ => 1)) →
    ∀ hc : Continuous (lt_phase p lg α N'),
    ∃ R : ℝ, BddInd p (push p (res p μ f) ⟨lt_phase p lg α N', hc⟩) R

def lt_NuDec : Prop :=
  ∀ (μ : Dist p (Lat p (Fin 3))) (B : ℝ) (N' N : ℕ) (u : Fin 3 → ℤ_[p]),
    2 ≤ N' → N' ≤ N → HasOrderTwoGrowth p μ → FourierBoundedOnCharacters p μ B → Rat p μ →
    (∀ b : ℤ_[p], ‖b - 1‖ ≤ InvPrimePow₂ p N → Inv p μ (fun x => b • x)) →
    Inv p μ (fun x i => u i * x i) → (∀ i, ‖u i - 1‖ ≤ InvPrimePow₂ p N) → Function.Injective u →
    ∀ (lg : ℤ_[p] → ℤ_[p]), (∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v) →
    (∀ u ∈ U2 p, ‖lg u‖ = (p : ℝ) ^ 2 * ‖u - 1‖) →
    ∀ (h3 : ∀ u ∈ U2 p, ∀ v ∈ U2 p, ‖lg u - lg v‖ = (p : ℝ) ^ 2 * ‖u - v‖)
    (α : Fin 3 → ℤ_[p]), ∑ i, α i = 0 → ∑ i, α i * lg (u i) = 0 → (∀ i, α i ≠ 0) →
    ∀ (f : LocallyConstant (Lat p (Fin 3)) ℂ_[p]), IsInd p f (cell p N' (fun _ => 1)) →
    ∀ (hc : Continuous (lt_phase p lg α N')) (e : ℚ_[p] → ℂ_[p]), IsAddCharWithIntegerKernel p e →
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ F : LocallyConstant ℤ_[p] ℂ_[p],
      (∀ y, F y = e ((y : ℚ_[p]) / (p : ℚ_[p]) ^ M)) →
      ‖push p (res p μ f) ⟨lt_phase p lg α N', hc⟩ F‖ ≤ ε

theorem lt_rat_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (μ : Dist p X)
    (g : LocallyConstant X ℂ_[p]) (S : Set X) (hg : IsInd p g S) (T : C(X, Y))
    (hR : Rat p μ) : Rat p (push p (res p μ g) T) := by
  intro h S' hh
  simp only [base_push_apply, base_res_apply]
  apply hR (g * LocallyConstant.comap T h) (S ∩ T ⁻¹' S')
  intro x
  simp only [LocallyConstant.coe_mul, Pi.mul_apply, LocallyConstant.coe_comap,
    Function.comp_apply, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hx1, hx2⟩
    rw [(hg x).1 hx1, (hh (T x)).1 hx2, one_mul]
  · intro hx
    by_cases hx1 : x ∈ S
    · have : T x ∉ S' := fun h2 => hx ⟨hx1, h2⟩
      rw [(hh (T x)).2 this, mul_zero]
    · rw [(hg x).2 hx1, zero_mul]

theorem log_injOn_principalUnits (lg : ℤ_[p] → ℤ_[p])
    (h3 : ∀ u ∈ U2 p, ∀ v ∈ U2 p, ‖lg u - lg v‖ = (p : ℝ) ^ 2 * ‖u - v‖)
    (u v : ℤ_[p]) (hu : u ∈ U2 p) (hv : v ∈ U2 p) (h : lg u = lg v) : u = v := by
  have := h3 u hu v hv
  rw [h, sub_self, norm_zero] at this
  have hp : (p : ℝ) ^ 2 ≠ 0 := by have := lt_p_pos p; positivity
  have h0 : ‖u - v‖ = 0 := by
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact absurd h1 hp
    · exact h1
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem lt_L3core_asm (hD1 : D1_Cut p) (hU2 : U2_Cut p) (hW : lt_Wst p) (hB : lt_NuBdd p)
    (hDc : lt_NuDec p) : L3coreE_Cut p := by
  intro μ B N' N u hN' hN'N hO hFT hR hSc hInv hu hinj f hf
  obtain ⟨e, he⟩ := hD1
  obtain ⟨lg, h1, h2, h3⟩ := hU2
  have huU : ∀ i, u i ∈ U2 p := fun i => by
    have := invPrimePow_antitone₂ p (le_trans hN' hN'N)
    have h22 : InvPrimePow₂ p 2 = (p : ℝ) ^ (-2 : ℤ) := by unfold InvPrimePow₂; norm_num
    simp only [U2, Set.mem_ofPred_eq]
    linarith [hu i]
  have hne : ∀ i j, i ≠ j → lg (u i) - lg (u j) ≠ 0 := fun i j hij h =>
    hij (hinj (log_injOn_principalUnits p lg h3 _ _ (huU i) (huU j) (sub_eq_zero.mp h)))
  set α : Fin 3 → ℤ_[p] := ![lg (u 1) - lg (u 2), lg (u 2) - lg (u 0), lg (u 0) - lg (u 1)]
    with hα
  have hc := lt_phase_cont p lg h3 α N' hN'
  have hsum : ∑ i, α i = 0 := by simp [hα, Fin.sum_univ_three]
  have hsumu : ∑ i, α i * lg (u i) = 0 := by simp [hα, Fin.sum_univ_three]; ring
  have hα0 : ∀ i, α i ≠ 0 := by
    intro i
    fin_cases i
    · exact hne 1 2 (by decide)
    · exact hne 2 0 (by decide)
    · exact hne 0 1 (by decide)
  obtain ⟨R, hRB⟩ := hB μ B N' N u hN' hN'N hO hFT hR hSc hInv hu hinj lg h1 h2 h3 α hsum
    hsumu hα0 f hf hc
  have hν := hW _ R e (lt_rat_push p μ f _ hf _ hR) hRB he
    (hDc μ B N' N u hN' hN'N hO hFT hR hSc hInv hu hinj lg h1 h2 h3 α hsum hsumu hα0 f hf hc e he)
  have h1' : push p (res p μ f) ⟨lt_phase p lg α N', hc⟩ 1 = μ f := by
    simp only [base_push_apply, base_res_apply]
    congr 1
    ext x
    simp
  rw [← h1', hν]
  rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
