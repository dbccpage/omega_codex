import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCharacterModPSquared

theorem noOrderP {G E k A : Type*} [Group G] [MulAction G E] [Field k] [AddCommGroup A]
    (H : Subgroup G) (R : Finset E) (hRH : ∀ g ∈ H, ∀ r ∈ R, g • r ∈ R)
    (u : E → k) (hu : Set.InjOn u R) (lam t : G → k)
    (hrel : ∀ g ∈ H, ∀ r ∈ R, u (g • r) = lam g * u r + t g)
    (m : ℕ) (hA : ∀ a : A, m • a = 0 → a = 0) (hlam : ∀ g ∈ H, lam g ^ m = 1)
    (g₁ : G) (hg₁ : g₁ ∈ H) (hl₁ : lam g₁ ≠ 1)
    (χ : G → A) (hχ : ∀ g ∈ H, ∀ h ∈ H, χ (g * h) = χ g + χ h)
    (hker : ∀ g ∈ H, (∀ r ∈ R, g • r = r) → χ g = 0) :
    ∀ g ∈ H, χ g = 0 := by
  classical
  have h1 : χ 1 = 0 := by
    have := hχ 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    simpa using this
  have hinv : ∀ g ∈ H, χ g⁻¹ = -χ g := by
    intro g hg
    have := hχ g hg g⁻¹ (H.inv_mem hg)
    rw [mul_inv_cancel, h1] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact this.symm
  have hc_mem : ∀ g ∈ H, g₁ * g * g₁⁻¹ * g⁻¹ ∈ H := fun g hg =>
    H.mul_mem (H.mul_mem (H.mul_mem hg₁ hg) (H.inv_mem hg₁)) (H.inv_mem hg)
  have hχc : ∀ g ∈ H, χ (g₁ * g * g₁⁻¹ * g⁻¹) = 0 := by
    intro g hg
    rw [hχ _ (H.mul_mem (H.mul_mem hg₁ hg) (H.inv_mem hg₁)) _ (H.inv_mem hg),
      hχ _ (H.mul_mem hg₁ hg) _ (H.inv_mem hg₁), hχ _ hg₁ _ hg, hinv _ hg₁, hinv _ hg]
    abel
  have hcomm : ∀ g ∈ H, ∀ τ : k, (∀ r ∈ R, u (g • r) = u r + τ) →
      ∀ r ∈ R, u ((g₁ * g * g₁⁻¹ * g⁻¹) • r) = u r + (lam g₁ - 1) * τ := by
    intro g hg τ hτ r hr
    have hs : g⁻¹ • r ∈ R := hRH _ (H.inv_mem hg) r hr
    have hw : g₁⁻¹ • g⁻¹ • r ∈ R := hRH _ (H.inv_mem hg₁) _ hs
    have e1 : u (g • g⁻¹ • r) = u (g⁻¹ • r) + τ := hτ _ hs
    rw [smul_inv_smul] at e1
    have e2 : u (g₁ • g₁⁻¹ • g⁻¹ • r) = lam g₁ * u (g₁⁻¹ • g⁻¹ • r) + t g₁ := hrel _ hg₁ _ hw
    rw [smul_inv_smul] at e2
    have e3 : u (g • g₁⁻¹ • g⁻¹ • r) = u (g₁⁻¹ • g⁻¹ • r) + τ := hτ _ hw
    have e4 : u (g₁ • g • g₁⁻¹ • g⁻¹ • r) = lam g₁ * u (g • g₁⁻¹ • g⁻¹ • r) + t g₁ :=
      hrel _ hg₁ _ (hRH _ hg _ hw)
    simp only [mul_smul]
    rw [e4, e3, e1, e2]
    ring
  have hK : ∀ g ∈ H, ∀ τ : k, (∀ r ∈ R, u (g • r) = u r + τ) → χ g = 0 := by
    intro g hg τ hτ
    rcases R.eq_empty_or_nonempty with hR | ⟨r₀, hr₀⟩
    · exact hker g hg (by simp [hR])
    let Tr : k → Prop := fun τ => ∃ g ∈ H, ∀ r ∈ R, u (g • r) = u r + τ
    let T : Finset k := (R.image (fun r => u r - u r₀)).filter Tr
    have memT : ∀ τ, Tr τ → τ ∈ T := by
      rintro τ ⟨g, hg, hτ⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨g • r₀, hRH g hg r₀ hr₀, ?_⟩, ⟨g, hg, hτ⟩⟩
      rw [hτ r₀ hr₀]; ring
    have hsub : T.image (fun τ => (lam g₁ - 1) * τ) ⊆ T := by
      intro σ hσ
      obtain ⟨τ, hτT, rfl⟩ := Finset.mem_image.1 hσ
      obtain ⟨g, hg, hτ⟩ := (Finset.mem_filter.1 hτT).2
      exact memT _ ⟨_, hc_mem g hg, hcomm g hg τ hτ⟩
    have hinj : Set.InjOn (fun τ => (lam g₁ - 1) * τ) T := by
      intro a _ b _ hab
      exact mul_left_cancel₀ (sub_ne_zero.2 hl₁) hab
    have heq : T.image (fun τ => (lam g₁ - 1) * τ) = T :=
      Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injOn hinj).ge
    have hmem : τ ∈ T.image (fun τ => (lam g₁ - 1) * τ) := by rw [heq]; exact memT τ ⟨g, hg, hτ⟩
    obtain ⟨τ', hτ'T, hτ'⟩ := Finset.mem_image.1 hmem
    obtain ⟨g', hg', hg'τ⟩ := (Finset.mem_filter.1 hτ'T).2
    have hcH := hc_mem g' hg'
    have hcr : ∀ r ∈ R, u ((g₁ * g' * g₁⁻¹ * g'⁻¹) • r) = u r + τ := by
      intro r hr; rw [hcomm g' hg' τ' hg'τ r hr, hτ']
    have hfix : ∀ r ∈ R, ((g₁ * g' * g₁⁻¹ * g'⁻¹)⁻¹ * g) • r = r := by
      intro r hr
      have e : g • r = (g₁ * g' * g₁⁻¹ * g'⁻¹) • r :=
        hu (hRH g hg r hr) (hRH _ hcH r hr) (by rw [hτ r hr, hcr r hr])
      rw [mul_smul, e, inv_smul_smul]
    have h0 := hker _ (H.mul_mem (H.inv_mem hcH) hg) hfix
    have e : g = (g₁ * g' * g₁⁻¹ * g'⁻¹) * ((g₁ * g' * g₁⁻¹ * g'⁻¹)⁻¹ * g) :=
      (mul_inv_cancel_left _ g).symm
    rw [e, hχ _ hcH _ (H.mul_mem (H.inv_mem hcH) hg), h0, hχc g' hg', add_zero]
  have hpow : ∀ g ∈ H, ∀ j : ℕ, ∀ r ∈ R,
      u (g ^ j • r) = lam g ^ j * u r + t g * ∑ i ∈ Finset.range j, lam g ^ i := by
    intro g hg j
    induction j with
    | zero => intro r hr; simp
    | succ j ih =>
      intro r hr
      rw [pow_succ', mul_smul, hrel g hg _ (hRH _ (H.pow_mem hg j) r hr), ih r hr,
        Finset.sum_range_succ']
      simp only [pow_succ, ← Finset.sum_mul]
      ring
  have hχpow : ∀ g ∈ H, ∀ j : ℕ, χ (g ^ j) = j • χ g := by
    intro g hg j
    induction j with
    | zero => simp [h1]
    | succ j ih => rw [pow_succ, hχ _ (H.pow_mem hg j) _ hg, ih, succ_nsmul]
  intro g hg
  apply hA
  rw [← hχpow g hg m]
  refine hK _ (H.pow_mem hg m) (t g * ∑ i ∈ Finset.range m, lam g ^ i) fun r hr => ?_
  rw [hpow g hg m r hr, hlam g hg, one_mul]

end ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
