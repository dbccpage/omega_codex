import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.CoefficientMatching
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.WeightedEnumeration
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.GenericCounting

namespace PadicSections.G.AbelianGenericElement

open Finset PadicSections.G.FreeT1Four

variable {P : Type} [CommGroup P] [Fintype P]

noncomputable def ev (χ : AddChar (Additive P) ℂ) (y : P) : ℂ := χ (Additive.ofMul y)

theorem ev_mul (χ : AddChar (Additive P) ℂ) (a b : P) : ev χ (a * b) = ev χ a * ev χ b := by
  simp only [ev, ofMul_mul, AddChar.map_add_eq_mul]

theorem ev_one (χ : AddChar (Additive P) ℂ) : ev χ 1 = 1 := by
  simp only [ev, ofMul_one, AddChar.map_zero_eq_one]

theorem ev_inv_mul (χ : AddChar (Additive P) ℂ) (a : P) : ev χ a⁻¹ * ev χ a = 1 := by
  rw [← ev_mul, inv_mul_cancel, ev_one]

theorem ev_pow_card (χ : AddChar (Additive P) ℂ) (a : P) : ev χ a ^ Fintype.card P = 1 := by
  rw [ev, ← AddChar.map_nsmul_eq_pow, ← ofMul_pow, pow_card_eq_one, ofMul_one,
    AddChar.map_zero_eq_one]

theorem ev_ext {χ χ' : AddChar (Additive P) ℂ} (h : ∀ x, ev χ x = ev χ' x) : χ = χ' := by
  ext a
  exact h (Additive.toMul a)

theorem mass_lt {n r : ℕ} (hr2 : 2 < r) (hn : n ^ 4 < r) : n ^ 2 + n < r := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> omega
  · have h1 : n ^ 2 + n ≤ n ^ 4 := by nlinarith [Nat.mul_le_mul h h]
    omega

variable {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]

theorem supp_bound {r n : ℕ} (hr : r.Prime) (σ₁ : P →* (V₁ →ₗ[ℂ] V₁)) (σ₂ : P →* (V₂ →ₗ[ℂ] V₂))
    (th : P → ℂ)
    (hth : ∀ y, th y = LinearMap.trace ℂ V₁ (σ₁ y) - LinearMap.trace ℂ V₂ (σ₂ y))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (hyp : ∀ y, ∃ f : Fin n → ℕ, th y = ∑ i, ζ ^ f i) :
    ∑ χ ∈ univ.filter (fun χ => bco σ₁ σ₂ χ ≠ 0), |bco σ₁ σ₂ χ| ≤ n ^ 2 ∧
      (univ.filter (fun χ => bco σ₁ σ₂ χ ≠ 0)).card ≤ n ^ 2 := by
  classical
  have hnorm : ∀ y, ‖th y‖ ≤ n := by
    intro y
    obtain ⟨f, hf⟩ := hyp y
    rw [hf]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_pow, hζ.norm'_eq_one hr.ne_zero]
  set B : ℤ := ∑ χ : AddChar (Additive P) ℂ, (bco σ₁ σ₂ χ) ^ 2 with hB
  have hBc : (B : ℂ) = (Fintype.card P : ℂ)⁻¹ * ∑ y : P, th y * th y⁻¹ := by
    rw [← parseval σ₁ σ₂ th hth, hB]; push_cast; rfl
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun χ _ => sq_nonneg _
  have hBle : B ≤ n ^ 2 := by
    have h1 : (B : ℝ) = ‖(B : ℂ)‖ := by
      rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hB0)]
    have h2 : ‖(B : ℂ)‖ ≤ n ^ 2 := by
      rw [hBc, norm_mul, norm_inv, Complex.norm_natCast]
      have hP : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
      rw [inv_mul_le_iff₀ hP]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y : P, ‖th y * th y⁻¹‖ ≤ ∑ _y : P, (n : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul, sq]
            exact mul_le_mul (hnorm y) (hnorm y⁻¹) (norm_nonneg _) (Nat.cast_nonneg _)
        _ = Fintype.card P * (n : ℝ) ^ 2 := by simp
    have : (B : ℝ) ≤ (n : ℝ) ^ 2 := h1 ▸ h2
    exact_mod_cast this
  have habs : ∑ χ ∈ univ.filter (fun χ => bco σ₁ σ₂ χ ≠ 0), |bco σ₁ σ₂ χ| ≤ B := by
    calc _ ≤ ∑ χ ∈ univ.filter (fun χ => bco σ₁ σ₂ χ ≠ 0), (bco σ₁ σ₂ χ) ^ 2 :=
          Finset.sum_le_sum fun χ _ => (Int.le_self_sq _).trans (le_of_eq (sq_abs _))
      _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
  refine ⟨habs.trans hBle, ?_⟩
  have : ((univ.filter (fun χ => bco σ₁ σ₂ χ ≠ 0)).card : ℤ) ≤
      ∑ χ ∈ univ.filter (fun χ => bco σ₁ σ₂ χ ≠ 0), |bco σ₁ σ₂ χ| := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun χ hχ => ?_
    rw [Finset.mem_filter] at hχ
    simpa using Int.one_le_abs hχ.2
  have := this.trans (habs.trans hBle)
  exact_mod_cast this

omit [Fintype P] in
theorem exists_generic {r k n : ℕ} (hr : r.Prime) (hn : n ^ 4 < r) [Fintype P]
    (hcard : Fintype.card P = r ^ k) (S : Finset (AddChar (Additive P) ℂ)) (hS : S.card ≤ n ^ 2) :
    ∃ y₀ : P, (∀ χ ∈ S, ∀ χ' ∈ S, ev χ y₀ = ev χ' y₀ → χ = χ') ∧
      (∀ χ ∈ S, ev χ y₀ ^ r = 1 → ∀ x, ev χ x ^ r = 1) := by
  classical
  let C := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∨ ∃ x, ev p.1 x ^ r ≠ 1)
  let bad : (AddChar (Additive P) ℂ × AddChar (Additive P) ℂ) → P → Prop := fun p y =>
    if p.1 = p.2 then ev p.1 y ^ r = 1 else ev p.1 y = ev p.2 y
  have hC : C.card < r := by
    have h1 : C.card ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
    rw [Finset.card_product] at h1
    have h2 : S.card * S.card ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul hS hS
    have h3 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
    omega
  have hbad : ∀ c ∈ C, (univ.filter fun y => bad c y).card * r ≤ Fintype.card P := by
    rintro ⟨χ, χ'⟩ hc
    rw [Finset.mem_filter] at hc
    by_cases he : χ = χ'
    · subst he
      have hne : ∃ x, ev χ x ^ r ≠ 1 := by
        rcases hc.2 with h | h
        · exact absurd rfl h
        · exact h
      have := PadicSections.G.FreeT1Gen.kerBound hr hcard (fun y => ev χ y ^ r)
        (fun a b => by simp only [ev_mul, mul_pow]) (by simp [ev_one]) hne
      simpa [bad] using this
    · have hne : ∃ x, ev χ x * ev χ' x⁻¹ ≠ 1 := by
        by_contra h
        push Not at h
        apply he
        apply ev_ext
        intro x
        have h1 := h x
        have h2 := ev_inv_mul χ' x
        calc ev χ x = ev χ x * ev χ' x⁻¹ * ev χ' x := by rw [mul_assoc, h2, mul_one]
          _ = ev χ' x := by rw [h1, one_mul]
      have := PadicSections.G.FreeT1Gen.kerBound hr hcard (fun y => ev χ y * ev χ' y⁻¹)
        (fun a b => by
          rw [ev_mul, mul_inv_rev, ev_mul χ' b⁻¹, mul_comm (ev χ' b⁻¹)]; ring)
        (by simp [ev_one]) hne
      have heq : (univ.filter fun y => bad (χ, χ') y) =
          (univ.filter fun y => ev χ y * ev χ' y⁻¹ = 1) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, if_neg he]
        constructor
        · intro h; rw [h, mul_comm, ev_inv_mul]
        · intro h
          calc ev χ y = ev χ y * ev χ' y⁻¹ * ev χ' y := by rw [mul_assoc, ev_inv_mul, mul_one]
            _ = ev χ' y := by rw [h, one_mul]
      rw [heq]; exact this
  have : Nonempty P := ⟨1⟩
  obtain ⟨y₀, hy₀⟩ := PadicSections.G.FreeT1Gen.generic C bad hbad hC
  refine ⟨y₀, ?_, ?_⟩
  · intro χ hχ χ' hχ' hev
    by_contra hne
    have hmem : (χ, χ') ∈ C := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hχ, hχ'⟩, Or.inl hne⟩
    apply hy₀ _ hmem
    simp only [bad, if_neg hne]
    exact hev
  · intro χ hχ hpow
    by_contra hno
    push Not at hno
    have hmem : (χ, χ) ∈ C := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hχ, hχ⟩, Or.inr hno⟩
    apply hy₀ _ hmem
    simp only [bad, if_pos rfl]
    exact hpow

end PadicSections.G.AbelianGenericElement
