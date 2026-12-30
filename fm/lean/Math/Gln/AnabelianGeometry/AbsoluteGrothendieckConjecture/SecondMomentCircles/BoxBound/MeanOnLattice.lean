import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.MeanScalarIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.TriangularMap

namespace AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime]

theorem lb_U2_mul {a c : ℤ_[p]} (ha : a ∈ U2 p) (hc : c ∈ U2 p) : a * c ∈ U2 p := by
  rw [lb_U2_iff] at *
  have e : a * c - 1 = a * (c - 1) + (a - 1) := by ring
  rw [e]
  refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ha)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)).trans hc

theorem lb_U2_pow {a : ℤ_[p]} (ha : a ∈ U2 p) (t : ℕ) : a ^ t ∈ U2 p := by
  rw [lb_U2_iff] at *; exact (lb_pow_sub_one t).trans ha

theorem one_add_sq_mul_mem_principalUnits (j : ℕ) : (1 + (p : ℤ_[p]) ^ 2 * j : ℤ_[p]) ∈ U2 p := by
  rw [lb_U2_iff, add_sub_cancel_left, PadicInt.norm_le_pow_iff_mem_span_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem lb_iter {ι : Type} (Φ : Module.End ℤ_[p] (Lat p ι)) {N : Type} [AddCommGroup N]
    [Module ℤ_[p] N] (A : Lat p ι →ₗ[ℤ_[p]] N) (u : ℤ_[p]) (hA : ∀ x, A (Φ x) = u • A x)
    (t : ℕ) (x : Lat p ι) : A ((Φ ^ t) x) = u ^ t • A x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Module.End.mul_apply, ih, hA, smul_smul, pow_succ]

theorem lb_mean {e : ℚ_[p] → ℂ_[p]} (he : IsAddCharWithIntegerKernel p e) (hD1 : AddCharIntegerKernelFacts p) (hU3 : PrincipalUnitUniqueExponent p)
    {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (Φ : Module.End ℤ_[p] (Lat p ι))
    (u u' : ℤ_[p]) (K : ℕ) (s s' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (γ : ℤ_[p])
    (Y : C(Lat p ι, Lat p ι × Lat p ι)) (g : LocallyConstant (Lat p ι) ℂ_[p])
    (A A' : Lat p ι →ₗ[ℤ_[p]] Lat p ι) (B : ℝ)
    (hu : u ∈ U2 p) (hu' : u' ∈ U2 p) (huu : ‖u - u'‖ = InvPrimePow₂ p K) (hK : 2 ≤ K)
    (hs : ∀ x, s (Φ x) = u * s x) (hs' : ∀ x, s' (Φ x) = u' * s' x)
    (hA : ∀ x, A (Φ x) = u • A x) (hA' : ∀ x, A' (Φ x) = u' • A' x)
    (hY : ∀ x, s' x ∈ U2 p → s x • (Y x).1 = A x ∧ s' x • (Y x).2 = A' x)
    (hγ1 : ‖γ‖ = 1)
    (hg : IsInd p g {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K})
    (hΦ : Inv p μ Φ) (hSc : Sc p μ) (hFT : FT p (res p μ g) B)
    (l l' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (n : ℕ) (hn : K ≤ n) (b : ℕ) (hb : ¬ p ∣ b)
    (z₀ z₁ : ℤ_[p]) :
    ‖push p (res p μ g) Y ((lb_F he n K b z₀ z₁).comap (triangularFormMap γ l l'))‖ ≤ B := by
  have hu'1 : ‖u'‖ = 1 := lb_unit_U2 hu'
  set v : ℤ_[p] := u'.inv with hv
  have hvu : u' * v = 1 := PadicInt.mul_inv hu'1
  have hv1 : ‖v‖ = 1 := by
    have := congrArg norm hvu; rw [norm_mul, hu'1, one_mul, norm_one] at this; exact this
  have hvU2 : v ∈ U2 p := by
    rw [lb_U2_iff]
    have e : v - 1 = v * (1 - u') := by linear_combination hvu
    rw [e, norm_mul, hv1, one_mul, ← neg_sub, norm_neg]; exact (lb_U2_iff u').1 hu'
  set ρ : ℤ_[p] := v * u with hρdef
  have hρ : ‖ρ - 1‖ = InvPrimePow₂ p K := by
    have e : ρ - 1 = v * (u - u') := by rw [hρdef]; linear_combination hvu
    rw [e, norm_mul, hv1, one_mul, huu]
  set M : Lat p ι →ₗ[ℤ_[p]] ℤ_[p] :=
    l ∘ₗ A + l' ∘ₗ A' - z₀ • s - (z₁ - γ * z₀) • s' with hM
  let β : ℕ → ℕ → ℤ_[p] := fun j t => (1 + (p : ℤ_[p]) ^ 2 * j) * v ^ t
  have hβU2 : ∀ j t, β j t ∈ U2 p := fun j t => lb_U2_mul (one_add_sq_mul_mem_principalUnits j) (lb_U2_pow hvU2 t)
  let H : ℕ → ℕ → Module.End ℤ_[p] (Lat p ι) := fun j t => β j t • (Φ ^ t)
  have hH : ∀ j t x, H j t x = β j t • (Φ ^ t) x := fun j t x => rfl
  have hsH : ∀ j t x, s (H j t x) = (1 + (p : ℤ_[p]) ^ 2 * j) * ρ ^ t * s x := by
    intro j t x
    rw [hH, map_smul, smul_eq_mul, lb_iter Φ s u (fun x => by rw [hs, smul_eq_mul]) t x,
      smul_eq_mul, hρdef, mul_pow]
    ring
  have hs'H : ∀ j t x, s' (H j t x) = (1 + (p : ℤ_[p]) ^ 2 * j) * s' x := by
    intro j t x
    rw [hH, map_smul, smul_eq_mul, lb_iter Φ s' u' (fun x => by rw [hs', smul_eq_mul]) t x,
      smul_eq_mul]
    have : v ^ t * u' ^ t = 1 := by rw [← mul_pow, mul_comm, hvu, one_pow]
    calc (1 + (p : ℤ_[p]) ^ 2 * j) * v ^ t * (u' ^ t * s' x)
        = (1 + (p : ℤ_[p]) ^ 2 * j) * (v ^ t * u' ^ t) * s' x := by ring
      _ = _ := by rw [this, mul_one]
  have hMH : ∀ j t x, M (H j t x) = (1 + (p : ℤ_[p]) ^ 2 * j) *
      (ρ ^ t * (l (A x) - z₀ * s x) + (l' (A' x) - (z₁ - γ * z₀) * s' x)) := by
    intro j t x
    have h1 := lb_iter Φ A u hA t x
    have h2 := lb_iter Φ A' u' hA' t x
    have h3 := lb_iter Φ s u (fun x => by rw [hs, smul_eq_mul]) t x
    have h4 := lb_iter Φ s' u' (fun x => by rw [hs', smul_eq_mul]) t x
    have hvt : v ^ t * u' ^ t = 1 := by rw [← mul_pow, mul_comm, hvu, one_pow]
    rw [hH, map_smul, smul_eq_mul, hM]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, smul_eq_mul, h1, h2, h3, h4, map_smul]
    rw [hρdef, mul_pow]
    linear_combination ((1 + (p : ℤ_[p]) ^ 2 * j) * (l' (A' x) - (z₁ - γ * z₀) * s' x)) * hvt
  have hgH : ∀ j t x, g (H j t x) = g x := by
    intro j t x
    have hcj1 : ‖(1 + (p : ℤ_[p]) ^ 2 * j : ℤ_[p])‖ = 1 := lb_unit_U2 (one_add_sq_mul_mem_principalUnits j)
    have hmem : (H j t x ∈ {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K}) ↔
        (x ∈ {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K}) := by
      simp only [Set.mem_ofPred_eq, hsH, hs'H]
      apply and_congr
      · rw [lb_U2_iff, lb_U2_iff]
        have e : (1 + (p : ℤ_[p]) ^ 2 * j) * s' x - 1 =
            (s' x - 1) + ((p : ℤ_[p]) ^ 2 * j) * s' x := by ring
        rw [e]
        apply lb_ultra2
        rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
        rw [PadicInt.norm_le_pow_iff_mem_span_pow]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · have e : (1 + (p : ℤ_[p]) ^ 2 * j) * ρ ^ t * s x - γ * ((1 + (p : ℤ_[p]) ^ 2 * j) * s' x) =
            (1 + (p : ℤ_[p]) ^ 2 * j) * ((s x - γ * s' x) + (ρ ^ t - 1) * s x) := by ring
        rw [e, norm_mul, hcj1, one_mul]
        apply lb_ultra2
        rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
        rw [← hρ]; exact lb_pow_sub_one t
    by_cases hx : x ∈ {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K}
    · rw [(hg x).1 hx, (hg _).1 (hmem.2 hx)]
    · rw [(hg x).2 hx, (hg _).2 (fun h => hx (hmem.1 h))]
  have hinv : ∀ j t, res p μ g (lb_chr he (M ∘ₗ H j t) b n) = res p μ g (lb_chr he M b n) := by
    intro j t
    exact lb_res_inv μ g (H j t) (lb_inv_h μ Φ hΦ hSc (β j t) (hβU2 j t) t) (hgH j t) _ _
      (fun x => rfl)
  have hpt : g * (∑ j ∈ Finset.range (p ^ (n - 2)), ∑ t ∈ Finset.range (p ^ (n - K)), lb_chr he (M ∘ₗ H j t) b n) =
      (((p ^ (n - K) : ℕ) : ℂ_[p]) * ((p ^ (n - 2) : ℕ) : ℂ_[p])) • (g * ((lb_F he n K b z₀ z₁).comap (triangularFormMap γ l l')).comap Y) := by
    ext x
    rw [LocallyConstant.mul_apply, LocallyConstant.smul_apply, LocallyConstant.mul_apply,
      lb_sum_apply]
    simp only [lb_sum_apply, LocallyConstant.coe_comap_apply, lb_F_apply, boxCharacterFunction, triangularFormMap_apply_zero,
      triangularFormMap_apply_one, smul_eq_mul]
    by_cases hx : x ∈ {x | s' x ∈ U2 p ∧ ‖s x - γ * s' x‖ ≤ InvPrimePow₂ p K}
    · rw [(hg x).1 hx, one_mul, one_mul]
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hY1, hY2⟩ := hY x hx1
      have hs1 : ‖s x‖ = 1 := by
        have hs'1 := lb_unit_U2 hx1
        have e : s x = γ * s' x + (s x - γ * s' x) := by ring
        have hlt : ‖s x - γ * s' x‖ < ‖γ * s' x‖ := by
          rw [norm_mul, hγ1, hs'1, one_mul]
          exact hx2.trans_lt (invPrimePow_lt_one (by omega))
        rw [e, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt), max_eq_left hlt.le, norm_mul, hγ1,
          hs'1, one_mul]
      have hbq : ‖(b : ℚ_[p])‖ = 1 :=
        Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hb)
      have key := lb_scalar he hD1 hU3 (K := K) (n := n) hK hn hρ hbq hs1 ((lb_U2_iff _).1 hx1)
        hx2 (l (Y x).1 - z₀) (γ * l (Y x).1 + l' (Y x).2 - z₁)
      have hterm : ∀ j t, lb_chr he (M ∘ₗ H j t) b n x =
          e ((b : ℚ_[p]) * ((((1 + (p : ℤ_[p]) ^ 2 * j) * (ρ ^ t * (s x * (l (Y x).1 - z₀)) +
            s' x * ((γ * l (Y x).1 + l' (Y x).2 - z₁) - γ * (l (Y x).1 - z₀))) : ℤ_[p]) : ℚ_[p]) /
              (p : ℚ_[p]) ^ n)) := by
        intro j t
        have hX : M (H j t x) = (1 + (p : ℤ_[p]) ^ 2 * j) * (ρ ^ t * (s x * (l (Y x).1 - z₀)) +
            s' x * ((γ * l (Y x).1 + l' (Y x).2 - z₁) - γ * (l (Y x).1 - z₀))) := by
          rw [hMH, ← hY1, ← hY2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          ring
        rw [lb_chr_apply, LinearMap.comp_apply, hX]
      simp only [hterm]
      rw [key]
      simp only [lb_box, Set.mem_ofPred_eq, triangularFormMap_apply_zero, triangularFormMap_apply_one]
      by_cases h1 : ‖l (Y x).1 - z₀‖ ≤ InvPrimePow₂ p (n - K) ∧ ‖γ * l (Y x).1 + l' (Y x).2 - z₁‖ ≤ InvPrimePow₂ p (n - 2)
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
    · rw [(hg x).2 hx, zero_mul, zero_mul, mul_zero]
  have hsum : (((p ^ (n - K) : ℕ) : ℂ_[p]) * ((p ^ (n - 2) : ℕ) : ℂ_[p])) *
      push p (res p μ g) Y ((lb_F he n K b z₀ z₁).comap (triangularFormMap γ l l')) =
      (((p ^ (n - K) : ℕ) : ℂ_[p]) * ((p ^ (n - 2) : ℕ) : ℂ_[p])) * res p μ g (lb_chr he M b n) := by
    rw [base_push_apply, base_res_apply, ← smul_eq_mul, ← map_smul, ← hpt, ← base_res_apply,
      map_sum]
    simp only [map_sum, hinv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hN : (((p ^ (n - K) : ℕ) : ℂ_[p]) * ((p ^ (n - 2) : ℕ) : ℂ_[p])) ≠ 0 := by
    have hp0 := (Fact.out : p.Prime).ne_zero
    exact mul_ne_zero (by exact_mod_cast pow_ne_zero _ hp0) (by exact_mod_cast pow_ne_zero _ hp0)
  rw [mul_left_cancel₀ hN hsum]
  exact norm_dist_character_le he hD1 _ B hFT M b n

end
end AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
