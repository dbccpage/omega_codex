module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Degeneration
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Forms

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

abbrev ThetaPoly (g M : ℕ) : Type := MvPolynomial (Option (Characteristic g M)) ℚ

def thetaPolyWeight (g M : ℕ) : Option (Characteristic g M) → ℕ := fun o => o.elim 0 fun _ => 1

def thetaEval (g M : ℕ) : ThetaPoly g M →ₐ[ℚ] BaseRing g :=
  aeval fun o => o.elim (algebraMap ℂ (BaseRing g) (levelRoot M)) (thetaNull M)

def thetaPolyValue {M : ℕ} (v : Characteristic g M → ℂ) : ThetaPoly g M →ₐ[ℚ] ℂ :=
  aeval fun o => o.elim (levelRoot M) v

def degenerateEval {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) : ThetaPoly (g' + 1) M →ₐ[ℚ] BaseRing g' :=
  aeval fun o => o.elim (algebraMap ℂ (BaseRing g') (levelRoot M))
    fun a => if (a.1 j : ℕ) = 0 then thetaNull M (a.erase j) else 0

abbrev SubstData (g M : ℕ) : Type := Equiv.Perm (Characteristic g M) × (Characteristic g M → Fin (8 * M ^ 2))

def thetaSubst {M : ℕ} (s : SubstData g M) : ThetaPoly g M →ₐ[ℚ] ThetaPoly g M :=
  aeval fun o => o.elim (X none) fun a => X none ^ (s.2 a : ℕ) * X (some (s.1 a))

theorem thetaEval_mem_modularRing (M : ℕ) (r : ThetaPoly g M) : thetaEval g M r ∈ modularRing g M := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (modularRing g M).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases o with _ | a
    · simpa [thetaEval] using levelRoot_mem_modularRing (g := g) M
    · simpa [thetaEval] using thetaNull_mem_modularRing M a

private theorem exists_norm_aeval_sub_le {σ : Type} [Fintype σ] (B : ℝ) (ζ : ℂ)
    (p : MvPolynomial (Option σ) ℚ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ v w : σ → ℂ, (∀ a, ‖v a‖ ≤ B) → (∀ a, ‖w a‖ ≤ B) →
      ‖aeval (fun o => o.elim ζ v) p‖ ≤ K ∧
        ‖aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p‖ ≤ L * ∑ a, ‖v a - w a‖ := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨‖(algebraMap ℚ ℂ q)‖, 0, norm_nonneg _, le_rfl, fun v w _ _ => ⟨?_, ?_⟩⟩
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero, zero_mul]
  | add p q hp hq =>
    obtain ⟨K₁, L₁, hK₁, hL₁, h₁⟩ := hp
    obtain ⟨K₂, L₂, hK₂, hL₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, L₁ + L₂, add_nonneg hK₁ hK₂, add_nonneg hL₁ hL₂, fun v w hv hw => ⟨?_, ?_⟩⟩
    · rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w hv hw).1 (h₂ v w hv hw).1)
    · rw [map_add, map_add, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w hv hw).2 (h₂ v w hv hw).2)
  | mul_X p o hp =>
    obtain ⟨K, L, hK, hL, h⟩ := hp
    set R := max ‖ζ‖ B
    have hR : 0 ≤ R := (norm_nonneg ζ).trans (le_max_left _ _)
    refine ⟨K * R, K + L * R, mul_nonneg hK hR, add_nonneg hK (mul_nonneg hL hR), fun v w hv hw => ?_⟩
    have hx : ∀ u : σ → ℂ, (∀ a, ‖u a‖ ≤ B) → ‖(o.elim ζ u : ℂ)‖ ≤ R := by
      intro u hu
      rcases o with _ | a
      · exact le_max_left _ _
      · exact (hu a).trans (le_max_right _ _)
    have hS : 0 ≤ ∑ a, ‖v a - w a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hd : ‖(o.elim ζ v : ℂ) - o.elim ζ w‖ ≤ ∑ a, ‖v a - w a‖ := by
      rcases o with _ | a
      · simpa using hS
      · exact Finset.single_le_sum (f := fun a => ‖v a - w a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    obtain ⟨hPv, hPd⟩ := h v w hv hw
    have hPw := (h w w hw hw).1
    simp only [map_mul, aeval_X]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul hPv (hx v hv) (norm_nonneg _) hK
    · have e : aeval (fun o => o.elim ζ v) p * o.elim ζ v - aeval (fun o => o.elim ζ w) p * o.elim ζ w =
          aeval (fun o => o.elim ζ v) p * (o.elim ζ v - o.elim ζ w) +
            (aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p) * o.elim ζ w := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ K * ∑ a, ‖v a - w a‖ + L * (∑ a, ‖v a - w a‖) * R :=
            add_le_add (mul_le_mul hPv hd (norm_nonneg _) hK)
              (mul_le_mul hPd (hx w hw) (norm_nonneg _) (mul_nonneg hL hS))
        _ = (K + L * R) * ∑ a, ‖v a - w a‖ := by ring

private theorem thetaPolyValue_degenerateTheta_eq_zero {g' M : ℕ} {c : ℝ} (j : Fin (g' + 1))
    (r : ThetaPoly (g' + 1) M) (hr : degenerateEval M j r = 0) {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : SiegelSet c τ) : thetaPolyValue (degenerateTheta M j τ) r = 0 := by
  obtain ⟨x, hx, hκ⟩ := exists_baseOpen (hτ.eraseMinor j).1 1
  have hc : ((AbcNumberFields.Preliminaries₃.smoothRing.value x).restrictScalars ℚ).comp (degenerateEval M j) =
      thetaPolyValue (degenerateTheta M j τ) := by
    unfold degenerateEval thetaPolyValue
    rw [comp_aeval]
    congr 1
    funext o
    rcases o with _ | a
    · simp only [Option.elim, AlgHom.restrictScalars_apply, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · simp only [Option.elim, AlgHom.restrictScalars_apply, degenerateTheta]
      split_ifs
      · show (thetaNull M (a.erase j)).1 x = _
        rw [thetaNull_apply, hκ, hx, one_mul]
      · exact map_zero _
  rw [← hc, AlgHom.comp_apply, hr, map_zero]

theorem exists_norm_thetaPolyValue_le (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∀ (j : Fin (g' + 1)) (r : ThetaPoly (g' + 1) M) (d : ℕ),
      r.IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) d → degenerateEval M j r = 0 →
        ∃ C : ℝ, ∀ τ, SiegelSet c τ →
          ‖thetaPolyValue (thetaConstant M τ) r‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  obtain ⟨c', hc', hdeg⟩ := exists_norm_thetaConstant_sub_degenerateTheta_le g' hc
  obtain ⟨B₁, hB₁⟩ := exists_norm_thetaConstant_le (g' + 1) hc
  obtain ⟨B₀, hB₀⟩ := exists_norm_thetaConstant_le g' hc
  refine ⟨c', hc', fun M hM j r d _ hr => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hdeg M hM
  obtain ⟨K, L, -, hL, hKL⟩ := exists_norm_aeval_sub_le (max B₁ B₀) (levelRoot M) r
  refine ⟨L * (Fintype.card (Characteristic (g' + 1) M) * C₁), fun τ hτ => ?_⟩
  have hv : ∀ a, ‖thetaConstant M τ a‖ ≤ max B₁ B₀ := fun a =>
    ((norm_le_pi_norm _ a).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hw : ∀ a, ‖degenerateTheta M j τ a‖ ≤ max B₁ B₀ := by
    intro a
    unfold degenerateTheta
    split_ifs
    · exact ((norm_le_pi_norm _ _).trans (hB₀ M _ (hτ.eraseMinor j))).trans (le_max_right _ _)
    · rw [norm_zero]
      exact ((norm_nonneg _).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hzero := thetaPolyValue_degenerateTheta_eq_zero j r hr hτ
  have hsum : ∑ a, ‖thetaConstant M τ a - degenerateTheta M j τ a‖ ≤
      Fintype.card (Characteristic (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2)) := by
    calc _ ≤ ∑ _a : Characteristic (g' + 1) M, C₁ * Real.exp (-c' * (τ j j).im / M ^ 2) :=
          Finset.sum_le_sum fun a _ => hC₁ τ hτ j a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := (hKL _ _ hv hw).2
  change ‖thetaPolyValue (thetaConstant M τ) r - thetaPolyValue (degenerateTheta M j τ) r‖ ≤ _ at h
  rw [hzero, sub_zero] at h
  calc _ ≤ _ := h
    _ ≤ L * (Fintype.card (Characteristic (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hL
    _ = _ := by ring

end AbcNumberFields.ThetaHeights
