import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.SingleExtension
set_option autoImplicit false
open scoped Classical
open Matrix NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs
variable {x : LocalCorrespondence.LF} {n m : ℕ} {Φ : x.W} {ι : Type} [Fintype ι] {k : ι → ℕ}

def trivialWeilDeligneCharacter (x : LocalCorrespondence.LF) : WD x 1 where
  ρ := 1
  N := 0
  smooth := by simp
  nil := IsNilpotent.zero
  rel w := by simp
  ss w := by simp [Module.End.isSemisimple_id]

theorem one1Tr (w : x.W) : (trivialWeilDeligneCharacter x).tr w = 1 := by simp [WD.tr, trivialWeilDeligneCharacter]

theorem inertiaMultiplicity_trivial_eq_one : d (trivialWeilDeligneCharacter x) (1 : x.W →* ℂˣ) = 1 := by
  have : (⨅ w, ⨅ _ : deg w = 0, LinearMap.ker ((trivialWeilDeligneCharacter x).ρ w - ((1 : x.W →* ℂˣ) w : ℂ) • (1 : Mat 1)).mulVecLin) = ⊤ := by
    simp [trivialWeilDeligneCharacter]
  rw [d, this]
  simp

theorem multLe (V : WD x n) (μ c : x.W →* ℂˣ) (h : ∀ w, deg w = 0 → μ w = c w) : mult V μ ≤ d V c := by
  refine Submodule.finrank_mono fun v hv => ?_
  simp only [Submodule.mem_iInf] at hv ⊢
  intro w hw
  have := hv w
  rwa [h w hw] at this

theorem dFull (V : WD x n) (c : x.W →* ℂˣ) (hΦ : deg Φ = -1) (hc : IsOpen {w | c w = 1})
    (h : ∀ w, deg w = 0 → V.tr w = n * (c w : ℂ)) : d V c = n := by
  have hl := (lin hΦ (ι := Bool) (n := fun b => cond b n 1) (fun b => match b with | true => V | false => trivialWeilDeligneCharacter x)
    (fun b => cond b c 1) (by intro b; cases b; · simp
                              · exact hc) (fun b => cond b 1 (-(n : ℂ)))).1 fun w hw => by
      simp [Fintype.sum_bool, h w hw, one1Tr]
      field_simp
      ring
  simp [Fintype.sum_bool, inertiaMultiplicity_trivial_eq_one] at hl
  exact_mod_cast (by linear_combination hl : (d V c : ℂ) = n)

theorem inertiaMultiplicity_eq_zero_of_scalar_ne (V : WD x n) (c c' : x.W →* ℂˣ) (h' : ∀ w, deg w = 0 → V.ρ w = (c' w : ℂ) • (1 : Mat n))
    (hne : ∃ w, deg w = 0 ∧ c' w ≠ c w) : d V c = 0 := by
  obtain ⟨w, hw, hn⟩ := hne
  rw [d]
  refine Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun v hv => ?_)
  simp only [Submodule.mem_iInf] at hv
  have := hv w hw
  rw [LinearMap.mem_ker, mulVecLin_apply, h' w hw, ← sub_smul, smul_mulVec, one_mulVec, smul_eq_zero] at this
  exact this.resolve_left (sub_ne_zero.2 fun e => hn (Units.ext e))

theorem dSum (hΦ : deg Φ = -1) (V : WD x n) (θ : ∀ i, WD x (k i)) (c : x.W →* ℂˣ) (hc : IsOpen {w | c w = 1})
    (hs : ∀ w, deg w = 0 → V.tr w = ∑ i, (θ i).tr w) : d V c = ∑ i, d (θ i) c := by
  have hl := (lin hΦ (ι := Option ι) (n := fun o => o.elim n k) (fun o => match o with | none => V | some i => θ i)
    (fun _ => c) (fun _ => hc) (fun o => o.elim 1 fun _ => -1)).1 fun w hw => by
      simp [Fintype.sum_option, hs w hw, Finset.mul_sum]
  simp [Fintype.sum_option] at hl
  exact_mod_cast (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, Nat.cast_sum]; exact hl) : (d V c : ℂ) = ((∑ i, d (θ i) c : ℕ) : ℂ))

theorem locMult (hΦ : deg Φ = -1) (V : WD x n) (θ : ∀ i, WD x (k i)) (φ : WD x m) (c μ : x.W →* ℂˣ)
    (hc : IsOpen {w | c w = 1}) (hμ : IsOpen {w | μ w = 1}) (hμ0 : ∀ w, deg w = 0 → μ w = 1)
    (hs : ∀ w, V.tr w = ∑ i, (θ i).tr w) (i₀ : ι) (h0 : ∀ w, (θ i₀).tr w = (c w : ℂ) * φ.tr w)
    (hd : ∀ i, i ≠ i₀ → d (θ i) c = 0) : mult V (μ * c) = mult φ μ := by
  have ho := openMul hμ hc
  have hl := (lin hΦ (ι := Option ι) (n := fun o => o.elim n k) (fun o => match o with | none => V | some i => θ i)
    (fun _ => μ * c) (fun _ => ho) (fun o => o.elim 1 fun _ => -1)).2 fun w => by
      simp [Fintype.sum_option, hs w, Finset.mul_sum]
  simp [Fintype.sum_option] at hl
  have he : mult V (μ * c) = ∑ i, mult (θ i) (μ * c) := by
    exact_mod_cast (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, Nat.cast_sum]; exact hl) :
      (mult V (μ * c) : ℂ) = ((∑ i, mult (θ i) (μ * c) : ℕ) : ℂ))
  rw [he, Finset.sum_eq_single i₀ (fun i _ hi => Nat.eq_zero_of_le_zero ((multLe _ _ c fun w hw => by
    simp [hμ0 w hw]).trans (hd i hi).le)) (by simp)]
  refine mult_eq_of_twisted_trace_eq hΦ _ _ _ _ ho hμ fun w => ?_
  rw [h0 w]
  have := (c w).ne_zero
  have := (μ w).ne_zero
  simp
  field_simp

end ArtinGaloisProofs.e_e53
