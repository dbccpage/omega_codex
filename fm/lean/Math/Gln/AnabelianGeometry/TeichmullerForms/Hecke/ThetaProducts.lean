import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Blocks
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Product
open SiegelZilberPink Matrix
open Siegel (theta stdChar pairing splitForm IsSimilitude IsMarking HasPeriod IsThetaNull IsThetaFamily)

variable {p : ℕ} [Fact p.Prime] {g₁ g₂ : ℕ} {R : Type}

def fst (y : SymplecticIndex (g₁ + g₂) → R) : SymplecticIndex g₁ → R := y ∘ Sum.map (Fin.castAdd g₂) (Fin.castAdd g₂)

def snd (y : SymplecticIndex (g₁ + g₂) → R) : SymplecticIndex g₂ → R := y ∘ Sum.map (Fin.natAdd g₁) (Fin.natAdd g₁)

theorem exists_fst_snd (y₁ : SymplecticIndex g₁ → R) (y₂ : SymplecticIndex g₂ → R) : ∃ y, fst y = y₁ ∧ snd y = y₂ :=
  ⟨Sum.elim (Fin.append (y₁ ∘ .inl) (y₂ ∘ .inl)) (Fin.append (y₁ ∘ .inr) (y₂ ∘ .inr)), by
    constructor <;> ext (i | i) <;> simp [fst, snd]⟩

section ring
variable [CommRing R] {u : Mat g₁ R} {v : Mat g₂ R}

theorem fst_mulVec (y : SymplecticIndex (g₁ + g₂) → R) : fst (symplecticSum u v *ᵥ y) = u *ᵥ fst y := by
  ext (i | i) <;> simp [fst, symplecticSum, directSum, mulVec, dotProduct, Fin.sum_univ_add] <;> rfl

theorem snd_mulVec (y : SymplecticIndex (g₁ + g₂) → R) : snd (symplecticSum u v *ᵥ y) = v *ᵥ snd y := by
  ext (i | i) <;> simp [snd, symplecticSum, directSum, mulVec, dotProduct, Fin.sum_univ_add] <;> rfl

theorem isSimilitude_sum {ν : Rˣ} (hu : IsSimilitude ν u) (hv : IsSimilitude ν v) :
    IsSimilitude ν (symplecticSum u v) where
  pairing_eq y z := by
    have (y z : SymplecticIndex (g₁ + g₂) → R) : pairing y z = pairing (fst y) (fst z) + pairing (snd y) (snd z) :=
      Fin.sum_univ_add _
    rw [this, this y, fst_mulVec, fst_mulVec, snd_mulVec, snd_mulVec, hu.1, hv.1, mul_add]
  two_dvd y := by
    have (y : SymplecticIndex (g₁ + g₂) → R) : splitForm y = splitForm (fst y) + splitForm (snd y) := Fin.sum_univ_add _
    rw [this, this y, fst_mulVec, snd_mulVec, mul_add, add_sub_add_comm]
    exact (hu.2 _).add (hv.2 _)

theorem dvd_sum_sub_one {c : R} (hu : ∀ i j, c ∣ (u - 1) i j) (hv : ∀ i j, c ∣ (v - 1) i j) :
    ∀ i j, c ∣ (symplecticSum u v - 1) i j := by
  have {g : ℕ} (u : Mat g R) : (∀ i j, c ∣ (u - 1) i j) ↔ u.map (Ideal.Quotient.mk (.span {c})) = 1 := by
    rw [← Matrix.map_one (Ideal.Quotient.mk (.span {c})) (map_zero _) (map_one _), ← Matrix.ext_iff]
    exact forall₂_congr fun i j => (Ideal.Quotient.eq.trans Ideal.mem_span_singleton).symm
  rw [this] at hu hv ⊢
  rw [symplecticSum_map _ _ _ (map_zero _), hu, hv, symplecticSum_one]

variable {G : Type} [Monoid G]

def sumRepresentation (ρ₁ : G →* Mat g₁ R) (ρ₂ : G →* Mat g₂ R) : G →* Mat (g₁ + g₂) R where
  toFun σ := symplecticSum (ρ₁ σ) (ρ₂ σ)
  map_one' := by simp [symplecticSum_one]
  map_mul' := by simp [symplecticSum_mul]

theorem continuous_sumRepresentation [TopologicalSpace G] [TopologicalSpace R] {ρ₁ : G →* Mat g₁ R}
    {ρ₂ : G →* Mat g₂ R} (h₁ : Continuous ρ₁) (h₂ : Continuous ρ₂) : Continuous (sumRepresentation ρ₁ ρ₂) := by
  have (a b : Fin g₁ → SymplecticIndex g₁) (c d : Fin g₂ → SymplecticIndex g₂) :
      Continuous fun σ => directSum ((ρ₁ σ).submatrix a b) ((ρ₂ σ).submatrix c d) :=
    ((h₁.matrix_submatrix a b).matrix_fromBlocks continuous_const continuous_const
      (h₂.matrix_submatrix c d)).matrix_submatrix _ _
  exact (this .inl .inl .inl .inl).matrix_fromBlocks (this .inl .inr .inl .inr) (this .inr .inl .inr .inl)
    (this .inr .inr .inr .inr)

end ring

variable {u : Mat g₁ ℤ_[p]} {v : Mat g₂ ℤ_[p]} {σ : Pt g₁} {τ : Pt g₂} {ψ : ℚ_[p] → ℂ}
  {ϑ₁ : (SymplecticIndex g₁ → ℚ_[p]) → ℂ} {ϑ₂ : (SymplecticIndex g₂ → ℚ_[p]) → ℂ}

theorem fst_act (y : SymplecticIndex (g₁ + g₂) → ℚ_[p]) : fst (Siegel.act (symplecticSum u v) y) = Siegel.act u (fst y) := by
  rw [Siegel.act, symplecticSum_map _ _ _ PadicInt.coe_zero, fst_mulVec, Siegel.act]

theorem snd_act (y : SymplecticIndex (g₁ + g₂) → ℚ_[p]) : snd (Siegel.act (symplecticSum u v) y) = Siegel.act v (snd y) := by
  rw [Siegel.act, symplecticSum_map _ _ _ PadicInt.coe_zero, snd_mulVec, Siegel.act]

theorem theta_directSum (hσ : σ ∈ siegel g₁) (hτ : τ ∈ siegel g₂) (y : SymplecticIndex (g₁ + g₂) → ℚ_[p]) :
    theta (directSum σ τ) y = theta σ (fst y) * theta τ (snd y) := by
  simp only [theta]
  rw [tsum_mul_tsum_of_summable_norm, ← (Fin.appendEquiv g₁ g₂).tsum_eq]
  · refine tsum_congr fun m => ?_
    rw [mul_mul_mul_comm, ← Siegel.e_add, ← AddChar.map_add_eq_mul, ← add_div]
    simp [fst, snd, directSum, mulVec, dotProduct, Fin.sum_univ_add]
  · simpa [sub_eq_add_neg] using Siegel.summable_gaussian hσ fun i => -Siegel.fract (fst y (.inr i))
  · simpa [sub_eq_add_neg] using Siegel.summable_gaussian hτ fun i => -Siegel.fract (snd y (.inr i))

theorem isMarking_sum (hu : IsMarking ψ u) (hv : IsMarking ψ v) : IsMarking ψ (symplecticSum u v) := by
  obtain ⟨ν, hu, e⟩ := hu
  obtain ⟨ν', hv, e'⟩ := hv
  obtain rfl : ν = ν' := Units.ext <| PadicInt.ext <| AddChar.to_mulShift_inj_of_isPrimitive
    (AddChar.IsPrimitive.of_ne_one (ψ := stdChar p) <| AddChar.ne_one_iff.2 <|
      (NormedField.exists_one_lt_norm ℚ_[p]).imp fun _ h => mt Siegel.stdChar_eq_one_iff.1 h.not_ge)
    (AddChar.ext _ _ fun t => (e t).symm.trans (e' t))
  exact ⟨ν, isSimilitude_sum hu hv, e⟩

theorem hasPeriod_mul (h₁ : HasPeriod ψ ϑ₁ σ u) (h₂ : HasPeriod ψ ϑ₂ τ v) :
    HasPeriod ψ (fun y => ϑ₁ (fst y) * ϑ₂ (snd y)) (directSum σ τ) (symplecticSum u v) := by
  obtain ⟨κ₁, e₁⟩ := h₁.eq
  obtain ⟨κ₂, e₂⟩ := h₂.eq
  exact ⟨directSum_mem h₁.mem h₂.mem, isMarking_sum h₁.marking h₂.marking, κ₁ * κ₂, fun y => by
    rw [theta_directSum h₁.mem h₂.mem, fst_act, snd_act, e₁, e₂, mul_mul_mul_comm]⟩

theorem isThetaNull_mul (h₁ : IsThetaNull ψ ϑ₁) (h₂ : IsThetaNull ψ ϑ₂) :
    IsThetaNull ψ fun y => ϑ₁ (fst y) * ϑ₂ (snd y) :=
  let ⟨_, _, h₁⟩ := h₁
  let ⟨_, _, h₂⟩ := h₂
  ⟨_, _, hasPeriod_mul h₁ h₂⟩

theorem isThetaFamily_mul {k R₁ R₂ : Type} [CommRing k] [CommRing R] [CommRing R₁] [CommRing R₂] [Algebra k R]
    [Algebra k R₁] [Algebra k R₂] {ψ₁ ψ₂ : ℚ_[p] → k} {θ₁ : (SymplecticIndex g₁ → ℚ_[p]) → R₁} {θ₂ : (SymplecticIndex g₂ → ℚ_[p]) → R₂}
    {θ : (SymplecticIndex (g₁ + g₂) → ℚ_[p]) → R} (h₁ : IsThetaFamily (algebraMap k R₁ ∘ ψ₁) θ₁)
    (h₂ : IsThetaFamily (algebraMap k R₂ ∘ ψ₂) θ₂) (hψ : ψ₂ = ψ₁) (φ₁ : R₁ →ₐ[k] R) (φ₂ : R₂ →ₐ[k] R)
    (e : ∀ y, θ y = φ₁ (θ₁ (fst y)) * φ₂ (θ₂ (snd y))) : IsThetaFamily (algebraMap k R ∘ ψ₁) θ := fun x => by
  specialize h₁ (x.comp φ₁)
  specialize h₂ (x.comp φ₂)
  simp only [Function.comp_def, RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes, hψ, e, map_mul] at h₁ h₂ ⊢
  exact isThetaNull_mul h₁ h₂

end MainClauses.AnabelianReciprocity.Forms.Hecke.Product
