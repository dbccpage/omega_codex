import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ConstantSecondRatio
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ScaledTranslateSquare
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ValuationInequalities

noncomputable section

open Classical

namespace PadicSections.G.CharactersAlongProgressions

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField PadicSections.G.IteratedTranslation PadicSections.G.QuadraticRecurrence
  PadicSections.G.ThetaQuasiPeriodicity

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem rc_quad (A B G : Ω) : HasConstantSecondRatio (fun s : ℕ => A * B ^ s * G ^ (s * s)) :=
  ⟨G ^ 2, fun s => by ring⟩

theorem rc_Q {M : Type} [AddCommGroup M] (Q : M → Ωˣ) (hQ : IsQuadraticUnitsFunction Q) (x b : M) :
    HasConstantSecondRatio (fun s : ℕ => ((Q (x + s • b) : Ωˣ) : Ω)) := by
  set q : ℕ → Ω := fun s => ((Q (x + s • b) : Ωˣ) : Ω) with hqdef
  have hq : ∀ s, q s ≠ 0 := fun s => Units.ne_zero _
  have e : ∀ t : ℕ, x + t • b + b = x + (t + 1) • b := by intro t; rw [succ_nsmul]; abel
  have h3 : ∀ s, q (s + 3) * q (s + 1) ^ 3 = q (s + 2) ^ 3 * q s := by
    intro s
    have := congrArg (fun u : Ωˣ => (u : Ω)) (hQ (x + s • b) b b b)
    simp only [Units.val_mul, e] at this
    simp only [hqdef]
    rw [show s + 1 + 1 + 1 = s + 3 from rfl, show s + 1 + 1 = s + 2 from rfl] at this
    linear_combination this
  refine ⟨q 2 * q 0 / q 1 ^ 2, fun s => ?_⟩
  induction s with
  | zero => field_simp [hq 1]
  | succ s ih =>
    have h := h3 s
    rw [show s + 1 + 2 = s + 3 from rfl, show s + 1 + 1 = s + 2 from rfl]
    apply mul_right_cancel₀ (pow_ne_zero 2 (hq (s + 1)))
    linear_combination h + q (s + 2) ^ 2 * ih

theorem thetaCharacter_add_left₂ (T : ThetaVarietyData K Ω) (y y' : T.M) (hy : y ∈ T.Λ) (hy' : y' ∈ T.Λ) (X : T.M) :
    T.χx (y + y') X = T.χx y X * T.χx y' X := by
  have e : (⟨y + y', T.Λ.add_mem hy hy'⟩ : T.Λ) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
  simp only [ThetaVarietyData.χx, hy, hy', T.Λ.add_mem hy hy', dite_true, ThetaVarietyData.χv, e, map_add,
    AddMonoidHom.add_apply, toMul_add, Units.val_mul]

theorem character_along_progression {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (μ δ : T.M) (hμ : μ ∈ T.Λ)
    (hδ : δ ∈ T.Λ) : HasConstantSecondRatio (fun s : ℕ => T.cx (μ + s • δ)) := by
  refine ⟨T.χx δ δ, fun s => ?_⟩
  have hs : ∀ t : ℕ, μ + (t + 1) • δ = μ + t • δ + δ := by intro t; rw [succ_nsmul]; abel
  have hy : μ + s • δ ∈ T.Λ := T.Λ.add_mem hμ (T.Λ.nsmul_mem hδ s)
  simp only
  rw [show s + 2 = s + 1 + 1 from rfl, hs (s + 1), hs s]
  rw [PadicSections.G.ValuationBoundOfPower.thetaMultiplier_add T hT _ _ (T.Λ.add_mem hy hδ) hδ, thetaCharacter_add_left₂ T _ _ hy hδ,
    PadicSections.G.ValuationBoundOfPower.thetaMultiplier_add T hT _ _ hy hδ]
  ring

theorem chi_close (T : ThetaVarietyData K Ω) (μ δ c b : T.M) (hμ : μ ∈ T.Λ) (hδ : δ ∈ T.Λ) (s : ℕ) :
    T.χx (μ + s • δ) (c + s • b) =
      T.χx μ c * (T.χx μ b * T.χx δ c) ^ s * T.χx δ b ^ (s * s) := by
  rw [thetaCharacter_add_left₂ T _ _ hμ (T.Λ.nsmul_mem hδ s), thetaCharacter_nsmul_left₂ T _ hδ, thetaCharacter_add_right T _ hμ, thetaCharacter_add_right T _ hδ,
    thetaCharacter_nsmul_right₂ T _ hμ, thetaCharacter_nsmul_right₂ T _ hδ]
  ring

theorem chi_lin (T : ThetaVarietyData K Ω) (μ δ A : T.M) (hμ : μ ∈ T.Λ) (hδ : δ ∈ T.Λ) (s : ℕ) :
    T.χx (μ + s • δ) A = T.χx μ A * T.χx δ A ^ s := by
  rw [thetaCharacter_add_left₂ T _ _ hμ (T.Λ.nsmul_mem hδ s), thetaCharacter_nsmul_left₂ T _ hδ]

theorem eta_lin {M : Type} [AddCommGroup M] (η : M →+ Additive Ωˣ) (c b : M) (s : ℕ) :
    ((Additive.toMul (η (c + s • b)) : Ωˣ) : Ω) =
      ((Additive.toMul (η c) : Ωˣ) : Ω) * ((Additive.toMul (η b) : Ωˣ) : Ω) ^ s := by
  simp [map_add, map_nsmul, toMul_add, toMul_nsmul, Units.val_mul, Units.val_pow_eq_pow_val]

end PadicSections.G.CharactersAlongProgressions
