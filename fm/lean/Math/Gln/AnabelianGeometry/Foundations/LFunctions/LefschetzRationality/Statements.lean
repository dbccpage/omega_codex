import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.Poles.Pole

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def AveragedTwistedLefschetz : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E), IsUnramifiedOneModCube l W → ¬ TauEqFourOnGeometricPart p W →
  ∀ s : HE.GK K →* (EllAdicAlgClosure l)ˣ, Continuous (fun g => (s g : EllAdicAlgClosure l)) →
    (∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) →
    (∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) →
  ∀ (f : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    3 ≤ f.card → IsHecke f ch → GalOf pi f ch et →
    ∃ (r : ℕ) (Γ : Type) (_ : Group Γ) (_ : Fintype Γ)
      (τ : Γ →* Matrix.GeneralLinearGroup (Fin r) (PadicAlgCl l)) (e : Γ →* (PadicAlgCl l)ˣ)
      (T : Matrix.GeneralLinearGroup (Fin r) (PadicAlgCl l)) (σ : Γ ≃* Γ) (g : HE.GK K),
      (∀ i k, ‖(T : Matrix (Fin r) (Fin r) (PadicAlgCl l)) i k‖ ≤ 1) ∧
      (∀ i k, ‖((T⁻¹ : Matrix.GeneralLinearGroup (Fin r) (PadicAlgCl l)) :
        Matrix (Fin r) (Fin r) (PadicAlgCl l)) i k‖ ≤ 1) ∧
      (∀ γ, T * τ γ * T⁻¹ = τ (σ γ)) ∧ (∀ γ, e (σ γ) = e γ) ∧
      ∀ m : ℕ, 1 ≤ m → tS pi f (y0 j W s) ch m =
        -((∑ γ : Γ, ((e γ)⁻¹ : (PadicAlgCl l)ˣ) *
            (((Nat.card ka : PadicAlgCl l) * ((et g)⁻¹ : (PadicAlgCl l)ˣ)) ^ m *
              Matrix.trace ((τ γ : Matrix (Fin r) (Fin r) (PadicAlgCl l)) *
                (T : Matrix (Fin r) (Fin r) (PadicAlgCl l)) ^ m))) / (Fintype.card Γ : PadicAlgCl l))

def CharacterIdempotentNormalized : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (Γ : Type) [Group Γ] [Fintype Γ]
    (τ : Γ →* Matrix.GeneralLinearGroup (Fin r) F) (e : Γ →* Fˣ)
    (T : Matrix.GeneralLinearGroup (Fin r) F) (σ : Γ ≃* Γ), (Fintype.card Γ : F) ≠ 0 →
    (∀ γ, T * τ γ * T⁻¹ = τ (σ γ)) → (∀ γ, e (σ γ) = e γ) →
    ∃ P : Matrix (Fin r) (Fin r) F, P * P = P ∧ P * (T : Matrix (Fin r) (Fin r) F) = T * P ∧
      ∀ M : Matrix (Fin r) (Fin r) F,
        (∑ γ : Γ, ((e γ)⁻¹ : Fˣ) * Matrix.trace ((τ γ : Matrix (Fin r) (Fin r) F) * M)) /
          (Fintype.card Γ : F) = Matrix.trace (P * M)

def CardDivCharacterIsUnit : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] (et : HE.GK K →* (PadicAlgCl l)ˣ),
    IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    ∀ g, ‖(Nat.card ka : PadicAlgCl l) * ((et g)⁻¹ : (PadicAlgCl l)ˣ)‖ = 1

def IdempotentTracePowerSum : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (T P : Matrix (Fin r) (Fin r) (PadicAlgCl l)),
    P * P = P → P * T = T * P → (∀ i k, ‖T i k‖ ≤ 1) →
    (∃ Ti : Matrix (Fin r) (Fin r) (PadicAlgCl l), T * Ti = 1 ∧ ∀ i k, ‖Ti i k‖ ≤ 1) →
    ∃ A : Multiset (PadicAlgCl l), (∀ a ∈ A, ‖a‖ = 1) ∧
      ∀ m : ℕ, 1 ≤ m → Matrix.trace (P * T ^ m) = ps A m

theorem lefschetzRationality_of_averagedTwistedLefschetz (h1 : AveragedTwistedLefschetz) (h2 : CharacterIdempotentNormalized) (h3 : CardDivCharacterIsUnit) (h4 : IdempotentTracePowerSum) :
    LratX := by
  intro l p _ hp hlp ka K _ _ _ _ _ hF pi hpi E _ _ _ _ _ j W hW hD s hsc hs2 hs1 f ch et h3f hH hG
  obtain ⟨r, Γ, _, _, τ, e, T, σ, g, hT1, hT2, hσ, he, htr⟩ :=
    h1 l p hp hlp ka K hF pi hpi E j W hW hD s hsc hs2 hs1 f ch et h3f hH hG
  set c : PadicAlgCl l := (Nat.card ka : PadicAlgCl l) * ((et g)⁻¹ : (PadicAlgCl l)ˣ) with hcdef
  have hc : ‖c‖ = 1 := h3 l p hp hlp ka K et hG.1 g
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc; exact zero_ne_one hc
  have hcard : (Fintype.card Γ : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨P, hPP, hPT, hPM⟩ := h2 (PadicAlgCl l) r Γ τ e T σ hcard hσ he
  obtain ⟨A, hA1, hA⟩ := h4 l r (c • (T : Matrix (Fin r) (Fin r) (PadicAlgCl l))) P hPP
    (by rw [Matrix.mul_smul, Matrix.smul_mul, hPT])
    (fun i k => by rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]; exact hT1 i k)
    ⟨c⁻¹ • ((T⁻¹ : Matrix.GeneralLinearGroup (Fin r) (PadicAlgCl l)) :
        Matrix (Fin r) (Fin r) (PadicAlgCl l)),
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
        Units.mul_inv],
      fun i k => by
        rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hc, inv_one, one_mul]
        exact hT2 i k⟩
  refine ⟨A, hA1, fun m hm => ?_⟩
  rw [htr m hm, ← hA m hm, smul_pow, Matrix.mul_smul, Matrix.trace_smul, ← hPM, smul_eq_mul]
  congr 1
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
