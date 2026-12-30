import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.SpectralMass
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.KirillovNormalisation
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.WhittakerSchurOrthogonality
open LocalCorrespondence ArtinGalois.EllipticWhittakerLocal

def PeriodInvarianceOfSchurHypotheses : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.SC → σ₁.IsDual σ₂ →
    (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) → Q.Dist σ₁ σ₂

def KirillovSchurOrthogonality : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.SC → σ₁.IsDual σ₂ →
    (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) → Q.Dist σ₁ σ₂ →
    ∃ b : ℝ, 0 < b ∧ ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹, ∀ u₁ ∈ σ₁.Wh Q.D.ψ, ∀ u₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
      Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = (b : ℂ) * (kirD Q.D W₁ u₁ * kirD Q.D W₂ u₂)

def BernsteinZelevinskyPairingUnique : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] (G : Glob F k)
  (Q : QS G) (m : ℕ), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.SC → σ₁.IsDual σ₂ →
    (∃ ω : Q.x.Kˣ →* ℂˣ, σ₁.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1) →
    ∀ (Λ₁ : σ₁.V →ₗ[ℂ] ℂ) (Λ₂ : σ₂.V →ₗ[ℂ] ℂ), IsWhittakerFunctional Q.D.ψ σ₁ Λ₁ → IsWhittakerFunctional Q.D.ψ⁻¹ σ₂ Λ₂ → Λ₁ ≠ 0 → Λ₂ ≠ 0 →
    ∀ B : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ,
      (∀ p : Q.x.G (m + 1), (∀ i, p.val (Fin.last m) i = if i = Fin.last m then 1 else 0) →
        ∀ a b, B (σ₁.π p a) (σ₂.π p b) = B a b) →
      ∃ c : ℂ, ∀ a b, B a b = c * Q.per (fun g => Λ₁ (σ₁.π g a)) (fun g => Λ₂ (σ₂.π g b))

theorem per_zero_left {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QS G) {m : ℕ} (W : Q.x.G (m + 1) → ℂ) : Q.per (m := m) (fun _ => 0) W = 0 := by
  obtain ⟨κ, -, hκ⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.per_eq Q m
  rw [hκ]
  have := ArtinGaloisProofs.SupercuspidalFixedPlace.intN_mul (x := Q.x) (m := m) 0 fun h => W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h)
  simp only [zero_mul] at this ⊢
  rw [this, mul_zero]

theorem per_zero_right {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QS G) {m : ℕ} (W : Q.x.G (m + 1) → ℂ) : Q.per (m := m) W (fun _ => 0) = 0 := by
  obtain ⟨κ, -, hκ⟩ := ArtinGaloisProofs.SupercuspidalFixedPlace.per_eq Q m
  rw [hκ]
  have := ArtinGaloisProofs.SupercuspidalFixedPlace.intN_mul (x := Q.x) (m := m) 0 fun h => W (ArtinGaloisProofs.SupercuspidalFixedPlace.dG h)
  simp only [zero_mul, mul_zero] at this ⊢
  rw [this, mul_zero]

theorem xDist_of (hU : BernsteinZelevinskyPairingUnique) : PeriodInvarianceOfSchurHypotheses := by
  intro F k _ _ _ _ _ G Q m hN hNy σ₁ σ₂ hsc hdu hω W₁ h1 W₂ h2 h
  obtain ⟨Λ, a, hΛ, rfl⟩ := h1
  obtain ⟨Λ', b, hΛ', rfl⟩ := h2
  by_cases z1 : Λ = 0
  · subst z1
    simp only [LinearMap.zero_apply]
    rw [per_zero_left, per_zero_left]
  by_cases z2 : Λ' = 0
  · subst z2
    simp only [LinearMap.zero_apply]
    rw [per_zero_right, per_zero_right]
  obtain ⟨B, hB0, hBi⟩ := hdu
  obtain ⟨c, hc⟩ := hU F k G Q m hN hNy σ₁ σ₂ hsc ⟨B, hB0, hBi⟩ hω Λ Λ' hΛ hΛ' z1 z2 B
    (fun p _ a b => hBi p a b)
  have c0 : c ≠ 0 := fun e => hB0 (LinearMap.ext fun a => LinearMap.ext fun b => by simp [hc a b, e])
  have key : ∀ a b, Q.per (fun g => Λ (σ₁.π g a)) (fun g => Λ' (σ₂.π g b)) = B a b / c := fun a b => by
    rw [hc a b]
    field_simp
  have e1 : (fun x => Λ (σ₁.π (x * Q.up h) a)) = fun x => Λ (σ₁.π x (σ₁.π (Q.up h) a)) := by
    funext x
    rw [map_mul, Module.End.mul_apply]
  have e2 : (fun x => Λ' (σ₂.π (x * Q.up h) b)) = fun x => Λ' (σ₂.π x (σ₂.π (Q.up h) b)) := by
    funext x
    rw [map_mul, Module.End.mul_apply]
  show Q.per (fun x => Λ (σ₁.π (x * Q.up h) a)) (fun x => Λ' (σ₂.π (x * Q.up h) b)) = _
  rw [e1, e2, key, key, hBi]

theorem kirillovPairing_const_mul_left {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (c : ℂ) (W u : x.G (m + 1) → ℂ) :
    kirD D (fun g => c * W g) u = c * kirD D W u := by
  obtain ⟨κ, -, hκ⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property x D m
  unfold kirD
  have e : (fun h : x.G m => LocalCorrespondence.ev (fun g => c * W g) (QL.d1 h.val) * conj (LocalCorrespondence.ev u (QL.d1 h.val))) =
      fun h => c * (LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev u (QL.d1 h.val))) := by
    funext h
    simp only [LocalCorrespondence.ev]
    split_ifs <;> ring
  rw [hκ, hκ, e, ArtinGaloisProofs.SupercuspidalFixedPlace.intN_mul, mul_left_comm]

theorem xOrth_holds : KirillovSchurOrthogonality := ArtinGaloisProofs.SplitSchurOrthogonality.orth

theorem schur_orthogonality_of_pieces (hD : PeriodInvarianceOfSchurHypotheses) (hO : KirillovSchurOrthogonality) : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.XSchur := by
  intro F k _ _ _ _ _ G Q m hN hNy σ₁ σ₂ hsc hdu hω
  have hDist := hD F k G Q m hN hNy σ₁ σ₂ hsc hdu hω
  refine ⟨hDist, ?_⟩
  obtain ⟨b, hb0, hb⟩ := hO F k G Q m hN hNy σ₁ σ₂ hsc hdu hω hDist
  refine ⟨b, hb0, fun W₁ h1 W₂ h2 e1 e2 => ?_⟩
  have hBv : Q.Bv (Q.SplitTestFunctionOfWhittaker W₁ W₂) σ₁ σ₂ b := by
    refine ⟨W₁, h1, fun g => (b : ℂ) * W₂ g, ArtinGaloisProofs.SupercuspidalFixedPlace.const_mul_mem_whittakerModel₂ h2 _, fun u₁ hu₁ u₂ hu₂ => ?_, by simp [e1, e2]⟩
    rw [kirillovPairing_const_mul_left, hb W₁ h1 W₂ h2 u₁ hu₁ u₂ hu₂]
    ring
  exact ⟨hBv, fun b' hb' => ArtinGaloisProofs.SplitSchurOrthogonality.uniq Q hsc ⟨W₁, h1, fun e => by simp [e] at e1⟩
    ⟨W₂, h2, fun e => by simp [e] at e2⟩ hBv hb'⟩

theorem schurOrthogonality_of_periodInvariance (hD : PeriodInvarianceOfSchurHypotheses) : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.XSchur := schur_orthogonality_of_pieces hD xOrth_holds

theorem xSchur_of_mirabolicInvariantPairingUnique (hU : BernsteinZelevinskyPairingUnique) : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.XSchur := schurOrthogonality_of_periodInvariance (xDist_of hU)

end ArtinGalois.AutomorphicHeckeAnalysis.WhittakerSchurOrthogonality
