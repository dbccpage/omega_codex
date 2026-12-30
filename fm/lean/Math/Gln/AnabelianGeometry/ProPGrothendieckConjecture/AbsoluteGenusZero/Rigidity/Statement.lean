import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
def RgT {p : ℕ} [Fact p.Prime] (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (ζ : k) (θ : ℂ_[p]) (m : ℕ) (D : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℤ) : Prop :=
  ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (u y : F) (Y : Fin 1 → IntermediateField (PadicAlgCl p) F) (d : F ≃ₐ[k⟮u⟯] F) (π : (F ≃ₐ[k⟮u⟯] F) → _ → _)
    (τ : (F ≃ₐ[k⟮u⟯] F) → Module.End ℂ_[p] (CurveHomProduct p Y)) (η : (F ≃ₐ[k⟮u⟯] F) →* Module.End ℂ_[p] ((τ d).eigenspace θ)), Y 0 = (PadicAlgCl p)⟮u, y⟯ → Cv (Y 0) ∅ →
    y ^ p ^ m = ∏ v ∈ D, (u - algebraMap _ F v) ^ e v → π d = id → d y = algebraMap k F ζ * y →
    (∀ γ, IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, (η γ l).1 = τ γ l.1) → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ ∧
    ∀ (Ω' : Type) [Field Ω'] [Algebra (PadicAlgCl p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (C : Fin r → IntermediateField (PadicAlgCl p) Ω') ε B, IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
      ∀ g s ρ σ s' ρ' (M : Module.End ℂ_[p] ((τ d).eigenspace θ)), IsCurvePermutingAction Y g 1 s ρ → Commute ρ (τ d) → IsCurvePermutingAction C g σ s' ρ' → Commute ε ρ' → (∀ T ∈ B, T ∘ₗ M = ρ' ∘ₗ T) →
        ∃ x : ℂ_[p], ∀ l, ρ l.1 = x • (M l).1
def RigidityConstants : Prop := ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)) D e Z, p ≠ 2 → WildCyclicCoverRigidity p → FiniteDimensional ℚ_[p] L → IsAdmissibleWildDivisor L D e Z →
  ∀ᶠ m in Filter.atTop, ∀ ζ₀ : PadicAlgCl p, IsPrimitiveRoot ζ₀ (p ^ m) → ∃ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (ζ : k), L ≤ k ∧ ζ.1 = ζ₀ ∧ (∀ v ∈ D, v ∈ k) ∧
    ∀ θ, IsPrimitiveRoot θ (p ^ m) → RgT k ζ θ m D e
def RigidityRoot : Prop := ForAllGenusZeroCurves fun p _ _ _ F _ _ _ _ M S h => ∀ u w ζ O (a b c : Cusp₂ S) (D : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℤ) ψ x, IsLayerCoordinateSystem h u w ζ → IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → (∀ v ∈ D, ∃ d, ¬ SameCuspClass O d b ∧ cr u O a b c d = v) →
  IsCuspCharacter O (fun d => if SameCuspClass O d b then -∑ v ∈ D, (e v : ℤ_[p]) else if cr u O a b c d ∈ D then (e (cr u O a b c d) : ℤ_[p]) else 0) ψ → x = wn u w O a b c →
  M ≤ (PadicAlgCl p)⟮x⟯ ∧ (∀ s, h s ∈ O ↔ s.1 x = x) ∧ ∀ m, ∃ y : F, y ≠ 0 ∧ y ^ p ^ m = ∏ v ∈ D, (x - algebraMap _ F v) ^ e v ∧ ∀ s, h s ∈ O → ζ m ^ (ψ (h s)).appr m • s.1 y = y
def RigidityPreservedData : Prop := ForAllGenusZeroCurves fun p _ _ _ _ _ _ _ _ _ S h => ∀ u w ζ O (a b c : Cusp₂ S), IsLayerCoordinateSystem h u w ζ → IsLayer₂ S O → ThreeDistinctCuspClasses O a b c →
  (∀ (e : Cusp₂ S → _) ψ, IsCuspCharacter O e ψ → (∀ d, IsUnit (e d) → ∃ q ∈ O, ψ q = -1) ∧ ∀ α : CuspidalAut S, α.1.2.1 = 1 → CuspidalAut.PreservesLayerAndCuspClasses α O → ∀ q ∈ O, α.1.1 q ∈ O ∧ ψ (α.1.1 q) = ψ q) ∧
  ∀ γ (g : RingAut (PadicAlgCl p)) (α : CuspidalAut S), Og γ g → ActsByCuspidalAut h γ α → CuspidalAut.PreservesLayerAndCuspClasses α O → γ (wn u w O a b c) = wn u w O a b c ∧ ∀ d, g (cr u O a b c d) = cr u O a b c d
def RigidityCharacterPart : Prop := ForAllGenusZeroCurves fun p _ _ P F _ _ _ _ M S h => ∀ (O : OpenSubgroup P) (χ : O →* ℂ_[p]) (Y : Fin 1 → IntermediateField (PadicAlgCl p) F) (θ : ℂ_[p]) (q₀ : O), IsLocallyConstant χ → M ≤ Y 0 →
  (∀ s, (∃ n : χ.ker, n.1.1 = h s) ↔ ∀ z ∈ Y 0, s.1 z = z) → θ * χ q₀ = 1 → (∀ d, ∃ n : ℕ, χ d = θ ^ n) →
  Cv (Y 0) ∅ ∧ ∃ (Δ : Subgroup (CuspidalAut S)) (H : Submodule ℂ_[p] (χ.ker → ℂ_[p])) (η : Δ →* Module.End ℂ_[p] H) (τ : Δ → Module.End ℂ_[p] (CurveHomProduct p Y)) (Φ : H →ₗ[ℂ_[p]] CurveHomProduct p Y),
    (∀ α, α ∈ Δ ↔ ∀ x : O, ∃ y : O, y.1 = α.1.1 x ∧ χ y = χ x) ∧
    (∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p {x : χ.ker | x.1.1 ∈ ⋃₀ CuspidalInertiaGroups S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = χ d * l x) ∧
    (∀ (α : Δ) (l : H) (x y : χ.ker), y.1.1 = α.1.1.1 x.1 → (η α l).1 y = l.1 x) ∧ Function.Injective Φ ∧ (∀ α l, Φ (η α l) = τ α (Φ l)) ∧
    (∀ δ : Δ, (∀ q, δ.1.1.1 q = q₀ * q * (q₀ : P)⁻¹) → Φ.range = (τ δ).eigenspace θ ∧ ∀ α, Commute (τ α) (τ δ)) ∧
    ∀ (α : Δ) γ, ActsByCuspidalAut h γ α.1 → ∀ l (s t : Ge (Y 0)), (∀ z, t.1 (γ z) = γ (s.1 z)) → (τ α l 0).1 t = (l 0).1 s
def RgE : Prop := ForAllGenusZeroCurves fun p _ _ P F _ _ _ _ M S h => ∀ (O : Subgroup P) (x y : F) (n : ℕ) (ζ : PadicAlgCl p) (t : P → ℕ) (D : Finset (PadicAlgCl p)) (e : PadicAlgCl p → ℤ), n ≠ 0 → IsPrimitiveRoot ζ n → y ≠ 0 →
  y ^ n = ∏ v ∈ D, (x - algebraMap _ F v) ^ e v → (∀ s, h s ∈ O ↔ s.1 x = x) → (∀ s, h s ∈ O → ζ ^ t (h s) • s.1 y = y) →
  (∀ s, (h s ∈ O ∧ ζ ^ t (h s) = 1) ↔ ∀ z ∈ (PadicAlgCl p)⟮x, y⟯, s.1 z = z) ∧
  (∀ γ (g : RingAut (PadicAlgCl p)), Og γ g → γ x = x → (∀ v ∈ D, g v = v) → (∀ z, γ z ∈ (PadicAlgCl p)⟮x, y⟯ ↔ z ∈ (PadicAlgCl p)⟮x, y⟯) ∧
    (g ζ = ζ → ∀ α : CuspidalAut S, ActsByCuspidalAut h γ α → ∀ q ∈ O, α.1.1 q ∈ O ∧ ζ ^ t (α.1.1 q) = ζ ^ t q)) ∧
  (∀ (s : Ge M) (γ : RingAut F) (α : CuspidalAut S), (∀ z, γ z = s.1 z) → ActsByCuspidalAut h γ α → ∀ q, α.1.1 q = h s * q * (h s)⁻¹) ∧
  ∀ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (s : Ge M), h s ∈ O → ∃ d : F ≃ₐ[k⟮x⟯] F, (∀ z, d z = s.1 z) ∧ ∀ c : PadicAlgCl p, d (algebraMap _ F c) = algebraMap _ F c
end ProPGrothendieck.AbsoluteGenusZero
