import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part05.StatementsPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part02.Lemmas

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
open Module PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (PicardTorsionBasis IsPrincipalDivisorOf OnK Cor)
open scoped Classical
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
def IsDegreeOfCupOfCharacters (n : ℕ) (ζ : k) (x : Fin 2 → Pic k F) (r : AddCircle (1 : ℚ)) : Prop := ∃ (F' G : Type) (_ : Field F') (_ : Algebra k F') (_ : Group G) (_ : Finite G) (q : F →ₐ[k] F') (ρ : G →* F' ≃ₐ[k] F') (χ : Fin 2 → G → ℕ), IsFunField k F' ∧ ProPCurves.F.Fr ρ ∧
  (∀ a, (∀ s, ρ s a = a) ↔ a ∈ q.range) ∧ (∀ i, ∃ g D y, x i = QuotientAddGroup.mk D ∧ IsPrincipalDivisorOf g (n • D) ∧ y ^ n = q g ∧ ∀ s, ρ s y = ζ ^ χ i s • y) ∧ ProPCurves.F.HasClassDegree ρ (fun s t => ζ ^ (χ 0 s * χ 1 t)) r
variable {l : ℕ} [Fact l.Prime] (ζ : ℕ → k) (T : PicardTorsionBasis l k F)
variable (l) in
def RootsOfUnityCondition : Prop := ∀ m, IsPrimitiveRoot (ζ m) (l ^ m) ∧ ζ (m + 1) ^ l = ζ m
def BilinearFormAtAllLevels (β : LinearMap.BilinForm ℚ_[l] (Fin T.w → ℚ_[l])) : Prop := ∀ (m : ℕ) (v : Fin 2 → Fin T.w → ℚ_[l]), ‖v‖ ≤ 1 → ∃ r : ℤ, ‖(β (v 0) (v 1) - r) / l ^ m‖ ≤ 1 ∧ IsDegreeOfCupOfCharacters (l ^ m) (ζ m) (fun i => T.b (((l : ℚ_[l]) ^ m)⁻¹ • v i)) (r / l ^ m : ℚ)
end
def ForallTorsionBasisData (R : ∀ (l : ℕ) [Fact l.Prime] (k F : Type) [Field k] [Field F] [Algebra k F], (ℕ → k) → PicardTorsionBasis l k F → Prop) : Prop := ∀ (l : ℕ) [Fact l.Prime] (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] ζ T, IsFunField k F → RootsOfUnityCondition l ζ → R l k F ζ T
def W0 : Prop := ForallTorsionBasisData fun l _ k F _ _ _ ζ T => (∀ m (x : Fin 2 → Pic k F) r r', IsDegreeOfCupOfCharacters (l ^ m) (ζ m) x r → IsDegreeOfCupOfCharacters (l ^ m) (ζ m) x r' → r = r') ∧ ((CharZero k ∨ ∀ m (x : Fin 2 → Pic k F), l ^ m • x = 0 → ∃ r, IsDegreeOfCupOfCharacters (l ^ m) (ζ m) x r) → ∃ β, BilinearFormAtAllLevels ζ T β)
def W1 : Prop := ForallTorsionBasisData fun l _ k F _ _ _ ζ T => ∀ β, BilinearFormAtAllLevels ζ T β → (∀ s g, OnK s g → ∀ v w, β (ms T s v) (ms T s w) = ((cyclotomicCharacter k l g : ℤ_[l]ˣ) : ℤ_[l]) • β v w) ∧
  ∀ (F' : Type) [Field F'] [Algebra k F'] (e : F →ₐ[k] F') m (D : Fin 2 → HDiv k F) (D' : Fin 2 → HDiv k F') r, IsFunField k F' → (∀ i, PadicSections.G.ZarhinThetaJacobians.IsDivisorPullback₂ e (D i) (D' i)) → IsDegreeOfCupOfCharacters (l ^ m) (ζ m) (fun i => (D i : Pic k F)) r → IsDegreeOfCupOfCharacters (l ^ m) (ζ m) (fun i => (D' i : Pic k F')) (finrank e.fieldRange F' • r)
section
variable {p : ℕ} [Fact p.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap p Ω κ} {M : GaussModel b F} (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i))
def IsClassReduction₂ : Prop := ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W')
def rd {a : κ} (u : ∀ i, PtL a (M.Fb i)) (x : M.SameComponentClasses) : Pt a := ∑ i, pu a (u i) (φ x i)
end
def W2 : Prop := ∀ (p n : ℕ) [Fact p.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap p Ω κ) (M : GaussModel b F) φ (ζ : b.O) (x : Fin 2 → M.SameComponentClasses) r, IsClassReduction₂ φ → ¬ p ∣ n → IsPrimitiveRoot ζ n → IsDegreeOfCupOfCharacters n ζ.1 (fun s => (x s).1) r →
  ∃ r' : Fin M.n → _, r = ∑ i, r' i ∧ ∀ i, IsDegreeOfCupOfCharacters n (b.r ζ) (fun s => φ (x s) i) (r' i)
def W4 : Prop := ForallTorsionBasisData fun l _ κ L _ _ _ ζ T => ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] (_ : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap p Ω κ) (a : κ) (g : PtL a L), IsLegendreParameter a → H.IsGenericLegendrePoint a g → T.w = 2 ∧ ∃ β ≠ 0, BilinearFormAtAllLevels ζ T β ∧ β.IsAlt
def ForallLocalCurveAction (R : ∀ (p : ℕ) [Fact p.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap p Ω κ) (a : κ) (ε : ℤˣ) (k : FinitePadicSubfield p) (Λ : AbsoluteGenusZero.N.Lw b a ε k) (τ : Au p → ConstantPreservingAut₃ Ω F) (T : PicardTorsionBasis p Ω F) (M : GaussModel b F), AbsoluteGenusZero.N.Lc τ T Λ M → Prop) : Prop :=
  AbsoluteGenusZero.N.ForAllCurveActions fun p _ Ω κ F _ _ _ _ b a ε _ τ T => ∀ k Λ M c, R p Ω κ F b a ε k Λ τ T M c
def R1 : Prop := ForallLocalCurveAction fun p _ _ κ _ _ _ _ _ _ _ _ _ _ _ _ M _ => ∀ φ, IsClassReduction₂ φ → ∀ l : ℕ, l.Prime → l ≠ p → ∀ (m : ℕ) (y : ∀ i, Pic κ (M.Fb i)), l ^ m • y = 0 → ∃ (x : M.SameComponentClasses) (n : ℕ), l ^ n • x = 0 ∧ φ x = y
def R2 : Prop := ForallLocalCurveAction fun p _ Ω _ F _ _ _ _ b a _ _ Λ _ T M c => ∀ φ (u u' : ∀ i, PtL a (M.Fb i)) (J J' : Fin M.n → CoverHom Λ.E c.S) (N : ℤ) (A : Pic Ω F →+ Pic Ω F) (g : End ℚ_[p] c.U) (t : End ℚ_[p] Λ.E.toSv.Z), IsClassReduction₂ φ → (∀ i, IsInducedByPoint c.X Λ.E i (u i) (J i) ∧ IsInducedByPoint c.X Λ.E i (u' i) (J' i)) →
  (Cor A ∧ t = 1 ∨ ∃ k₀ C, Λ.IsCompatibleCyclotomicDatum k₀ C ∧ ∃ σ ∈ C.I, ∃ s, AbsoluteGenusZero.N.AutLiesOver b s σ ∧ s.σ M.t = M.t ∧ A = Pic.push s ∧ t = C.t σ) → (∀ v, (g v).1 = mq T A v) → t ∘ₗ (∑ i, J' i) ∘ₗ c.ι = N • (∑ i, J i) ∘ₗ c.ι ∘ₗ g →
  ∃ n ≠ (0 : ℕ), ∀ x y : M.SameComponentClasses, y.1 = A x → n • rd φ u' x = n • N • rd φ u y
set_option synthInstance.maxHeartbeats 200000 in
def F3 : Prop := ∀ (l : ℕ) [Fact l.Prime], ForallLocalCurveAction fun p _ Ω _ F _ _ _ _ b _ ε k Λ τ T M c => ∀ q n (x x' : Fin n → c.lat) (y y' : Fin n → LAdicHomSpace c) ζ (T' : PicardTorsionBasis l Ω F) β σ (S : Submodule ℚ_[l] (Fin T'.w → ℚ_[l])), l ≠ p → IsDegreeForm c q → AreDualBases c q y y' → (∀ i, (x i).1 = y i ∧ (x' i).1 = y' i) → RootsOfUnityCondition l ζ →
  BilinearFormAtAllLevels ζ T' β → IsIsometryFixingField k σ → (∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ p ^ (2 * Λ.f)‖ < 1) → (∀ v, v ∈ S ↔ ms T' (τ σ) v = ((ε : ℤ) * p) ^ Λ.f • v) → ∃ (γ : LinearMap.BilinForm ℚ_[l] (Fin 2 → ℚ_[l])) (I : Fin 2 → End ℚ_[l] (Fin 2 → ℚ_[l])) (Ξ : c.lat →+ S →ₗ[ℚ_[l]] Fin 2 → ℚ_[l]),
    γ ≠ 0 ∧ γ.IsAlt ∧ (∀ s, (∀ m : ℤ, Λ.Y.I s * Λ.Y.I s = m → I s * I s = m) ∧ ∀ e e', γ (I s e) e' = -γ e (I s e')) ∧ I 0 * I 1 = -(I 1 * I 0) ∧
    (∀ w : c.lat →+ Fin 2 → ℚ_[l], (∀ s (j j' : c.lat), j'.1 = Λ.Y.I s ∘ₗ j.1 → w j' = I s (w j)) ↔ ∃ v, ∀ j, w j = Ξ j v) ∧ (∀ v w : S, β v w = ∑ i, γ (Ξ (x i) v) (Ξ (x' i) w)) ∧ ∀ (A : Pic Ω F →+ Pic Ω F) (g : End ℚ_[p] c.U) (t : End ℚ_[p] Λ.E.toSv.Z) (j j' : c.lat),
      (Cor A ∧ t = 1 ∨ ∃ k₀ C, Λ.IsCompatibleCyclotomicDatum k₀ C ∧ ∃ σ ∈ C.I, ∃ s, AbsoluteGenusZero.N.AutLiesOver b s σ ∧ s.σ M.t = M.t ∧ A = Pic.push s ∧ t = C.t σ) → (∀ v, (g v).1 = mq T A v) → t ∘ₗ j'.1 = j.1 ∘ₗ g → ∀ v v' : S, v'.1 = mq T' A v → Ξ j' v = Ξ j v'
def OfG : Prop := PushPullAdjoint → W0 → W1 → W2 → W4 → R1 → R2 → F3
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.L
