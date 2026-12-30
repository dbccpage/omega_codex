import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N Multiplicative
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F E : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [AddCommGroup E] [Module ℚ_[l] E] (b : ConstantFieldWithResidueMap l Ω κ)
def HasFrobeniusDegree₂ (k : FinitePadicSubfield l) (σ : Au l) (n : ℤ) : Prop := IsIsometryFixingField k σ ∧ ∀ c, ‖c‖ ≤ 1 → ‖σ c ^ l ^ n.toNat - c ^ l ^ (-n).toNat‖ < 1
def ExtendsToAllDegrees (k : FinitePadicSubfield l) (C : Cy l (Au l) E) (w : Au l → End ℚ_[l] E) : Prop := ∀ σ n, HasFrobeniusDegree₂ k σ n → (n = 0 → w σ = C.t σ) ∧ (∀ i, Commute (w σ) (C.q i)) ∧ ∀ σ' n', HasFrobeniusDegree₂ k σ' n' → w (σ * σ') = w σ * w σ'
variable {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)) (t : F)
def WeightActionCondition (k : FinitePadicSubfield l) (w : Au l → End ℚ_[l] E) : Prop := ∀ σ n s, HasFrobeniusDegree₂ k σ n → AutLiesOver b s σ → s.σ t = t → ∃ g : End ℚ_[l] U, (∀ v, (g v).1 = ms T s v) ∧ ∀ j ∈ L, w σ⁻¹ ∘ₗ j ∘ₗ g ∈ L
def IsOnePartOverDisc (z : ConstantPreservingAut₃ Ω F) (x w : F) (P : ValuationSubring F) : Prop := LiesOverGaussPoint₂ b x P ∧ w ∈ P ∧ P.valuation (w ^ l - w - x ^ 2) < 1 ∧ z.σ x = x ∧ P.valuation (z.σ w - w - 1) < 1 ∧ ∀ a ∈ P, z.σ a ∈ P
def AutomorphismPlaceCondition (s : ConstantPreservingAut₃ Ω F) (P : ValuationSubring F) : Prop := ∀ a ∈ P, P.valuation (s.σ a - a) < 1
def CyclicPlaceCondition (C : Cy l (Au l) E) (z : ConstantPreservingAut₃ Ω F) (P : ValuationSubring F) : Prop := ∃ j ∈ L, j ≠ 0 ∧ (∀ v : U, ms T z v = v → j v = 0) ∧ ∀ σ ∈ C.I, ∀ s, AutLiesOver b s σ → s.σ t = t → AutomorphismPlaceCondition s P → ∀ v v' : U, v'.1 = ms T s v → j v' = C.t σ (j v)
end
def WeightActionLemma : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ Ω _ _ _ _ _ _ b a ε _ _ _ => ∀ (k₀ k : FinitePadicSubfield l) (Λ : AbsoluteGenusZero.N.Lw b a ε k) C, Λ.IsCompatibleCyclotomicDatum k₀ C → ∃ w, ExtendsToAllDegrees k₀ C w ∧ ∀ (F : Type) [Field F] [Algebra Ω F] τ (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (c : AbsoluteGenusZero.N.Lc τ T Λ M), WeightActionCondition b c.lat M.t k₀ w
def Q7 : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ _ _ F _ _ _ _ b a ε _ τ T => ∀ (k₀ k : FinitePadicSubfield l) (Λ : AbsoluteGenusZero.N.Lw b a ε k) C (M : GaussModel b F) (c : AbsoluteGenusZero.N.Lc τ T Λ M) z x w i, Λ.IsCompatibleCyclotomicDatum k₀ C → IsCommutingOrderPrimeAut τ M.t k z → IsOnePartOverDisc b z x w (M.V i) → CyclicPlaceCondition b c.lat M.t C z (M.V i)
def WeightFirstStatement : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ Ω _ F _ _ _ _ b _ _ k₁ τ T => ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis l Ω F') (k₀ : FinitePadicSubfield l) (t x w : F) z P (t' : F') (n : ℕ) (a' : Fin n → _), Ac b.j k₁ τ' → Transcendental Ω t → Transcendental Ω t' →
  IsCommutingOrderPrimeAut τ t k₁ z → IsOnePartOverDisc b z x w P → (∀ i, Cor (a' i)) → ∃ (k : FinitePadicSubfield l) (E : Type) (_ : AddCommGroup E) (_ : Module ℚ_[l] E) (C : Cy l (Au l) E) (W : _) (U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E))
    (U' : Submodule ℚ_[l] (Fin T'.w → ℚ_[l])) (L' : Submodule (RationalSubfieldOfPadics l) (U' →ₗ[ℚ_[l]] E)), k₁.1 ≤ k.1 ∧ (∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ)) ∧ ExtendsToAllDegrees k₀ C W ∧ IsStableMapLattice b C τ L t ∧ WeightActionCondition b L t k₀ W ∧ CyclicPlaceCondition b L t C z P ∧
    IsStableMapLattice b C τ' L' t' ∧ WeightActionCondition b L' t' k₀ W ∧ DetectsFullImages C τ' L' ∧ (∀ i, IsCorrespondenceStable L' (a' i)) ∧ LatticeMapsAreCorrespondences τ L τ' L' k z
def WeightSecondStatement : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ Ω _ F _ _ _ _ b _ _ k₁ τ T => ∀ (G : Type) [Group G] (π : G →* Au l) (s : G → ConstantPreservingAut₃ Ω F) (k₀ : FinitePadicSubfield l) (d : G) (m N : ℕ) (t x w : F) P (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (g : G →* End ℚ_[l] V)
    (I : Set G), I = {γ | ∃ n, HasFrobeniusDegree₂ k₀ (π γ) n} → Transcendental Ω t → (∀ γ, AutLiesOver b (s γ) (π γ) ∧ (s γ).σ t = t ∧ (∀ γ', (s (γ * γ')).σ = (s γ).σ * (s γ').σ) ∧ Commute (s γ).σ (s d).σ ∧ ∀ v, (g γ v).1 = ms T (s γ) v) →
  π d = 1 → (s d).σ ^ l ^ (m + 1) = 1 → (∀ σ, IsIsometryFixingField k₁ σ → ∃ γ, π γ = σ ∧ s γ = τ σ) → V = (ms T (s (d ^ l ^ m)) - 1).range → finrank ℚ_[l] V ≤ N * (l ^ m * (l - 1)) → IsOnePartOverDisc b (s (d ^ l ^ m)) x w P →
  (∃ γ : Fin N → I, ∀ i j, i ≠ j → ∃ σ ∈ I, ∃ a : Fin N → ℕ, ¬ a i ≡ a j [MOD l ^ (m + 1)] ∧ ∀ e, AutomorphismPlaceCondition (s (d ^ a e * (γ e * σ * (γ e).1⁻¹))) P) →
  (∀ W : Submodule ℚ_[l] V, (∀ γ, ∀ v ∈ W, g γ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧ (∀ f, (∀ γ, Commute f (g γ)) → f ∈ Algebra.adjoin ℚ_[l] {g d}) ∧
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis l Ω F') (t' : F') (r : ℕ) (Ψ : Submodule ℚ_[l] (V →ₗ[ℚ_[l]] Fin r → Fin T'.w → ℚ_[l])), Ac b.j k₁ τ' → Transcendental Ω t' → Ψ ≠ ⊥ →
    (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ ∀ γ, IsIsometryFixingField k₁ (π γ) → s γ = τ (π γ) → ∀ v i, ψ (g γ v) i = ms T' (τ' (π γ)) (ψ v i)) →
    (∀ γ ∈ I, ∃ (s' : ConstantPreservingAut₃ Ω F') (A : Fin r → Fin r → End ℚ_[l] (Fin T'.w → ℚ_[l])), AutLiesOver b s' (π γ) ∧ s'.σ t' = t' ∧ (∀ i j, IsRationalCorrespondence₂ T' (A i j)) ∧ (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ j, ms T' s' (A i j (ψ v j))) ∧
      ∀ y j, (fun i => ms T' s' (A i j y)) ∈ ⨆ ψ ∈ Ψ, ψ.range) → ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ i, ∃ φ, ∃ n ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ v : V, φ (T.b v) = T'.b (n • ψ v i)
def OfL : Prop := (WeightActionLemma → Q7 → WeightFirstStatement) ∧ (N.T1 → N.T2 → WeightFirstStatement → WeightSecondStatement) ∧ (N.V0 → WeightSecondStatement → N.RepresentationAuxiliaryStatement)
end ProPGrothendieck.CurveTowers.L
