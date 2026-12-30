import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
section PTSp
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r} {S' : Sv P r'}
def PT_ev (W : DoubleSeries S S') (x : W.K) (j : Fin (r + 1)) (z : ℂ_[l]) : S'.K := S'.C.of fun j' n => S.C.ev (W.C.co x j' n) j z
variable {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
def SpansIdealAtPoint {m m' : ℕ} (X' : ModelInDiscsAtInfinity M' τ' S'.C) (g : Fin m' → F') (v : Fin (m + 1) → Fin m' → Ω) (u : S'.K) : Prop :=
  (∀ i, ∑ q, v i q • g q ≠ 0) ∧ Submodule.span S'.C.A (Set.range fun i => X'.ex (∑ q, v i q • g q)) = Submodule.span S'.C.A {u}
end PTSp
def ProductPowerQuotientClasses : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (n : ℕ) (T : Fin n → Tm E S S') (α w : Fin n → W.K),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) → ∃ (M₀ : ℕ) (a₀ : W.K), 0 < M₀ ∧ IsUnit a₀ ∧ (∀ j' n', W.C.co a₀ j' n' ∈ S.C.A) ∧
    ∀ j z z', ‖b.j z‖ < 1 → ‖b.j z'‖ < 1 → S'.C.toCe.cl (PT_ev W ((∏ i, α i) ^ M₀ * Ring.inverse a₀) j (b.j z)) - S'.C.toCe.cl (PT_ev W ((∏ i, α i) ^ M₀ * Ring.inverse a₀) j (b.j z')) -
      (M₀ : ℤ) • ∑ i, ((T i).ep j (b.j z) - (T i).ep j (b.j z')) ∈ S'.C.toCe.G ρ
def IdealSpannedByLinearSystem : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (n : ℕ) (T : Fin n → Tm E S S') (α w : Fin n → W.K),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) → ∀ (M₀ : ℕ) (a₀ : W.K), 0 < M₀ → IsUnit a₀ → (∀ j' n', W.C.co a₀ j' n' ∈ S.C.A) → ∃ (m m' : ℕ) (c : Fin (m + 1) → Fin m' → F) (g : Fin m' → F') (Z : Set Ω), Z.Finite ∧ (∀ j z, z ∉ Z → ‖b.j z‖ < 1 → ∃ v : Fin (m + 1) → Fin m' → Ω, (∀ i q, Val (X.Q j z) (c i q) (v i q)) ∧ SpansIdealAtPoint X' g v (PT_ev W ((∏ i, α i) ^ M₀ * Ring.inverse a₀) j (b.j z)))
def BaseDivisorDifferencesInDiscs : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (n : ℕ) (T : Fin n → Tm E S S') (α w : Fin n → W.K),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) → ∀ (M₀ : ℕ) (a₀ : W.K), 0 < M₀ → IsUnit a₀ → (∀ j' n', W.C.co a₀ j' n' ∈ S.C.A) → ∀ (m m' : ℕ) (c : Fin (m + 1) → Fin m' → F) (g : Fin m' → F') (Z : Set Ω), Z.Finite → (∀ j z, z ∉ Z → ‖b.j z‖ < 1 → ∃ v : Fin (m + 1) → Fin m' → Ω, (∀ i q, Val (X.Q j z) (c i q) (v i q)) ∧ SpansIdealAtPoint X' g v (PT_ev W ((∏ i, α i) ^ M₀ * Ring.inverse a₀) j (b.j z))) → ∀ j, ∃ D : Ω → HDiv Ω F', (∀ z ∉ Z, ∀ z' ∉ Z, ‖b.j z‖ < 1 → ‖b.j z'‖ < 1 → IsBaseDivisor c g (X.Q j z) (D z) ∧ (QuotientAddGroup.mk (D z - D z') : Pic Ω F') ∈ M'.SameDiscClasses)
def BaseDivisorDifferenceImage : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ)
    (E : El P b a ε) (S : Sv P r) (S' : Sv P r') (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') τ' (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S') (n : ℕ) (T : Fin n → Tm E S S') (α w : Fin n → W.K),
  (∀ i, (T i).ComparesIdealsNearOne W (α i) (w i)) → (∀ γ, S.C.h (∑ i, W.la (w i) γ) = 0) → ∀ (M₀ : ℕ) (a₀ : W.K), 0 < M₀ → IsUnit a₀ → (∀ j' n', W.C.co a₀ j' n' ∈ S.C.A) → ∀ (m m' : ℕ) (c : Fin (m + 1) → Fin m' → F) (g : Fin m' → F') (Z : Set Ω), Z.Finite → (∀ j z, z ∉ Z → ‖b.j z‖ < 1 → ∃ v : Fin (m + 1) → Fin m' → Ω, (∀ i q, Val (X.Q j z) (c i q) (v i q)) ∧ SpansIdealAtPoint X' g v (PT_ev W ((∏ i, α i) ^ M₀ * Ring.inverse a₀) j (b.j z))) → ∀ j (D : Ω → HDiv Ω F'), (∀ z ∉ Z, ∀ z' ∉ Z, ‖b.j z‖ < 1 → ‖b.j z'‖ < 1 → IsBaseDivisor c g (X.Q j z) (D z) ∧ (QuotientAddGroup.mk (D z - D z') : Pic Ω F') ∈ M'.SameDiscClasses) → ∀ z ∉ Z, ∀ z' ∉ Z, ‖b.j z‖ < 1 → ‖b.j z'‖ < 1 → ∀ h,
    X'.io ⟨QuotientAddGroup.mk (D z - D z'), h⟩ - (S'.C.toCe.cl (PT_ev W ((∏ i, α i) ^ M₀ * Ring.inverse a₀) j (b.j z)) - S'.C.toCe.cl (PT_ev W ((∏ i, α i) ^ M₀ * Ring.inverse a₀) j (b.j z'))) ∈ S'.C.toCe.G ρ
theorem PT_of (h1 : ProductPowerQuotientClasses) (h2 : IdealSpannedByLinearSystem) (h3 : BaseDivisorDifferencesInDiscs) (h4 : BaseDivisorDifferenceImage) : Patching₃ := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X F' _ _ M' τ' X' W n T α w hA hH
  obtain ⟨M₀, a₀, hM, ha, hac, hcl⟩ := h1 l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' W n T α w hA hH
  obtain ⟨m, m', c, g, Z, hZ, hS⟩ := h2 l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' W n T α w hA hH M₀ a₀ hM ha hac
  refine ⟨m, m', c, g, (M₀ : ℤ), by exact_mod_cast hM.ne', Z, hZ, fun j => ?_⟩
  obtain ⟨D, hD⟩ := h3 l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' W n T α w hA hH M₀ a₀ hM ha hac m m' c g Z hZ hS j
  refine ⟨D, fun z hz z' hz' h1z h1z' => ⟨(hD z hz z' hz' h1z h1z').1, (hD z hz z' hz' h1z h1z').2, ?_⟩⟩
  have e4 := h4 l f r r' k ρ R Ω κ P b a ε E S S' F M τ X F' M' τ' X' W n T α w hA hH M₀ a₀ hM ha hac m m' c g Z hZ hS j D hD z hz z' hz' h1z h1z'
    (hD z hz z' hz' h1z h1z').2
  have e := add_mem e4 (hcl j z z' h1z h1z')
  convert e using 1
  abel
end PadicSections.G.LocalCurveModels
