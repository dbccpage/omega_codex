import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.Z
open IntermediateField Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
section
variable {p : ℕ} [Fact p.Prime] {K P E P' E' : Type} [Field K] [CharZero K] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Group P'] [TopologicalSpace P'] [Group E'] [TopologicalSpace E'] {r : ℕ}
  (M : Mx (cy p ℚ K) 0 4 P E) (M' : Mx (cy p ℚ K) 0 4 P' E') (ε : ℕ → K)
def PreservesCusps {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (M : Mx χ 0 r P E) : Prop := ∀ e i, ∃ q, e * M.j (M.S.c i (ofAdd 1)) * e⁻¹ = M.j (q * M.S.c i (ofAdd (χ (M.π e) : ℤ_[p])) * q⁻¹)
def IsUnramifiedAwayFrom (N : ℕ) : Prop := N ≠ 0 ∧ ∀ w : Ideal (𝓞 K), w.IsMaximal → (N : 𝓞 K) ∉ w → ∀ g ∈ w.inertia (K ≃ₐ[ℚ] K), ∃ e, M.π e = g ∧ ∀ q, Commute e (M.j q)
variable (p) in
def IsCompatiblePrimitiveRootSystem₅ : Prop := ∀ n, IsPrimitiveRoot (ε n) (p ^ n) ∧ ε (n + 1) ^ p = ε n
def IsMarkedIsomorphic : Prop := ∃ Θ : E ≃ₜ* E', (∀ e, M'.π (Θ e) = M.π e) ∧ ∀ i, ∃ q, Θ (M.j (M.S.c i (ofAdd 1))) = M'.j (q * M'.S.c i (ofAdd 1) * q⁻¹)
variable (k : Type) [Field k] (x : k)
def IsFourPuncturedLineMap {F : Type} [Field F] [Algebra k F] (u : F) (ι : K →+* F) (h : (F ≃ₐ[k⟮u⟯] F) →* E) : Prop := Continuous h ∧ (∀ γ z, ι (M.π (h γ) z) = γ (ι z)) ∧ (Ge k⟮u⟯).map h = M.j.toMonoidHom.range ∧
  h.ker.subgroupOf (Ge k⟮u⟯) = MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : k⟮u⟯, z.1 = cu u (algebraMap k F x) i ∧ W.valuation z < 1} p ∧ ∀ i, ∃ (W : ValuationSubring F) (γ : F ≃ₐ[k⟮u⟯] F) (q : P), IsPlaceTrivialOnConstants k W ∧
    W.valuation (cu u (algebraMap k F x) i) < 1 ∧ (∀ z ∈ W, W.valuation (γ z - z) < 1) ∧ h γ = M.j (q * M.S.c i (ofAdd 1) * q⁻¹) ∧ ∀ n y, y ^ p ^ n = cu u (algebraMap k F x) i → γ y = ι (ε n) * y
def IsFourPuncturedLineGroup : Prop := x ≠ 0 ∧ x ≠ 1 ∧ ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsAlgClosed F) (u : F) (ι : _) (h : _), Transcendental k u ∧ Algebra.IsAlgebraic k⟮u⟯ F ∧ IsFourPuncturedLineMap M ε k x u ι h
end
variable (p : ℕ) [Fact p.Prime]
def ForAllFourCuspExtensions (T : ∀ (K P E : Type) [Field K] [CharZero K] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E], Mx (cy p ℚ K) 0 4 P E → (ℕ → K) → Prop) : Prop :=
  ∀ (K P E : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] M ε, p ≠ 2 → PreservesCusps M → IsCompatiblePrimitiveRootSystem₅ p ε → T K P E M ε
def A0 (T : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω), Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) → ∀ V : ValuationSubring Ω, (V →+* PadicAlgCl p) → ℚ_[p] → Prop) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [IsAlgClosed Ω] S V e x, p ≠ 2 → Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → IsAlmostUnramifiedSectionPreimage p t S → IsPadicPlaceAtPoint t V e x → LocalGaloisElements t V e ⊆ S → T Ω t S V e x
def Z6 : Prop := A0 p fun _ _ _ _ _ _ _ x => x ^ 2 - x + 1 ≠ 0
def IsUnramifiedOrPointAwayFromP {Ω : Type} [Field Ω] [Algebra ℚ Ω] (t : Ω) (S : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω)) : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ p → (∃ V e, ∃ y : ℚ_[l], IsPadicPlaceAtPoint t V e y ∧ LocalGaloisElements t V e ⊆ S) ∨
  ∀ O : ValuationSubring Ω, O.valuation l < 1 → ∀ γ ∈ S, (∀ c ∈ O, IsAlgebraic ℚ c → O.valuation (γ c - c) < 1) → ∀ u ∈ Ge ℚ⟮t⟯, γ * u * γ⁻¹ * u⁻¹ ∈ ThricePuncturedProPKernel p t
def S4 : Prop := A0 p fun Ω _ _ t S V _ x => IsUnramifiedOrPointAwayFromP p t S → (∃ q : ℚ, x = q) ∧ ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, (∀ y ∈ V, γ y ∈ V) → γ ∈ S
def E2 : Prop := ForAllFourCuspExtensions p fun K _ _ _ _ _ _ _ _ M ε => ∀ (P' E' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] (M' : Mx (cy p ℚ K) 0 4 P' E') N (x : ℚ_[p]),
  PreservesCusps M' → IsUnramifiedAwayFrom M N → IsUnramifiedAwayFrom M' N → IsFourPuncturedLineGroup M ε _ x → IsFourPuncturedLineGroup M' ε _ x → IsMarkedIsomorphic M M'
def E3 : Prop := ForAllFourCuspExtensions p fun _ _ _ _ _ _ _ _ _ M ε => ∀ N (x : ℚ_[p]), IsUnramifiedAwayFrom M N → IsFourPuncturedLineGroup M ε _ x → (IsAlgebraic ℚ x → ∃ q : ℚ, x = q ∧ IsFourPuncturedLineGroup M ε _ q) ∧ ∀ q : ℚ, IsFourPuncturedLineGroup M ε _ q → IsAlgebraic ℚ x
def E4 : Prop := ForAllFourCuspExtensions p fun _ _ _ _ _ _ _ _ _ M ε => (∃ q : ℚ, IsFourPuncturedLineGroup M ε _ q) ↔ ∃ N, IsUnramifiedAwayFrom M N ∧ ∀ (l : ℕ) [Fact l.Prime], l ∣ N * p → ∃ x : ℚ_[l], IsFourPuncturedLineGroup M ε _ x
def RationalPointExamples : Prop := p ≠ 2 → ∀ q : ℚ, q ≠ 0 → q ≠ 1 → (¬ ForAllFourCuspExtensions p fun _ _ _ _ _ _ _ _ _ M ε => ¬ IsFourPuncturedLineGroup M ε _ q) ∧ ¬ A0 p fun _ _ _ t S _ _ x => x = q → ¬ IsUnramifiedOrPointAwayFromP p t S
end ProPGrothendieck.FourPuncturedLine.Z
