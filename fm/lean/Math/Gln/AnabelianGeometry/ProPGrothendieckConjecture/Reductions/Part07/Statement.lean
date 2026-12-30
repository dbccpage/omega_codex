import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.Statement

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.Z
open IntermediateField Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension ProPGrothendieck.FourPuncturedLine.Z
section
variable {p : ℕ} [Fact p.Prime] {K P E P' E' B : Type} [Field K] [CharZero K] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Group P'] [TopologicalSpace P'] [Group E'] [TopologicalSpace E']
  [Group B] [TopologicalSpace B] {n : ℕ} (M : Mx (cy p ℚ K) 0 (n + 3) P E) (ε : ℕ → K)
def IsUnramifiedOutside₅ (N : ℕ) : Prop := N ≠ 0 ∧ ∀ w : Ideal (𝓞 K), w.IsMaximal → (N : 𝓞 K) ∉ w → ∀ g ∈ w.inertia (K ≃ₐ[ℚ] K), ∃ e, M.π e = g ∧ ∀ q, Commute e (M.j q)
def AreMarkedIsomorphic {χ : B →* ℤ_[p]ˣ} (M : Mx χ 0 n P E) (M' : Mx χ 0 n P' E') : Prop := ∃ Θ : E ≃ₜ* E', (∀ e, M'.π (Θ e) = M.π e) ∧ ∀ i, ∃ q, Θ (M.j (M.S.c i (ofAdd 1))) = M'.j (q * M'.S.c i (ofAdd 1) * q⁻¹)
variable (k : Type) [Field k] (x : Fin (n + 2) → k)
def cv {F : Type} [Field F] [Algebra k F] (u : F) : Fin (n + 3) → F := Fin.snoc (α := fun _ => F) (fun i => u - algebraMap k F (x i)) u⁻¹
def IsPuncturedLineGroupModel {F : Type} [Field F] [Algebra k F] (u : F) (ι : K →+* F) (h : (F ≃ₐ[k⟮u⟯] F) →* E) : Prop := Continuous h ∧ (∀ γ z, ι (M.π (h γ) z) = γ (ι z)) ∧ (Ge k⟮u⟯).map h = M.j.toMonoidHom.range ∧
  h.ker.subgroupOf (Ge k⟮u⟯) = MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : k⟮u⟯, z.1 = cv k x u i ∧ W.valuation z < 1} p ∧ ∀ i, ∃ (W : ValuationSubring F) (γ : F ≃ₐ[k⟮u⟯] F) (q : P), IsPlaceTrivialOnConstants k W ∧
    W.valuation (cv k x u i) < 1 ∧ (∀ z ∈ W, W.valuation (γ z - z) < 1) ∧ h γ = M.j (q * M.S.c i (ofAdd 1) * q⁻¹) ∧ ∀ m y, y ^ p ^ m = cv k x u i → γ y = ι (ε m) * y
def IsPuncturedLineGroup : Prop := Function.Injective x ∧ x 0 = 0 ∧ x 1 = 1 ∧ ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : IsAlgClosed F) (u : F) (ι : _) (h : _), Transcendental k u ∧ Algebra.IsAlgebraic k⟮u⟯ F ∧ IsPuncturedLineGroupModel M ε k x u ι h
def HigherWeightCocyclesVanish (χ : B →* ℤ_[p]ˣ) (D : Set B) : Prop := ∀ m ≥ 2, ∀ c : B → ℤ_[p], Continuous c → (∀ g h, c (g * h) = c g + χ g ^ m * c h) → (∀ g ∈ D, c g = 0) → c = 0
end
variable (p : ℕ) [Fact p.Prime]
def TateTwistClassesInjectAtP : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (ι : K →+* PadicAlgCl p), HigherWeightCocyclesVanish (cy p ℚ K) {g | ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ z, ι (g z) = σ (ι z)}
def ForAllPuncturedLineModels (T : ∀ (n : ℕ) (K P E : Type) [Field K] [CharZero K] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E], Mx (cy p ℚ K) 0 (n + 3) P E → (ℕ → K) → Prop) : Prop :=
  ∀ (n : ℕ) (K P E : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] M ε, p ≠ 2 → PreservesCusps M → IsCompatiblePrimitiveRootSystem₅ p ε → T n K P E M ε
def RegularPrimeCase : Prop := p ≠ 2 → ¬ p ∣ classNumber (CyclotomicField p ℚ) → TateTwistClassesInjectAtP p
def N2 : Prop := ForAllPuncturedLineModels p fun n K _ _ _ _ _ _ _ _ M ε => ∀ (P' E' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] (M' : Mx (cy p ℚ K) 0 (n + 3) P' E') N (x : _ → ℚ_[p]),
  PreservesCusps M' → IsUnramifiedOutside₅ M N → IsUnramifiedOutside₅ M' N → IsPuncturedLineGroup M ε _ x → IsPuncturedLineGroup M' ε _ x → AreMarkedIsomorphic M M'
def N3 : Prop := ForAllPuncturedLineModels p fun _ _ _ _ _ _ _ _ _ _ M ε => ∀ N (x : _ → ℚ_[p]), IsUnramifiedOutside₅ M N → IsPuncturedLineGroup M ε _ x → ((∀ i, IsAlgebraic ℚ (x i)) → ∃ q : _ → ℚ, (∀ i, x i = q i) ∧ IsPuncturedLineGroup M ε _ q) ∧ ∀ q : _ → ℚ, IsPuncturedLineGroup M ε _ q → ∀ i, IsAlgebraic ℚ (x i)
def N4 : Prop := ForAllPuncturedLineModels p fun _ _ _ _ _ _ _ _ _ _ M ε => (∃ q : _ → ℚ, IsPuncturedLineGroup M ε _ q) ↔ ∃ N, IsUnramifiedOutside₅ M N ∧ ∀ (l : ℕ) [Fact l.Prime], l ∣ N * p → ∃ x : _ → ℚ_[l], IsPuncturedLineGroup M ε _ x
def FromFourPointsToAll : Prop := TateTwistClassesInjectAtP p → (E2 p → N2 p) ∧ (E2 p → E3 p → N3 p) ∧ (p % 3 ≠ 1 ∨ E3 p → N4 p)
def PuncturedLineExamples₂ : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K] (ε : ℕ → K) (q : Fin (n + 2) → ℚ), p ≠ 2 → IsCompatiblePrimitiveRootSystem₅ p ε → Function.Injective q → q 0 = 0 → q 1 = 1 →
  ∃ (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (M : Mx (cy p ℚ K) 0 (n + 3) P E), PreservesCusps M ∧ IsPuncturedLineGroup M ε _ q
def M3 : Prop := p = 3 ∨ p = 5 → N4 p
end ProPGrothendieck.GrothendieckReductions.Z
