import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupStatement

noncomputable section
namespace ProPGrothendieck
def VarietyExtensionTheorem (S : ∀ (p : ℕ) [Fact p.Prime] (K Q E : Type) [Field K] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E], (Q →* E) → (E → ℤ_[p]) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω]
    (A : Finset Ω) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (j : Q →* E) (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)) (φ : (Ω ≃ₐ[L] Ω) →* E),
    p ≠ 2 → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → π.ker = j.range →
    L = IntermediateField.adjoin K A → algebraicClosure K L = ⊥ → Continuous φ → IsOpen (φ.range : Set E) → (∀ s c, (π (φ s) c : Ω) = s c) →
    (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    S p K Q E j (fun g => (cyclotomicCharacter _ p (π g).toRingEquiv : ℤ_[p]ˣ)) →
    ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra K Ω') (_ : IsAlgClosed Ω') (M : IntermediateField K Ω') (D : _) (i : (Ω' ≃ₐ[M] Ω') →* E)
      (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω), Cv M D ∧ Continuous i ∧ Function.Surjective i ∧ i.ker = (MaxProPUnramifiedKernel M D p).map (Ge M).subtype ∧
      (∀ (t : Ω' ≃ₐ[M] Ω') (x y : algebraicClosure K Ω'), (y : Ω') = t x → e y = π (i t) (e x)) ∧
      ∃! f : M →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : M, θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → i t = φ s
def SurfaceExtensionSubPadic : Prop := VarietyExtensionTheorem fun p _ K Q E _ _ _ _ _ j χ => IsSubPadic p K ∧ ∃ (g : ℕ) (a b : Fin g → Q), IsProPSurfaceGroup p a b ∧ ∀ (s : E) (c : Q → Q), (∀ x, j (c x) = s * j x * s⁻¹) →
  ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (c ∘ a) (c ∘ b) l m = χ s * om p a b l m
def FreeSubPadicVarietyExtension : Prop := VarietyExtensionTheorem fun p _ K Q E _ _ _ _ _ j χ => IsSubPadic p K ∧ ∃ (r : ℕ) (a : Fin r → Q), IsFreeProPOn₃ p a ∧ ∀ N : OpenSubgroup Q, ∃ (O : Subgroup Q) (w : ℕ) (U : OpenSubgroup E),
  O ≤ N ∧ IsOpen (O : Set Q) ∧ (O.map j).Normal ∧ O.index * (r - 1) + 1 ≤ 2 * w ∧ ∀ s ∈ U, ∀ c : Q → Q, (∀ x, j (c x) = s * j x * s⁻¹) →
    ActsOnExteriorPowerBy p O (O.index * (r - 1) + 1) c (χ s ^ w)
def ExtensionFinitelyGeneratedField : Prop := VarietyExtensionTheorem fun p _ K Q _ _ _ _ _ _ _ _ => (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧
  ((∃ (g : ℕ) (a b : Fin g → Q), IsProPSurfaceGroup p a b) ∨ ∃ (r : ℕ) (a : Fin r → Q), IsFreeProPOn₃ p a)
end ProPGrothendieck
