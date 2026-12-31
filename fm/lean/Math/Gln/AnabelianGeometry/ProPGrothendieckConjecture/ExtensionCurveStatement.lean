import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
def ForallGaloisExtensionWithCurve (T : ∀ (K : Type) [Field K], Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) C [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E),
    p ≠ 2 → Cv L C → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → j.range.Normal →
    Continuous φ → j.range ⊔ φ.range = ⊤ → j.range.comap φ = Ge L → IsOpen (φ.range : Set E) → (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) →
    T K (IsSubPadic p K ∧ ∀ (s : Ω ≃ₐ[L] Ω) (c : Q → Q), (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) →
      ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
        om p (c ∘ a) (c ∘ b) l m = (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) * om p a b l m) →
    ∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ i : (Ω ≃ₐ[M] Ω) →* E, Function.Surjective i ∧ j.range.comap i = Ge M ∧
      i.ker = (MaxProPUnramifiedKernel M ∅ p).map (Ge M).subtype ∧ ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[M] Ω), (∀ x, t x = s x) → i t = φ s
def SubPadicExtensionIsCurveGroup : Prop := ForallGaloisExtensionWithCurve fun _ _ c => c
end ProPGrothendieck
