import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteFibre

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
  (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {g : ℕ} (a b : Fin g → Q)
def ActsCyclotomicallyOnSecondHomology : Prop := ∀ (e : E) (c : Q → Q), (∀ x, j (c x) = e * j x * e⁻¹) → ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
  om p (c ∘ a) (c ∘ b) l m = (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) * om p a b l m
def HasOpenSymplecticImage₃ : Prop := ∃ N : ℕ, ∀ u v : Fin g → Q,
  (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = om p a b l m) →
  (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (u i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (v i / b i)).toAdd) →
  ∃ (e : E) (c : Q → Q), π e ∈ Ge F ∧ (∀ x, j (c x) = e * j x * e⁻¹) ∧
    ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (c (a i)) = l (u i) ∧ l (c (b i)) = l (v i)
end
def AXl (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (T : ℕ → Cardinal → (_ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π →
    Function.Surjective π → π.ker = j.range →
    (∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    T g (Algebra.trdeg K F) (∃ m : Ideal (integralClosure R Ω), m.IsMaximal ∧ HasPotentiallyCompleteFibre p j π m) (ActsCyclotomicallyOnSecondHomology p j π a b) (HasOpenSymplecticImage₃ p j π a b) (IsCompleteCurveGroup₂ p π)
def OneFibreOrOpenImageCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → AXl p K fun _ _ o h s c => o ∨ h ∧ s → c
def CyclotomicSecondHomologyMembers : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → IsSubPadic p ℚ_[p] ∧ ¬ AXl p ℚ_[p] fun g t o h s _ => g = r → t = d → o → h → ¬ s
end ProPGrothendieck.SurfaceActionLimitTower
