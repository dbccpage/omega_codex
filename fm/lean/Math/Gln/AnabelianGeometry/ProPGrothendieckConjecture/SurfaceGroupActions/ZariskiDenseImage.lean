import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CyclotomicSecondHomology

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower
section
variable (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
  (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {g : ℕ} (a b : Fin g → Q)
def HasZariskiDenseSymplecticImage : Prop := ∃ l : Fin g ⊕ Fin g → Q →* Multiplicative ℤ_[p], (∀ k, Continuous (l k) ∧ ∀ i, (l k (Sum.elim a b i)).toAdd = if i = k then 1 else 0) ∧
  ∀ f : MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) ℚ_[p],
    (∀ (e : E) (c : Q → Q), π e ∈ Ge F → (∀ x, j (c x) = e * j x * e⁻¹) → f.eval (fun x => ((l x.2 (c (Sum.elim a b x.1))).toAdd : ℚ_[p])) = 0) →
    ∀ A ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], f.eval (fun x => A x.1 x.2) = 0
end
def AXd (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (T : ℕ → Cardinal → (_ _ _ _ : Prop) → Prop) : Prop :=
  ∀ (Ω Q E : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) (R : Subalgebra K Ω)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g : ℕ) (a b : Fin g → Q) (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)),
    F = IntermediateField.adjoin K A → R = Algebra.adjoin K A → IsProPSurfaceGroup p a b → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π →
    Function.Surjective π → π.ker = j.range →
    (∀ m : Ideal (integralClosure R Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure R Ω, z.1 = s y → z - y ∈ m) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) →
    T g (Algebra.trdeg K F) (ActsCyclotomicallyOnSecondHomology p j π a b) (HasZariskiDenseSymplecticImage p j π a b) (HasOpenSymplecticImage₃ p j π a b) (IsCompleteCurveGroup₂ p π)
def ZariskiDenseImageCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → AXd p K fun _ _ h z s c => h → (z ↔ s) ∧ (z → c)
def ZariskiDenseImageMembers : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ AXd p ℚ_[p] fun g t h z _ _ => g = r → t = d → h → ¬ z
end ProPGrothendieck.SurfaceActionLimitTower
