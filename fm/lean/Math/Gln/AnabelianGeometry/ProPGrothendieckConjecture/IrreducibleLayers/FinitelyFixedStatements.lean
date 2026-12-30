import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CharacteristicLayerStatements

noncomputable section
namespace ProPGrothendieck.IR
def FiniteFixerKeepsOuterAction (p : ℕ) [Fact p.Prime] {Q E k Ω : Type} [Group Q] [TopologicalSpace Q] [Group E] [Field k] [Field Ω] [Algebra k Ω] {F : IntermediateField k Ω} (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {g : ℕ} (a b : Fin g → Q) : Prop :=
  ∃ S : Finset Ω, ∀ (s : Ω ≃+* Ω) (σ : k ≃+* k), (∀ z ∈ S, s z = z) → (∀ z, s (algebraMap k Ω z) = algebraMap k Ω (σ z)) → ∃ c : MulAut Q, Continuous c ∧ (∀ l l' : Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' →
    om p (c ∘ a) (c ∘ b) l l' = (cyclotomicCharacter Ω p s : ℤ_[p]ˣ) * om p a b l l') ∧ ∀ e, ∃ e', (∀ z, π e' (s z) = s (π e z)) ∧ ∀ y y', j y' = e * j y * e⁻¹ → j (c y') = e' * j (c y) * e'⁻¹
def ForallAlgClosedBaseSetting (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (T : ℕ → Cardinal → (_ _ _ _ : Prop) → Prop) : Prop := MarkedSurfaceGroups.ForallProfiniteExtension k fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T g (Algebra.trdeg k F) (FiniteFixerKeepsOuterAction p j π a b) (G1 p {c | ∃ e, ∀ y, j (c y) = e * j y * e⁻¹}) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π) ((j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0)
def FinitelyFixedComplexBases : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → Cardinal.mk k ≤ Cardinal.continuum → ForallAlgClosedBaseSetting p k fun _ _ r s c i => r ∧ s ↔ c ∧ i
def FinitelyFixedExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ ForallAlgClosedBaseSetting p ℂ fun g t u s _ _ => g = r → t = d → u → ¬ s
def SubPadicSubfieldExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k], Cardinal.mk k ≤ Cardinal.continuum → ∃ K : Subfield k, Algebra.IsAlgebraic K k ∧ IsSubPadic p K
def AlgClosedBaseCase : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k], p ≠ 2 → Cardinal.mk k ≤ Cardinal.continuum → ForallAlgClosedBaseSetting p k fun _ _ r _ c _ => c → r
def OfC : Prop := (SubPadicSubfieldExists → AlgClosedBaseCase) ∧ (SubPadicSubfieldExists → AlgClosedBaseCase → ArithmeticActionOneLayer → FinitelyFixedComplexBases) ∧ (IrreducibleLayersCriterion → IrreducibleLayersExample → FinitelyFixedComplexBases → FinitelyFixedExample)
end ProPGrothendieck.IR
