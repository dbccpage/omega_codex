import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField NumberField ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] [CharZero Ω] [IsAlgClosed Ω] {t : Ω} (X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))) (j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E)
def ArisesFromTower : Prop := ∃ (T : BranchedGaloisCover Ω X.Q) (u : T.KK) (P : _), IsTowerOverFourPuncturedLine X.A.N.S T t u P ∧ (∀ (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) τ κ, T.LiesOverWithActionFixing γ τ κ {u} → ∃ d, X.A.N.π d = j γ ∧ ∀ q, X.A.N.j (κ q) = d * X.A.N.j q * d⁻¹) ∧
  ∃ τ κ, T.LiesOverWithActionFixing id τ κ ∅ ∧ τ u = algebraMap Ω _ t / u ∧ ∀ q, κ q = X.io q
def G5 : Prop := Continuous j ∧ Function.Surjective j ∧ j.ker = ThricePuncturedProPKernel p t ∧ (∀ γ z, (X.M.π (j γ) z).1 = γ z.1) ∧
  ∀ (i : Fin 3) W, IsPlaceTrivialOnConstants ℚ W → W.valuation (cu t 0 i.castSucc) < 1 → ∃ q, j '' {s | ∀ z ∈ W, W.valuation (s z - z) < 1} = Set.range fun a => X.M.j (q * X.M.S.c i a * q⁻¹)
end
def ForallAlgClosedFieldsWithElement (R : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [CharZero Ω] [IsAlgClosed Ω], Ω → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [CharZero Ω] [IsAlgClosed Ω] (t : Ω), p ≠ 2 → Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → R p Ω t
def B0 : Prop := ForallAlgClosedFieldsWithElement fun p _ _ _ _ _ _ t => ∃ X j, ArisesFromTower (p := p) (t := t) X j ∧ G5 X j
def B6 : Prop := ForallAlgClosedFieldsWithElement fun p _ Ω _ _ _ _ t => ∀ X j, ArisesFromTower (p := p) (t := t) X j → G5 X j → ∀ (w : Ideal (𝓞 (algebraicClosure ℚ Ω))) e, w.IsMaximal → (p : 𝓞 _) ∉ w → X.M.π e ∈ w.inertia _ →
  ∃ d n, ∀ q, X.A.N.π d = e * X.M.j n ∧ Commute d (X.A.N.j q) ∧ ∀ n', Commute (e * X.M.j n) (X.M.j n')
def B7 : Prop := ForallAlgClosedFieldsWithElement fun p _ Ω _ _ _ _ t => ∀ X j, ArisesFromTower (p := p) (t := t) X j → ∀ (V : ValuationSubring Ω) (e : V →+* PadicAlgCl p) (m : t ∈ V) (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (u : F),
  (∀ y, e y = 0 ↔ V.valuation y < 1) → e ⟨t, m⟩ ≠ 0 → e ⟨t, m⟩ ≠ 1 → Cv (PadicAlgCl p)⟮u⟯ ∅ → ∃ h, IsFibreQuotientMap X j V e u (algebraMap _ F (e ⟨t, m⟩)) h
def OfH : Prop := (FourPuncturedTowerExistence → LF → A1 → DiagonalPointTowerInclusion → B0) ∧ (InertiaLiftsToCentraliser → InertiaLiftsToGaussPoint → B6) ∧ (LF → TowerReduces → TowerOverMoreConstants → B7)
theorem gm_join (b0 : B0) (b6 : B6) (b7 : B7) : ExistsFunctionFieldModel := by
  intro p _ Ω _ _ t _ hp ht ha
  have : CharZero Ω := algebraRat.charZero Ω
  obtain ⟨X, j, l, g⟩ := b0 p Ω t hp ht ha
  exact ⟨X, j, g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2, b6 p Ω t hp ht ha X j l g, b7 p Ω t hp ht ha X j l⟩
end ProPGrothendieck.FourPuncturedLine.G
