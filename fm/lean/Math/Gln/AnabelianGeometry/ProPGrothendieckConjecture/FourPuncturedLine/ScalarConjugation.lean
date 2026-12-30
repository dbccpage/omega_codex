import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} (X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))) (j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E)
  (V : ValuationSubring Ω) (e : V →+* PadicAlgCl p) (x : ℚ_[p]) (ν : (PadicAlgCl p ≃+* PadicAlgCl p) →* (algebraicClosure ℚ Ω ≃ₐ[ℚ] algebraicClosure ℚ Ω))
def SmC (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) (g : PadicAlgCl p → PadicAlgCl p) : Prop := ∀ z : V, ∃ h : γ z ∈ V, e ⟨_, h⟩ = g (e z)
def IsRestrictionToAlgebraicNumbers : Prop := Function.Surjective ν ∧ ∀ g, cy p ℚ _ (ν g) = cyclotomicCharacter _ p g ∧ (∀ γ, SmC V e γ g → X.M.π (j γ) = ν g ∧ g (algebraMap _ _ x) = algebraMap _ _ x) ∧
  (g (algebraMap _ _ x) = algebraMap _ _ x → ∃ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, SmC V e γ g) ∧ (IsAlgebraic ℚ x → ∀ γ, (∀ y, γ y ∈ V ↔ y ∈ V) → X.M.π (j γ) = ν g → SmC V e γ g) ∧ ((∀ y, IsAlgebraic ℚ y → g y = y) → ν g = 1) ∧
  ∀ n ζ, IsPrimitiveRoot ζ (p ^ n) → (cyclotomicCharacter _ p g = 1 → g ζ = ζ) ∧ (g (ζ + ζ⁻¹) = ζ + ζ⁻¹ → ∀ z, z ^ p ^ n = 1 → ν g (z + z⁻¹) = z + z⁻¹)
def SmS (S : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω)) (s : (PadicAlgCl p ≃+* PadicAlgCl p) →* X.E) : Prop := (∀ g, X.M.π (s g) = ν g ∧ ∀ γ ∈ S, X.M.π (j γ) = ν g → s g = j γ) ∧
  (∀ W ∈ nhds (1 : X.E), ∃ c : Finset (PadicAlgCl p), ∀ g, (∀ y ∈ c, g y = y) → s g ∈ W) ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ (O : ValuationSubring (PadicAlgCl p)) g, (N : PadicAlgCl p)⁻¹ ∈ O →
    (∀ y ∈ O, IsAlgebraic ℚ y → O.valuation (g y - y) < 1) → ∃ δ, X.A.N.π δ = s g ∧ ∀ q, Commute δ (X.A.N.j q)
end
def SmI : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [IsAlgClosed Ω] X j V e x, Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → ArisesFromFunctionField (p := p) (t := t) X j → IsPadicPlaceAtPoint t V e x →
  ∃ ν, IsRestrictionToAlgebraicNumbers X j V e x ν ∧ ∀ S, IsAlmostUnramifiedSectionPreimage p t S → ∃ s, SmS X j ν S s
theorem numberField_closure_pair {P : Type} [Field P] [CharZero P] {a b : P} (h : IsAlgebraic ℚ a) (h' : IsAlgebraic ℚ b) : NumberField (Subfield.closure {a, b}) := by
  have : FiniteDimensional ℚ (adjoin ℚ {a, b}) := finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [h.isIntegral, h'.isIntegral])
  have : NumberField (adjoin ℚ {a, b}).toSubfield := (.of_module_finite ℚ _ : NumberField (adjoin ℚ {a, b}))
  let f := Subfield.inclusion (Subfield.closure_le.2 (subset_adjoin ℚ {a, b}) : Subfield.closure {a, b} ≤ (adjoin ℚ {a, b}).toSubfield)
  exact { to_finiteDimensional := .of_injective f.toRatAlgHom.toLinearMap f.injective }
section
open Module
variable {l : ℕ} [Fact l.Prime] {w : ℕ} {E : Subfield ℂ_[l]} {a : E →ₙ+* End ℚ_[l] (Fin w → ℚ_[l])} {B B' : End ℚ_[l] (Fin w → ℚ_[l])} {C C' : End ℂ_[l] (A.pl a)}
theorem pn_right_unique (h : A.ActsOnPlaneAs a B C) (h' : A.ActsOnPlaneAs a B C') : C = C' := LinearMap.ext fun v => Subtype.ext ((h v).trans (h' v).symm)
theorem scalarConjugation_mul (h : A.ActsOnPlaneAs a B C) (h' : A.ActsOnPlaneAs a B' C') : A.ActsOnPlaneAs a (B * B') (C * C') := fun v => by
  rw [End.mul_apply, h, h', LinearMap.baseChange_mul, End.mul_apply]
theorem scalarConjugation_one : A.ActsOnPlaneAs a (a 1) 1 := fun v => ((End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 v.2 1)).trans (one_smul _ _)).symm
theorem exists_monoidHom_pn {G : Type} [Monoid G] (ρ : G → End ℚ_[l] (Fin w → ℚ_[l])) (h1 : ρ 1 = a 1) (hm : ∀ g g', ρ (g * g') = ρ g * ρ g') (hc : ∀ g e, Commute (ρ g) (a e)) :
    ∃ r : G →* End ℂ_[l] (A.pl a), ∀ g, A.ActsOnPlaneAs a (ρ g) (r g) := by
  have : ∀ g, ∃ C, A.ActsOnPlaneAs a (ρ g) C := fun g => ⟨((ρ g).baseChange ℂ_[l]).restrict fun v m => (Submodule.mem_iInf _).2 fun e => End.mem_eigenspace_iff.2 (by
    rw [← End.mul_apply, ← LinearMap.baseChange_mul, ← (hc g e).eq, LinearMap.baseChange_mul, End.mul_apply, End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 m e), map_smul]), fun _ => rfl⟩
  choose r h using this
  exact ⟨⟨⟨r, pn_right_unique (h 1) (h1 ▸ scalarConjugation_one)⟩, fun g g' => pn_right_unique (h _) (hm g g' ▸ scalarConjugation_mul (h g) (h g'))⟩, h⟩
theorem scalar_and_commute_sq_of_smul_conj {H H' : Type} [AddCommGroup H] [Module ℂ_[l] H] [AddCommGroup H'] [Module ℂ_[l] H'] (φ : H ≃ₗ[ℂ_[l]] H') {T T' : End ℂ_[l] H} {c c' : ℂ_[l]ˣ} :
    (∀ z : ℂ_[l], c • φ.conj T = z • 1 → T = (c⁻¹ • z) • 1) ∧ (Commute ((c • φ.conj T) ^ 2) ((c' • φ.conj T') ^ 2) → Commute (T ^ 2) (T' ^ 2)) := by
  refine ⟨fun z h => (φ.conjAlgEquiv ℂ_[l]).injective ?_, fun h => (φ.conjAlgEquiv ℂ_[l]).injective ?_⟩
  · rw [map_smul, map_one, smul_assoc, ← h, inv_smul_smul]; rfl
  · rw [smul_pow, smul_pow, Commute.smul_left_iff, Commute.smul_right_iff] at h
    rw [map_mul, map_mul, map_pow, map_pow]
    exact h
end
end ProPGrothendieck.FourPuncturedLine
