import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.OpenSubgroupsSurfaceGroups

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
def isUniversalCharacterWithDualCocycles {p : ℕ} [Fact p.Prime] {V σ : Type} [Group V] [TopologicalSpace V] [DecidableEq σ] (z : σ → V) (ch : V →* PS p σ) (c : σ → V → PS p σ) : Prop := (∀ i, ch (z i) = 1 + X i) ∧
  (∀ I, (Continuous fun v => ch v I) ∧ ∀ v, ‖ch v I‖ ≤ 1 ∧ ch v 0 = 1) ∧ ∀ i, (∀ x y, c i (x * y) = c i x + ch x * c i y) ∧
    (∀ I, (Continuous fun v => c i v I) ∧ ∀ v, ‖c i v I‖ ≤ 1) ∧ ∀ k, c i (z k) = if k = i then 1 else 0
def forallGeneratedTopologicalGroups (T : ∀ (p : ℕ) [Fact p.Prime] (V σ : Type) [Group V] [TopologicalSpace V] [Fintype σ] [DecidableEq σ], (σ → V) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (V σ : Type)
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [Fintype σ] [DecidableEq σ] [Nontrivial σ] (z : σ → V), ProP p V → IsFreeProPOn₄ p z → T p V σ z
def familiesFromGeneratorsStatement : Prop := forallGeneratedTopologicalGroups fun p _ V I _ _ _ _ z => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (α : I → Matrix n n (PS p σ)),
  (∀ i k l J, ‖α i k l J‖ ≤ 1 ∧ (α i - 1) k l 0 = 0) → ∃ ρ : V →* Matrix n n (PS p σ), M.F1 ρ ∧ ρ ∘ z = α
open Classical in
def mIN : Prop := ForAllFreeProPFrames fun p _ X => ∀ (T : X.F →ₗ[ℂ_[p]] X.F) (V : Subgroup X.Q), IsOpen (V : Set X.Q) → FiniteImageFamilyCondition p T → M.IsInnerOnFamilies fun (f : V → ℂ_[p]) v => T (fun q => if h : q ∈ V then f ⟨q, h⟩ else 0) v
def mUC : Prop := forallGeneratedTopologicalGroups fun p _ _ _ _ _ _ _ z => ∃ ch c, isUniversalCharacterWithDualCocycles (p := p) z ch c
def scalarModuloCoboundariesStatement : Prop := forallGeneratedTopologicalGroups fun p _ V σ _ _ _ _ z => ∀ ch c (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]), isUniversalCharacterWithDualCocycles z ch c → M.IsInnerOnFamilies T → M.cf T ch = 0 ∧ ∃ (s : PS p σ) (β : σ → PS p σ),
  ∀ i v, M.cf T (c i) v = s * c i v + (ch v - 1) * β i
def scalarAdditiveStatement : Prop := forallGeneratedTopologicalGroups fun p _ V σ _ _ _ _ z => ∀ ch c (T : (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p]) (s : PS p σ) (β : σ → PS p σ), isUniversalCharacterWithDualCocycles z ch c → M.IsInnerOnFamilies T → M.cf T ch = 0 →
  (∀ i I J v, T (fun y => c i y I * ch y J) v = T (c i · I) v * ch v J) → (∀ i v, M.cf T (c i) v = s * c i v + (ch v - 1) * β i) →
  ∀ (m : ℕ) (l : V →₀ ℂ_[p]), (∀ I : σ →₀ ℕ, I.degree ≤ m → (l.sum fun y x => x * ch y I) = s I) →
    ∀ I J : σ →₀ ℕ, I.degree + J.degree ≤ m → (l.sum fun y x => x * (ch y I * ch y J)) = s I * (1 : PS p σ) J + (1 : PS p σ) I * s J
def jetsSpannedByCoeffsStatement : Prop := forallGeneratedTopologicalGroups fun p _ V σ _ _ _ _ z => ∀ ch c m, isUniversalCharacterWithDualCocycles z ch c → (∀ s : PS p σ, ∃ l : V →₀ ℂ_[p], ∀ I : σ →₀ ℕ, I.degree ≤ m → (l.sum fun y x => x * ch y I) = s I) ∧
  (∀ I : σ →₀ ℕ, I.degree < m → M.IsPolynomialOfDegreeLt m (ch · I) ∧ ∀ i, I.degree + 1 < m → M.IsPolynomialOfDegreeLt m (c i · I)) ∧ ∀ f, M.IsPolynomialOfDegreeLt m f → (M.IsPolynomialInHoms f → f ∈ Submodule.span ℂ_[p] {φ | ∃ I : σ →₀ ℕ, I.degree < m ∧ φ = fun v => ch v I}) ∧
    ((∀ y, M.IsPolynomialInHoms fun v => f (v * y) - f v) → (fun v => f v - f 1) ∈ Submodule.span ℂ_[p] {φ | ∃ (i : σ) (I : σ →₀ ℕ), I.degree ≤ m ∧ φ = fun v => c i v I})
theorem isFreeProPOn_open_subgroup {p : ℕ} [Fact p.Prime] (Y : Fr p) (V : Subgroup Y.Q) (o : IsOpen (V : Set Y.Q)) : ProP p V ∧ ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (z : Fin n → V), IsFreeProPOn₄ p z := by
  have h : OpenImageReduction.IsProSigmaWithOddPrime p {p} Y.Q := ⟨Y.odd, rfl, fun U _ u v => let ⟨_, e⟩ := Y.pro U.toSubgroup U.isOpen U.isNormal'
    (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))⟩
  have := OpenImageReduction.compactSpace_open_subgroup o
  refine ⟨fun N a b => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (have := N.quotient_finite_of_isOpen a; Subgroup.index_ne_zero_of_finite)
    ((OpenImageReduction.sf p _ _ h V o).1.2.2 ⟨⟨N, a⟩, b⟩ _)⟩, ?_⟩
  let e := Fintype.equivFin Y.I
  obtain ⟨a, s, t⟩ := (OpenImageReduction.sf p _ _ h V o).2 _ (Y.z ∘ e.symm) ⟨Fintype.one_lt_card, fun G _ _ c α => by
    simpa only [← Function.comp_assoc, Equiv.comp_symm_eq] using Y.fr G (.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (c _))) (α ∘ e)⟩
  exact ⟨_, Fin.nontrivial_iff_two_le.2 s, a, fun G _ _ g => t G fun q u v => let ⟨_, e⟩ := g.exists_card_eq
    (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
