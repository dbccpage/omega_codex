import Gln.AnabelianGeometry.Foundations.TraceFormula.Regulators.TraceFormulaStatement

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open Classical

def BsD {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : FrobeniusTraceFormulaData R A) (q : R) (g : Polynomial R) {k : ℕ} (v : Fin k → A) : Prop :=
  IsUnit (Polynomial.aeval (D.y : A) g) ∧
  (∀ x, ∃ (e : ℕ) (P : Fin k → Polynomial R) (a : A), Polynomial.aeval (D.y : A) g ^ e * x = ∑ l, Polynomial.aeval (D.y : A) (P l) * v l + q • a) ∧
  ∀ (P : Fin k → Polynomial R) a, ∑ l, Polynomial.aeval (D.y : A) (P l) * v l = q • a → ∀ l, Polynomial.C q ∣ P l

def FiltrationOfLocalizedBasis : Prop := ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (D : FrobeniusTraceFormulaData R A), ∀ (π : R) (k : ℕ) (v : Fin k → A) (g : Polynomial R),
  (2 ≤ D.Q ∧ D.φ D.y = (D.y : A) ^ D.Q ∧ (∀ a c, D.ψ (D.φ c * a) = c * D.ψ a) ∧ ∀ i < D.Q, D.ψ ((D.y : A) ^ i) = if i = 0 then 1 else 0) →
  g.Monic → 1 ≤ g.natDegree → Polynomial.C π ∣ g ^ D.Q - Polynomial.expand R D.Q g →
  (∀ r ≥ 1, ∃ g₁ u₁ : Polynomial R, u₁.Monic ∧ Polynomial.X ^ (D.Q ^ r - 1) - 1 = g₁ * u₁ ∧ g₁ ∣ g ∧ IsCoprime u₁ g) →
  (∀ n, BsD D (π ^ n) g v) → ∃ (k' : ℕ → ℕ) (e' : ∀ d, Fin (k' d) → A), ∀ n, ({ D with k := k', e := e' } : FrobeniusTraceFormulaData R A).IsContractingFiltration (π ^ n)

def MdB : Prop := ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (D : FrobeniusTraceFormulaData R A), ∀ (q : R) (r k : ℕ) (v : Fin k → A) (g g₁ : Polynomial R) (Cs : Finset R) (ev : Cs × Fin k → (A →ₐ[R] R))
  (σ : Equiv.Perm (Cs × Fin k)), BsD D q g v → Polynomial.X ^ (D.Q ^ r - 1) - 1 = g₁ * ∏ c ∈ Cs, (Polynomial.X - Polynomial.C c) → g₁ ∣ g →
  (∀ c ∈ Cs, ∀ c' ∈ Cs, c ≠ c' → IsUnit (c - c')) → (∀ x, ev x D.y = (x.1 : R)) → (∀ c, IsUnit (Matrix.of fun i l => ev (c, i) (v l)).det) →
  (∀ a x, ev x ((D.φ ^ r) a) = ev (σ x) a) → D.IsFixedPointSum q r fun f => ∑ x ∈ Finset.univ.filter (fun x => σ x = x), ev x f

def Ind : Prop := ∀ (G F : Type) [Group G] [Field F] (Z : Subgroup G) (n m : ℕ) (c : Fin n → G) (W : Z →* Matrix (Fin m) (Fin m) F),
  (∀ g, ∃! i, (c i)⁻¹ * g ∈ Z) → ∃ V : G →* Matrix (Fin n × Fin m) (Fin n × Fin m) F,
    ∀ g i j s t, V g (i, s) (j, t) = if h : (c i)⁻¹ * g * c j ∈ Z then W ⟨_, h⟩ s t else 0

def Exd : Prop := ∀ (F I : Type) [Field F] [IsAlgClosed F] [Fintype I] [DecidableEq I] (n : ℕ), ∃ (m : ℕ)
  (Λ : Matrix I I F →* Matrix (Fin m) (Fin m) F) (P : Fin m → Fin m → MvPolynomial (I × I) ℤ),
  ∀ M, (∀ i j, Λ M i j = MvPolynomial.aeval (fun x => M x.1 x.2) (P i j)) ∧
    (Λ M).charpoly.roots = (M.charpoly.roots.powersetCard n).map Multiset.prod

def Spl : Prop := ∀ (O J : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Fintype J] (T : Submodule O (J → O)),
  (∀ o : J → O, (∃ j, IsUnit (o j)) → ∃ f ∈ T, ∑ j, o j * f j ≠ 0) → ∀ l : J → O, ∃ ν, ν ≠ 0 ∧ ν • l ∈ T



end TowerRegulators
end G
end PadicSections
