import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.ThetaParity

noncomputable section

open Classical

namespace PadicSections.G.JacobianAssembly

open PadicSections.G.ThetaVarieties PadicSections.G.JacobianThetaData PadicSections.G.JacobianGoodData

def JacobianConstructionPremises : Prop :=
  C0 ∧ CurveWithFormSecondClause ∧ PlaceDivisorTowerClause ∧ PlaceDivisorSecondStatement ∧ PlaceDivisorThirdStatement ∧ GenericValuesStatement ∧ Fr ∧ GaloisActionFirstClause ∧ J0 ∧ J2 ∧ J4 ∧ GaloisActionSecondClause ∧ CurveWithFormSecondStatement ∧ J5 ∧ PlaceDivisorTwelfthStatement ∧ J6 ∧ J6c ∧ CurveWithFormFifthStatement ∧ J8 ∧
    J8L ∧ J7a ∧ J7b ∧ J9 ∧ JacobianTenthClause ∧ PlaceDivisorFourteenthStatement ∧ JacobianTwelfthClause ∧ JacobianThirteenthClause

def S4 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ σ : Ω ≃ₐ[K] Ω, (∀ y ∈ (mkT D).Λ, σ • y ∈ (mkT D).Λ) ∧ (∀ X, (mkT D).fl (σ • X) = ((mkT D).fl X).map σ.toAlgHom) ∧
    ∃ Q : (mkT D).M → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ X, (mkT D).ϑ (σ • X) = Q X * σ ((mkT D).ϑ X)

def S5 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    (∀ X, ((mkT D).fl X).FG) ∧ (∀ X, Algebra.trdeg K ((mkT D).fl X) ≤ C.g) ∧ (∀ y ∈ (mkT D).Λ, (mkT D).fl y = ⊥) ∧
    (∀ X Y, (mkT D).fl (X - Y) ≤ (mkT D).fl X ⊔ (mkT D).fl Y) ∧
    (∀ X (σ : Ω ≃ₐ[K] Ω), (∀ a ∈ (mkT D).fl X, σ a = a) → σ • X - X ∈ (mkT D).Λ) ∧
    (∀ X (σ : Ω ≃ₐ[K] Ω), σ • X - X ∈ (mkT D).Λ → ∀ a ∈ (mkT D).fl X, σ a = a) ∧
    ∀ X (L : IntermediateField K Ω), (∀ a ∈ (mkT D).fl X, a ^ p ∈ L) → ∃ e : ℕ, (mkT D).fl (p ^ e • X) ≤ L

def S5h : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ X, ∃ L, IsAlgClosedFiniteTrdeg L ∧ (mkT D).IsFixedOverSubfield L X

def S6a : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, (mkT D).IsFixedOverSubfield L X → (mkT D).ϑ X ∈ L ∧ ∀ s : Sp Ω, s.IsSpecializationOver L → (mkT D).red s X = X

def S6b : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, (mkT D).fl X ≤ L → ∃ y ∈ (mkT D).Λ, (mkT D).IsFixedOverSubfield L (X + y)

def S6c : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ L, IsAlgClosedFiniteTrdeg L → ∃ X, (mkT D).Gen C.g L X

def S6d : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ L, IsAlgClosedFiniteTrdeg L → ∀ X, (mkT D).Gen C.g L X → (mkT D).ϑ X ≠ 0 ∧ ∀ Y, ∃ s : Sp Ω, s.IsSpecializationOver L ∧ (mkT D).red s X - Y ∈ (mkT D).Λ ∧
    ((mkT D).Gen C.g L Y → ∃ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ L, σ a = a) ∧ σ • X - Y ∈ (mkT D).Λ)

def S8 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → (∀ y ∈ (mkT D).Λ, (mkT D).red s y ∈ (mkT D).Λ) ∧
    ∀ X L, IsAlgClosedFiniteTrdeg L → (∀ a b, s.SpecializesTo₂ a b → b ∈ L) → (mkT D).IsFixedOverSubfield L ((mkT D).red s X)

def S9 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ A, (∀ X, (mkT D).ϑ (X + A) = 0 ↔ (mkT D).ϑ X = 0) → A ∈ (mkT D).Λ

def JacobianConstructionEleventhClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ (F : Finset (mkT D).M) (N : Finset ℤ), (∀ n ∈ N, ¬ (p : ℤ) ∣ n) →
    ∃ A, (mkT D).IsFixedOverSubfield (k0 K k Ω) A ∧ ∀ X ∈ F, ∀ n ∈ N, (mkT D).ϑ (X + n • A) ≠ 0

def JacobianConstructionTwelfthClause : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (C : Cv K Ω) (D : Dat C), Good p k D → JacobianConstructionPremises →
    ∀ m : ℕ, ¬ p ∣ m → ∀ X, ∀ a ∈ (mkT D).fl X, IsSeparable ((mkT D).fl (m • X)) a

theorem exists_ne {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {C : Cv K Ω} {D : Dat C} (h : Good p k D) :
    ∃ X₀ : (mkT D).M, (mkT D).ϑ X₀ ≠ 0 := by
  obtain ⟨Φ, -, -⟩ := h.fr
  have hκ : C.κ.deg = (C.g : ℤ) - 1 := h.md.1.2.2.2.2.2.2.2.2.2.1
  have hm : Φ.D₀ - C.κ ∈ B.DegreeZeroDivisors Ω C.F := by
    rw [B.DegreeZeroDivisors, AddMonoidHom.mem_ker, map_sub]
    change Φ.D₀.deg - C.κ.deg = 0
    rw [Φ.hdeg, hκ, sub_self]
  refine ⟨mk D _ hm, ?_⟩
  rw [ϑ_eq, vv_mk_eq_self, add_sub_cancel]
  refine mul_ne_zero (Units.ne_zero _) fun h0 => ?_
  exact ((h.j0 Φ.D₀ Φ.hdeg).1 h0) Φ.hℓ

theorem jacOf_parts (hS4 : S4) (hS5 : S5) (hS5h : S5h) (hS6a : S6a) (hS6b : S6b) (hS6c : S6c) (hS6d : S6d) (hS8 : S8) (hS9 : S9) (hS11 : JacobianConstructionEleventhClause) (hS12 : JacobianConstructionTwelfthClause) : JacOf := by
  intro hC0 hCf hGn hPv hAc hGv hFr hPc hJ0 hJ2 hJ4 hEv hJL hJ5 hJc hJ6 hJ6c hJR hJ8 hJ8L hJ7a hJ7b
    hJ9 hJ10 hMv0 hJ12 hJ13 p K k Ω _ _ _ _ _ _ _ hp hU C hC
  have hL : JacobianConstructionPremises := ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c,
    hJR, hJ8, hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩
  obtain ⟨D, h⟩ := exists_good hp hU C hC hFr hJ0 hEv hJ2 hJR hAc
  have hJ := isJ h
  obtain ⟨X₀, h0⟩ := exists_ne h
  have e5 := hS5 p K k Ω C D h hL
  have e6d := hS6d p K k Ω C D h hL
  refine ⟨mkT D, hJ, ⟨o1 h, o2_of _ (o1 h) X₀ h0, o3 h, hS4 p K k Ω C D h hL, e5.1, e5.2.1, e5.2.2.1,
    e5.2.2.2.1, e5.2.2.2.2.1, e5.2.2.2.2.2.1, e5.2.2.2.2.2.2, hS5h p K k Ω C D h hL,
    hS6a p K k Ω C D h hL, hS6b p K k Ω C D h hL, hS6c p K k Ω C D h hL, e6d,
    fun r X => ⟨hJ7a p K k Ω hp hU C hC _ hJ r X, fun s hs => hJ7b p K k Ω hp hU C hC _ hJ r X s hs⟩,
    hS8 p K k Ω C D h hL, hS9 p K k Ω C D h hL,
    fun L A f hL' hA hf => hJ10 p K k Ω hp hU C hC _ hJ L A f hL' hA hf,
    hS11 p K k Ω C D h hL, hS12 p K k Ω C D h hL, hJ13 p K k Ω hp hU C hC _ hJ⟩⟩

end PadicSections.G.JacobianAssembly
