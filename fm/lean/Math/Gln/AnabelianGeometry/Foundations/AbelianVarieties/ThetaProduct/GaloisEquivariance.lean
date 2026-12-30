import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductGaloisEquivariance

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem chiv_prod_eq_mul (T T' : ThetaVarietyData K Ω) (y : (ThetaVarietyData.prod T T').Λ) (X : (ThetaVarietyData.prod T T').M) :
    (ThetaVarietyData.prod T T').χv y X =
      T.χv ⟨y.1.1, (AddSubgroup.mem_prod.1 y.2).1⟩ X.1 * T'.χv ⟨y.1.2, (AddSubgroup.mem_prod.1 y.2).2⟩ X.2 := by
  simp only [ThetaVarietyData.χv]
  show ((Additive.toMul ((T.χ _ X.1) + (T'.χ _ X.2)) : Ωˣ) : Ω) = _
  rw [toMul_add, Units.val_mul]

theorem o1 (T T' : ThetaVarietyData K Ω) {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h h' : ℕ} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') :
    ∀ X (y : (ThetaVarietyData.prod T T').Λ), (ThetaVarietyData.prod T T').ϑ (X + y) =
      (ThetaVarietyData.prod T T').c y * (ThetaVarietyData.prod T T').χv y X * (ThetaVarietyData.prod T T').ϑ X := by
  intro X y
  rw [chiv_prod_eq_mul]
  show T.ϑ (X.1 + y.1.1) * T'.ϑ (X.2 + y.1.2) =
    ((T.c ⟨y.1.1, _⟩ * T'.c ⟨y.1.2, _⟩ : Ωˣ) : Ω) * _ * (T.ϑ X.1 * T'.ϑ X.2)
  have e1 := hT.o1 X.1 ⟨y.1.1, (AddSubgroup.mem_prod.1 y.2).1⟩
  have e2 := hT'.o1 X.2 ⟨y.1.2, (AddSubgroup.mem_prod.1 y.2).2⟩
  simp only at e1 e2
  rw [e1, e2, Units.val_mul]
  ring

theorem o3 (T T' : ThetaVarietyData K Ω) {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h h' : ℕ} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') :
    ∃ ε : ℤˣ, ∀ X, (ThetaVarietyData.prod T T').ϑ (-X) = ((ε : ℤ) : Ω) * (ThetaVarietyData.prod T T').ϑ X := by
  obtain ⟨ε, hε⟩ := hT.o3
  obtain ⟨ε', hε'⟩ := hT'.o3
  refine ⟨ε * ε', fun X => ?_⟩
  show T.ϑ (-X.1) * T'.ϑ (-X.2) = _ * (T.ϑ X.1 * T'.ϑ X.2)
  rw [hε, hε', Units.val_mul, Int.cast_mul]
  ring

end ThetaProductGaloisEquivariance

end PadicSections.G.ThetaVarieties

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductGaloisEquivariance

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem o2 (T T' : ThetaVarietyData K Ω) {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h h' : ℕ} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') :
    ∀ y y' : (ThetaVarietyData.prod T T').Λ, (ThetaVarietyData.prod T T').χ y y' = (ThetaVarietyData.prod T T').χ y' y ∧
      (ThetaVarietyData.prod T T').c (y + y') = (ThetaVarietyData.prod T T').c y * (ThetaVarietyData.prod T T').c y' *
        Additive.toMul ((ThetaVarietyData.prod T T').χ y y') := by
  intro y y'
  have a1 := hT.o2 ⟨y.1.1, (AddSubgroup.mem_prod.1 y.2).1⟩ ⟨y'.1.1, (AddSubgroup.mem_prod.1 y'.2).1⟩
  have a2 := hT'.o2 ⟨y.1.2, (AddSubgroup.mem_prod.1 y.2).2⟩ ⟨y'.1.2, (AddSubgroup.mem_prod.1 y'.2).2⟩
  refine ⟨?_, ?_⟩
  · show T.χ _ (y'.1.1) + T'.χ _ (y'.1.2) = T.χ _ (y.1.1) + T'.χ _ (y.1.2)
    rw [a1.1, a2.1]
  · show T.c ⟨(y + y').1.1, _⟩ * T'.c ⟨(y + y').1.2, _⟩ =
      (T.c _ * T'.c _) * (T.c _ * T'.c _) * Additive.toMul (T.χ _ (y'.1.1) + T'.χ _ (y'.1.2))
    have q1 : (⟨(y + y').1.1, (AddSubgroup.mem_prod.1 (y + y').2).1⟩ : T.Λ) =
        ⟨y.1.1, (AddSubgroup.mem_prod.1 y.2).1⟩ + ⟨y'.1.1, (AddSubgroup.mem_prod.1 y'.2).1⟩ := rfl
    have q2 : (⟨(y + y').1.2, (AddSubgroup.mem_prod.1 (y + y').2).2⟩ : T'.Λ) =
        ⟨y.1.2, (AddSubgroup.mem_prod.1 y.2).2⟩ + ⟨y'.1.2, (AddSubgroup.mem_prod.1 y'.2).2⟩ := rfl
    rw [q1, q2, a1.2, a2.2, toMul_add]
    ext
    simp only [Units.val_mul]
    ring

theorem isQuadraticUnitsFunction_prod {M M' : Type} [AddCommGroup M] [AddCommGroup M'] (Q : M → Ωˣ) (Q' : M' → Ωˣ)
    (hQ : IsQuadraticUnitsFunction Q) (hQ' : IsQuadraticUnitsFunction Q') : IsQuadraticUnitsFunction (fun X : M × M' => Q X.1 * Q' X.2) := by
  intro x a b c
  have e1 := congrArg (fun u : Ωˣ => (u : Ω)) (hQ x.1 a.1 b.1 c.1)
  have e2 := congrArg (fun u : Ωˣ => (u : Ω)) (hQ' x.2 a.2 b.2 c.2)
  simp only [Units.val_mul] at e1 e2
  ext
  simp only [Prod.fst_add, Prod.snd_add, Units.val_mul]
  linear_combination ((Q' (x.2 + a.2 + b.2 + c.2) : Ω) * Q' (x.2 + a.2) * Q' (x.2 + b.2) * Q' (x.2 + c.2)) * e1 +
    ((Q (x.1 + a.1 + b.1) : Ω) * Q (x.1 + a.1 + c.1) * Q (x.1 + b.1 + c.1) * Q x.1) * e2

theorem o4 (T T' : ThetaVarietyData K Ω) {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h h' : ℕ} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') :
    ∀ σ : Ω ≃ₐ[K] Ω, (∀ y ∈ (ThetaVarietyData.prod T T').Λ, σ • y ∈ (ThetaVarietyData.prod T T').Λ) ∧
      (∀ X, (ThetaVarietyData.prod T T').fl (σ • X) = ((ThetaVarietyData.prod T T').fl X).map σ.toAlgHom) ∧
      ∃ Q : (ThetaVarietyData.prod T T').M → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ X, (ThetaVarietyData.prod T T').ϑ (σ • X) = Q X * σ ((ThetaVarietyData.prod T T').ϑ X) := by
  intro σ
  obtain ⟨b1, c1, Q1, hQ1, d1⟩ := hT.o4 σ
  obtain ⟨b2, c2, Q2, hQ2, d2⟩ := hT'.o4 σ
  refine ⟨?_, ?_, ⟨fun X : T.M × T'.M => Q1 X.1 * Q2 X.2, isQuadraticUnitsFunction_prod Q1 Q2 hQ1 hQ2, ?_⟩⟩
  · intro y hy
    obtain ⟨h1, h2⟩ := AddSubgroup.mem_prod.1 hy
    exact AddSubgroup.mem_prod.2 ⟨b1 _ h1, b2 _ h2⟩
  · intro X
    show T.fl (σ • X.1) ⊔ T'.fl (σ • X.2) = (T.fl X.1 ⊔ T'.fl X.2).map σ.toAlgHom
    rw [c1, c2, IntermediateField.map_sup]
  · intro X
    show T.ϑ (σ • X.1) * T'.ϑ (σ • X.2) = _ * σ (T.ϑ X.1 * T'.ϑ X.2)
    rw [d1, d2, map_mul, Units.val_mul]
    ring

end ThetaProductGaloisEquivariance

end PadicSections.G.ThetaVarieties
