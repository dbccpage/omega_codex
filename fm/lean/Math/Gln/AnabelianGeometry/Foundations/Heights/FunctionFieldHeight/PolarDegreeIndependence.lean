import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.ValuationComparison

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω]

theorem deg_eq_of_isPolarDivisorOfFamily (hC0 : C0) (hS0b : S0b) (hSp0 : RingHomExtendsToSpecialization) (hPj : PolarDivisorStatement) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (F : IntermediateField k Ω)
    (hF : IsFunField k F) (y : T.M) (hfl : ∀ a ∈ T.fl y, a ∈ F) {n N N' : ℕ} {A : T.M}
    {ψ : Fin N → T.M → Ω} {φ : Fin N' → T.M → Ω} (hψ : IsBasePointFreeFamily k T n A ψ) (hφ : IsBasePointFreeFamily k T n A φ)
    (c c' : Ω) (a : Fin N → F) (b : Fin N' → F) (D D' : HDiv k F)
    (ha : ∀ j, ψ j y = c * a j) (hb : ∀ j, φ j y = c' * b j) (hD : IsPolarDivisorOfFamily F a D) (hD' : IsPolarDivisorOfFamily F b D') :
    D.deg = D'.deg := by
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨i0, hi0⟩ := hψ.2.2.2 y
  have hc : c ≠ 0 := by rintro rfl; exact hi0 (by rw [ha, zero_mul])
  have hc' : c' ≠ 0 := by
    obtain ⟨j, hj⟩ := hφ.2.2.2 y
    rintro rfl; exact hj (by rw [hb, zero_mul])
  have hmem : ∀ j, φ j y / c ∈ F := by
    intro j
    have h1 := section_ratio_mem_field hC0 hS0b hp hU T hT F y hfl hψ.1 hψ.2.1 (ψ i0) (φ j)
      (hψ.2.2.1 i0) (hφ.2.2.1 j) hi0
    have h2 : (a i0 : Ω) = ψ i0 y / c := by rw [ha]; field_simp
    have h3 : φ j y / c = (φ j y / ψ i0 y) * (a i0 : Ω) := by
      rw [h2]; field_simp
    rw [h3]
    exact F.mul_mem h1 (a i0).2
  set b' : Fin N' → F := fun j => ⟨φ j y / c, hmem j⟩ with hb'def
  have hb' : ∀ j, φ j y = c * b' j := by
    intro j; show φ j y = c * (φ j y / c); field_simp
  obtain ⟨j1, hj1⟩ := hφ.2.2.2 y
  have hb1 : b j1 ≠ 0 := by
    intro h0; apply hj1; rw [hb, h0]; simp
  set e : F := b' j1 / b j1 with he
  have hbe : b' = e • b := by
    funext j
    apply Subtype.ext
    have hb1' : ((b j1 : F) : Ω) ≠ 0 := fun h => hb1 (Subtype.ext h)
    have key : ((b' j : F) : Ω) = (c' / c) * (b j : Ω) := by
      show φ j y / c = _
      rw [hb]; field_simp
    have key1 : ((b' j1 : F) : Ω) = (c' / c) * (b j1 : Ω) := by
      show φ j1 y / c = _
      rw [hb]; field_simp
    show ((b' j : F) : Ω) = ((e * b j : F) : Ω)
    rw [IntermediateField.coe_mul, he, IntermediateField.coe_div, key, key1]
    field_simp
  have he0 : e ≠ 0 := by
    rw [he]
    refine div_ne_zero ?_ hb1
    intro h0
    have : ((b' j1 : F) : Ω) = 0 := by rw [h0]; rfl
    exact hj1 (by rw [hb' j1, this, mul_zero])
  have hDb' : IsPolarDivisorOfFamily F b' D := by
    intro V t ht
    obtain ⟨s, hs, hsV⟩ := exists_specialization_at_place hSp0 (K := K) F hF V
    obtain ⟨hle, j0, hj0⟩ := hD V t ht
    obtain ⟨i, hi⟩ := hψ.2.2.2 (T.red s y)
    obtain ⟨i', hi'⟩ := hφ.2.2.2 (T.red s y)
    have c1 : ∀ j, V.1.valuation (a j) ≤ V.1.valuation (a i) := fun j =>
      valuation_le_of_specialization_ne_zero hC0 hS0b hp hU T hT F y hψ.1 hψ.2.1 (ψ i) (ψ j) (hψ.2.2.1 i) (hψ.2.2.1 j) c
        (a i) (a j) (ha i) (ha j) V s hs hsV hi
    have c2 : ∀ j, V.1.valuation (b' j) ≤ V.1.valuation (a i) := fun j =>
      valuation_le_of_specialization_ne_zero hC0 hS0b hp hU T hT F y hψ.1 hψ.2.1 (ψ i) (φ j) (hψ.2.2.1 i) (hφ.2.2.1 j) c
        (a i) (b' j) (ha i) (hb' j) V s hs hsV hi
    have c3 : ∀ j, V.1.valuation (a j) ≤ V.1.valuation (b' i') := fun j =>
      valuation_le_of_specialization_ne_zero hC0 hS0b hp hU T hT F y hψ.1 hψ.2.1 (φ i') (ψ j) (hφ.2.2.1 i') (hψ.2.2.1 j) c
        (b' i') (a j) (hb' i') (ha j) V s hs hsV hi'
    have c4 : ∀ j, V.1.valuation (b' j) ≤ V.1.valuation (b' i') := fun j =>
      valuation_le_of_specialization_ne_zero hC0 hS0b hp hU T hT F y hψ.1 hψ.2.1 (φ i') (φ j) (hφ.2.2.1 i') (hφ.2.2.1 j) c
        (b' i') (b' j) (hb' i') (hb' j) V s hs hsV hi'
    have hai : V.1.valuation (a i) = V.1.valuation t ^ (-(D V)) :=
      le_antisymm (hle i) (hj0 ▸ c1 j0)
    refine ⟨fun j => (c2 j).trans hai.le, i', le_antisymm ((c4 i').trans ((c2 i').trans hai.le)) ?_⟩
    rw [← hj0]; exact c3 j0
  have hb0 : b ≠ 0 := fun h0 => hb1 (by rw [h0]; rfl)
  obtain ⟨Db, ⟨hDb, huniq⟩, -, -, hsc, -⟩ := hPj k Ω F F le_rfl (Fin N') b hF hF hb0
  have h1 : D'.deg = Db.deg := by rw [huniq D' hD']
  have h2 : D.deg = Db.deg := hsc e he0 D (hbe ▸ hDb')
  rw [h1, h2]

end PadicSections.G.ZarhinThetaJacobians
