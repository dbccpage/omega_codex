import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.AlgebraicSubfield
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.ExistenceUniqueness

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω]

theorem PD_mul_add_and_deg_add (hPj : PolarDivisorStatement) [IsAlgClosed k] (E : IntermediateField k Ω) (hE : IsFunField k E)
    {N N' : ℕ} (a : Fin N → E) (b : Fin N' → E) (Da Db : HDiv k E) (hDa : IsPolarDivisorOfFamily E a Da)
    (hDb : IsPolarDivisorOfFamily E b Db) (ha0 : a ≠ 0) :
    IsPolarDivisorOfFamily E ((fun x : Fin N × Fin N' => a x.1 * b x.2) ∘ finProdFinEquiv.symm) (Da + Db) ∧
      (Da + Db).deg = Da.deg + Db.deg := by
  obtain ⟨D1, ⟨hD1, hu⟩, -, -, -, hpr, -⟩ := hPj k Ω E E le_rfl (Fin N) a hE hE ha0
  have : D1 = Da := (hu Da hDa).symm
  have h1 := hpr (Fin N') b Db hDb
  rw [this] at h1
  exact ⟨polarDivisor_comp_equiv E finProdFinEquiv.symm _ _ h1,
    by simp [HDiv.deg, Finsupp.sum_add_index', add_mul]⟩

theorem Ov_prod_mk {h h' : ℕ} (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') (τ : Ω)
    (y : T.M) (y' : T'.M) (hy : IsAlgebraicOverSimpleExtension k T τ y) (hy' : IsAlgebraicOverSimpleExtension k T' τ y') :
    IsAlgebraicOverSimpleExtension k (T.prod T') τ ((y, y') : T.M × T'.M) := by
  intro a ha
  have hle : T.fl y ⊔ T'.fl y' ≤ AlgebraicElementsSubfield (K := K) (IntermediateField.adjoin k {τ}) := by
    refine sup_le ?_ ?_
    · intro b hb; exact (mem_algebraicElementsSubfield _ b).2 (hy b hb)
    · intro b hb; exact (mem_algebraicElementsSubfield _ b).2 (hy' b hb)
  exact (mem_algebraicElementsSubfield _ a).1 (hle ha)

theorem isHeight_prod_eq_add (hC0 : C0) (hS0a : S0a) (hPj : PolarDivisorStatement) (hS5 : S5) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h h' : ℕ} (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
    (τ : Ω) (hτ : Transcendental k τ) (y : T.M) (y' : T'.M) (hy : IsAlgebraicOverSimpleExtension k T τ y)
    (hy' : IsAlgebraicOverSimpleExtension k T' τ y') (x c d : ℚ) (hx : IsHt k (T.prod T') τ ((y, y') : T.M × T'.M) x)
    (hc : IsHt k T τ y c) (hd : IsHt k T' τ y' d) (hTT : (T.prod T').IsThetaVariety p k (h + h')) :
    x = c + d := by
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hY := Ov_prod_mk T T' hT hT' τ y y' hy hy'
  obtain ⟨E, hE, hτE, hflE, hr, -⟩ := exists_least_field_containing_pointField hU (T.prod T') hTT τ hτ _ hY
  have hfl1 : ∀ a ∈ T.fl y, a ∈ E := fun a ha => hflE a (le_sup_left (a := T.fl y) ha)
  have hfl2 : ∀ a ∈ T'.fl y', a ∈ E := fun a ha => hflE a (le_sup_right (a := T.fl y) ha)
  have hFx0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hFx0' : T'.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  obtain ⟨N, ψ, hB⟩ := exists_basePointFree_family hC0 hS0a hp hU T hT 2 0 le_rfl hFx0
  obtain ⟨N', φ, hB'⟩ := exists_basePointFree_family hC0 hS0a hp hU T' hT' 2 0 le_rfl hFx0'
  obtain ⟨c1, a, hψ, ha0⟩ := exists_family_value_eq_mul_of_fieldOfDefinition_le hC0 hS0a hp hU T hT hB y E hfl1
  obtain ⟨c2, b, hφ, hb0⟩ := exists_family_value_eq_mul_of_fieldOfDefinition_le hC0 hS0a hp hU T' hT' hB' y' E hfl2
  obtain ⟨Da, ⟨hDa, -⟩, -⟩ := hPj k Ω E E le_rfl (Fin N) a hE hE ha0
  obtain ⟨Db, ⟨hDb, -⟩, -⟩ := hPj k Ω E E le_rfl (Fin N') b hE hE hb0
  obtain ⟨hDab, hdeg⟩ := PD_mul_add_and_deg_add hPj E hE a b Da Db hDa hDb ha0
  set Φ : Fin (N * N') → T.M × T'.M → Ω := fun m X =>
    ψ (finProdFinEquiv.symm m).1 X.1 * φ (finProdFinEquiv.symm m).2 X.2 with hΦ
  have hS := hS5 p K k Ω hp hU h h' T T' hT hT' (k0 K k Ω) hCl 2 0 0 le_rfl hFx0 hFx0'
  have hBΦ : IsBasePointFreeFamily k (T.prod T') 2 ((0, 0) : T.M × T'.M) Φ := by
    refine ⟨le_rfl, fun σ _ => smul_zero σ, fun m => ?_, fun X => ?_⟩
    · exact hS.1 _ _ (hB.2.2.1 _) (hB'.2.2.1 _)
    · obtain ⟨i, hi⟩ := hB.2.2.2 X.1
      obtain ⟨j, hj⟩ := hB'.2.2.2 X.2
      refine ⟨finProdFinEquiv (i, j), ?_⟩
      simp only [hΦ, Equiv.symm_apply_apply]
      exact mul_ne_zero hi hj
  have hvals : ∀ m, Φ m ((y, y') : T.M × T'.M) =
      (c1 * c2) * (((fun x : Fin N × Fin N' => a x.1 * b x.2) ∘ finProdFinEquiv.symm) m : E) := by
    intro m
    simp only [hΦ, Function.comp_apply, hψ, hφ, IntermediateField.coe_mul]
    ring
  have e1 := hx E hE hτE hflE 2 ((0, 0) : T.M × T'.M) _ Φ (c1 * c2) _ (Da + Db) hBΦ hvals hDab
  have e2 := hc E hE hτE hfl1 2 0 N ψ c1 a Da hB hψ hDa
  have e3 := hd E hE hτE hfl2 2 0 N' φ c2 b Db hB' hφ hDb
  rw [hdeg] at e1
  have hrq : (IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E : ℚ) ≠ 0 := by
    exact_mod_cast hr
  push_cast at e1 e2 e3
  apply mul_right_cancel₀ hrq
  linarith

end PadicSections.G.ZarhinThetaJacobians
