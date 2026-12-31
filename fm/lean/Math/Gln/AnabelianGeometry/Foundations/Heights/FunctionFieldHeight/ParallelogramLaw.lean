import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.ProductAdditivity

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω]

theorem isHeight_add_add_sub_eq_two_mul_prod (hC0 : C0) (hS0a : S0a) (hPj : PolarDivisorStatement) (hS5 : S5) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (τ : Ω) (hτ : Transcendental k τ) (y y' : T.M) (hy : IsAlgebraicOverSimpleExtension k T τ y)
    (hy' : IsAlgebraicOverSimpleExtension k T τ y') (x a b : ℚ) (hx : IsHt k (T.prod T) τ ((y, y') : T.M × T.M) x)
    (ha : IsHt k T τ (y + y') a) (hb : IsHt k T τ (y - y') b) (hTT : (T.prod T).IsThetaVariety p k (h + h)) :
    a + b = 2 * x := by
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hY := Ov_prod_mk T T hT hT τ y y' hy hy'
  obtain ⟨E, hE, hτE, hflE, hr, -⟩ := exists_least_field_containing_pointField hU (T.prod T) hTT τ hτ _ hY
  obtain ⟨hs1, hs2⟩ := fl_add_le_sup_and_fl_sub_le_sup T hT y y'
  have hfl1 : ∀ a ∈ T.fl (y + y'), a ∈ E := fun a ha => hflE a (hs1 ha)
  have hfl2 : ∀ a ∈ T.fl (y - y'), a ∈ E := fun a ha => hflE a (hs2 ha)
  have hFx0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  obtain ⟨N, ψ, hB⟩ := exists_basePointFree_family hC0 hS0a hp hU T hT 2 0 le_rfl hFx0
  obtain ⟨c1, α, hψ1, hα0⟩ := exists_family_value_eq_mul_of_fieldOfDefinition_le hC0 hS0a hp hU T hT hB (y + y') E hfl1
  obtain ⟨c2, β, hψ2, hβ0⟩ := exists_family_value_eq_mul_of_fieldOfDefinition_le hC0 hS0a hp hU T hT hB (y - y') E hfl2
  obtain ⟨Da, ⟨hDa, -⟩, -⟩ := hPj k Ω E E le_rfl (Fin N) α hE hE hα0
  obtain ⟨Db, ⟨hDb, -⟩, -⟩ := hPj k Ω E E le_rfl (Fin N) β hE hE hβ0
  obtain ⟨hDab, hdeg⟩ := PD_mul_add_and_deg_add hPj E hE α β Da Db hDa hDb hα0
  set Φ : Fin (N * N) → T.M × T.M → Ω := fun m X =>
    ψ (finProdFinEquiv.symm m).1 (X.1 + X.2) * ψ (finProdFinEquiv.symm m).2 (X.1 - X.2) with hΦ
  have hS := hS5 p K k Ω hp hU h h T T hT hT (k0 K k Ω) hCl 2 0 0 le_rfl hFx0 hFx0
  have hBΦ : IsBasePointFreeFamily k (T.prod T) (2 * 2) 0 Φ := by
    refine ⟨by norm_num, fun σ _ => smul_zero σ, fun m => ?_, fun X => ?_⟩
    · exact hS.2 _ _ (hB.2.2.1 _) (hB.2.2.1 _)
    · obtain ⟨i, hi⟩ := hB.2.2.2 (X.1 + X.2)
      obtain ⟨j, hj⟩ := hB.2.2.2 (X.1 - X.2)
      refine ⟨finProdFinEquiv (i, j), ?_⟩
      simp only [hΦ, Equiv.symm_apply_apply]
      exact mul_ne_zero hi hj
  have hvals : ∀ m, Φ m ((y, y') : T.M × T.M) =
      (c1 * c2) * (((fun x : Fin N × Fin N => α x.1 * β x.2) ∘ finProdFinEquiv.symm) m : E) := by
    intro m
    simp only [hΦ, Function.comp_apply, hψ1, hψ2, IntermediateField.coe_mul]
    ring
  have e1 := hx E hE hτE hflE (2 * 2) 0 _ Φ (c1 * c2) _ (Da + Db) hBΦ hvals hDab
  have e2 := ha E hE hτE hfl1 2 0 N ψ c1 α Da hB hψ1 hDa
  have e3 := hb E hE hτE hfl2 2 0 N ψ c2 β Db hB hψ2 hDb
  rw [hdeg] at e1
  have hrq : (IntermediateField.relfinrank (IntermediateField.adjoin k {τ}) E : ℚ) ≠ 0 := by
    exact_mod_cast hr
  push_cast at e1 e2 e3
  apply mul_right_cancel₀ hrq
  linarith

theorem height_parallelogram_law_of (hC0 : C0) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hSp0 : RingHomExtendsToSpecialization) (hPj : PolarDivisorStatement)
    (hDv : Dv) (hS5 : S5) (productStatement₂ : ThetaProductStatement) : HtP := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT τ hτ y y' hy hy' a b c d ha hb hc hd
  have hTT := productStatement₂ p K k Ω hp hU h h T T hT hT
  have hY := Ov_prod_mk T T hT hT τ y y' hy hy'
  obtain ⟨⟨x, hx⟩, -, -⟩ := height_existsUnique_of hC0 hS0a hS0b hS0c hSp0 hPj hDv p K k Ω hp hU (h + h)
    (T.prod T) hTT τ hτ _ hY
  have h1 := isHeight_prod_eq_add hC0 hS0a hPj hS5 hp hU T T hT hT τ hτ y y' hy hy' x c d hx hc hd hTT
  have h2 := isHeight_add_add_sub_eq_two_mul_prod hC0 hS0a hPj hS5 hp hU T hT τ hτ y y' hy hy' x a b hx ha hb hTT
  linarith

end PadicSections.G.ZarhinThetaJacobians
