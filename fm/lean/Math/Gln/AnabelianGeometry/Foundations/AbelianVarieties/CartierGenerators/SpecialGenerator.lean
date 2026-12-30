import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.CoefficientSubspace

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsSpecialGenerator {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) (p h : ℕ) (L0 : IntermediateField K Ω)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) (L : IntermediateField K Ω)
    (Ψ : S.X → Ω) : Prop :=
  IsAlgClosedFiniteTrdeg L ∧ G2 C₁ C₂ L S.P₁ S.P₂ ∧ ∃ (a : T.M) (D : C₁.Dv × C₂.Dv) (e₁ : T.M → C₁.F) (e₂ : T.M → C₂.F)
    (c₁ : C₁.CurvePlace₂ → T.M → Ωˣ) (c₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (B : Fin n → T.M) (t : TensorFunctionField C₁ C₂),
    T.Gen h L0 a ∧ T.IsFixedOverSubfield L a ∧ (∀ j, T.IsFixedOverSubfield L (B j)) ∧ Kvc C₁ T S.π₁ a D.1 e₁ c₁ ∧
    Kvc C₂ T S.π₂ a D.2 e₂ c₂ ∧ (∀ b, T.IsFixedOverSubfield L b → e₁ b ∈ C₁.FunctionSubfieldOver L ∧ e₂ b ∈ C₂.FunctionSubfieldOver L) ∧
    t ∈ U (p • a) (p • D) ∧ t ∈ RationalTensorSubgroup C₁ C₂ L ∧ ∑ j, B j = n • S.b₀ - S.m • a ∧
    ∀ (x : S.X) (y₁ y₂ : T.M), ZarhinThetaJacobians.cl T y₁ = S.π₁ S.P₁ → ZarhinThetaJacobians.cl T y₂ = S.π₂ S.P₂ → y₁ + y₂ = S.m • S.rep x →
      Ψ x = S.ev t * (T.ThetaTranslateProduct B (S.rep x) /
        ((c₁ S.P₁ y₁ : Ω) * (c₂ S.P₂ y₂ : Ω) * T.ϑ (S.rep x + S.b₀) ^ n)) ^ p

def RelationsSurviveProjection : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ (M L' : IntermediateField K Ω), k0 K k Ω ≤ M → M ≤ L' →
    IsAlgClosedFiniteTrdeg L' → G2 C₁ C₂ L' S.P₁ S.P₂ → ∀ (π : Ω →ₗ[M] M) (ι : Type) [Fintype ι] (c μ : ι → Ω) (x : S.X),
    (∀ i, c i ∈ L') → (∀ i, μ i ∈ M ⊔ S.E (k0 K k Ω) x) → ∑ i, c i * μ i = 0 →
    ∑ i, (π (c i) : Ω) * μ i = 0

def SpecialGeneratorInSpanDescending : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω),
    IsSpecialGenerator S p h (k0 K k Ω) U n L Ψ → Ψ ∈ Submodule.span L (MembersWithDescendingCoeffs S p h (k0 K k Ω) U n)

def GeneratorCombinationOfSpecial : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U (p * n) L Ψ →
    ∃ (L' M : IntermediateField K Ω) (N : ℕ) (r : Fin N → Ω) (Φ : Fin N → S.X → Ω) (Ψ' : S.X → Ω),
      L ≤ L' ∧ k0 K k Ω ≤ M ∧ M ≤ L' ∧ LinearIndependent M r ∧ (∀ i, r i ∈ L') ∧
      (∀ i x, Φ i x ∈ M ⊔ S.E (k0 K k Ω) x) ∧ IsSpecialGenerator S p h (k0 K k Ω) U n L' Ψ' ∧
      (∀ x, Ψ' x = ∑ i, r i * Φ i x) ∧ Ψ ∈ Submodule.span L' (Set.range Φ) ∧
      ∀ x, Ψ x ∈ L ⊔ S.E (k0 K k Ω) x

theorem baseField_le_of_closed {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hum : IsUniversalDomain p K k Ω) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) :
    k0 K k Ω ≤ L := by
  rintro _ ⟨y, rfl⟩
  have : IsAlgClosed L := hL.1
  have hy : IsIntegral K y := (hum.2.1.isAlgebraic.isAlgebraic y).isIntegral
  have hi : IsIntegral L ((IsScalarTower.toAlgHom K k Ω) y) :=
    (hy.map (IsScalarTower.toAlgHom K k Ω)).tower_top
  obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one L _
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hi))
  change (IsScalarTower.toAlgHom K k Ω) y ∈ L
  rw [← hz]
  exact z.2

theorem exists_dual_of_linearIndependent {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M : IntermediateField K Ω}
    {N : ℕ} {r : Fin N → Ω} (hli : LinearIndependent M r) (i : Fin N) :
    ∃ π : Ω →ₗ[M] M, ∀ j, π (r j) = if j = i then 1 else 0 := by
  let b := Module.Basis.span hli
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.coord i)
  refine ⟨g, fun j => ?_⟩
  have h1 : g (r j) = (g.comp (Submodule.span M (Set.range r)).subtype) (b j) := by
    simp [b, Module.Basis.span_apply]
  rw [h1, hg, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem exists_projection_one_eq_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) :
    ∃ π : Ω →ₗ[L] L, π 1 = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Ω)
    (by rw [LinearMap.ker_eq_bot]; exact (algebraMap L Ω).injective)
  refine ⟨g, ?_⟩
  have := LinearMap.congr_fun hg 1
  simpa using this

theorem generatorInSpanDescending_of_special (hA : RelationsSurviveProjection) (hB : SpecialGeneratorInSpanDescending) (hCDE : GeneratorCombinationOfSpecial) (h0 : N0a) : GeneratorInSpanDescending := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨L', M, N, r, Φ, Ψ', hLL', hkM, hML', hli, hrL', hΦ, hSp, hΨ'eq, hΨspan, hΨval⟩ :=
    hCDE p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos hn
  have hEx : ∀ γ ∈ MembersWithDescendingCoeffs S p h (k0 K k Ω) U n, ∀ x, γ x ∈ S.E (k0 K k Ω) x := fun γ hγ x =>
    ((h0 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd (p * n) hpn).1.1 γ hγ.1).1 x
  have hsm : ∀ (F : IntermediateField K Ω) (c : F) (φ : S.X → Ω) (x : S.X), (c • φ) x = (c : Ω) * φ x :=
    fun _ _ _ _ => rfl
  obtain ⟨m, f, γ, hsum⟩ := Submodule.mem_span_set'.1 (hB p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L' Ψ' hSp)
  have hΦi : ∀ i, Φ i ∈ Submodule.span L' (MembersWithDescendingCoeffs S p h (k0 K k Ω) U n) := by
    intro i
    obtain ⟨π, hπ⟩ := exists_dual_of_linearIndependent hli i
    have key : ∀ x, Φ i x = ∑ j, ((π (f j) : M) : Ω) * (γ j : S.X → Ω) x := by
      intro x
      have hrel := hA p K k Ω hp hum h T hT C₁ C₂ S hS M L' hkM hML' hSp.1 hSp.2.1 π (Fin m ⊕ Fin N)
        (Sum.elim (fun j => (f j : Ω)) fun l => -r l) (Sum.elim (fun j => (γ j : S.X → Ω) x) fun l => Φ l x) x
        (by rintro (j | l); exacts [(f j).2, L'.neg_mem (hrL' l)])
        (by rintro (j | l); exacts [le_sup_right (a := M) (hEx _ (γ j).2 x), hΦ l x])
        (by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
          have hx := congrFun hsum x
          rw [Finset.sum_apply] at hx
          simp only [hsm] at hx
          rw [hx, ← hΨ'eq x, add_neg_cancel])
      rw [Fintype.sum_sum_type] at hrel
      simp [hπ] at hrel
      have hsel : ∑ l, (((if l = i then 1 else 0 : M)) : Ω) * Φ l x = Φ i x := by
        rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
        simp
      linear_combination -hrel - hsel
    have hfun : Φ i = ∑ j, (⟨(π (f j) : Ω), hML' (π (f j)).2⟩ : L') • (γ j : S.X → Ω) := by
      funext x
      rw [key x, Finset.sum_apply]
      rfl
    rw [hfun]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (γ j).2)
  have hΨL' : Ψ ∈ Submodule.span L' (MembersWithDescendingCoeffs S p h (k0 K k Ω) U n) :=
    (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hΦi i)) hΨspan
  obtain ⟨m2, f2, δ, hsum2⟩ := Submodule.mem_span_set'.1 hΨL'
  obtain ⟨π0, hπ0⟩ := exists_projection_one_eq_one L
  have hkL := baseField_le_of_closed hum hΨ.1
  have key2 : ∀ x, Ψ x = ∑ j, ((π0 (f2 j) : L) : Ω) * (δ j : S.X → Ω) x := by
    intro x
    have hrel := hA p K k Ω hp hum h T hT C₁ C₂ S hS L L' hkL hLL' hSp.1 hSp.2.1 π0 (Option (Fin m2))
      (fun o => o.elim (-1) fun j => (f2 j : Ω)) (fun o => o.elim (Ψ x) fun j => (δ j : S.X → Ω) x) x
      (by rintro (_ | j); exacts [L'.neg_mem L'.one_mem, (f2 j).2])
      (by rintro (_ | j); exacts [hΨval x, le_sup_right (a := L) (hEx _ (δ j).2 x)])
      (by
        rw [Fintype.sum_option]
        simp only [Option.elim]
        have hx := congrFun hsum2 x
        rw [Finset.sum_apply] at hx
        simp only [hsm] at hx
        rw [hx]; ring)
    rw [Fintype.sum_option] at hrel
    simp only [Option.elim] at hrel
    have h1 : π0 (-1) = -1 := by rw [map_neg, hπ0]
    rw [h1] at hrel
    simp only [IntermediateField.coe_neg, IntermediateField.coe_one, neg_mul, one_mul] at hrel
    linear_combination -hrel
  have hfun : Ψ = ∑ j, π0 (f2 j) • (δ j : S.X → Ω) := by
    funext x
    rw [key2 x, Finset.sum_apply]
    rfl
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (δ j).2)

end PadicSections.G.Mv
