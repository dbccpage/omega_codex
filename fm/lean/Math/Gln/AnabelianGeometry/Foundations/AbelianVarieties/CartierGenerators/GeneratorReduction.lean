import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.CompositumField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def HasFreeSpecialDecomposition {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (p h : ℕ)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) (L' : IntermediateField K Ω)
    (Ψ₁ : S.X → Ω) : Prop :=
  ∃ (M : IntermediateField K Ω) (N : ℕ) (r : Fin N → Ω) (Φ : Fin N → S.X → Ω) (Ψ' : S.X → Ω),
    k0 K k Ω ≤ M ∧ M ≤ L' ∧ LinearIndependent M r ∧ (∀ i, r i ∈ L') ∧
    (∀ i x, Φ i x ∈ M ⊔ S.E (k0 K k Ω) x) ∧ IsSpecialGenerator S p h (k0 K k Ω) U n L' Ψ' ∧
    (∀ x, Ψ' x = ∑ i, r i * Φ i x) ∧ Ψ₁ ∈ Submodule.span L' (Set.range Φ)

def HasProductDecomposition {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (p h : ℕ)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) (L' : IntermediateField K Ω)
    (Ψ₁ : S.X → Ω) : Prop :=
  ∃ (a a' : T.M) (B' : Fin n → T.M) (N : Fin n → ℕ) (r : ∀ j, Fin (N j) → Ω)
    (Φ : (∀ j, Fin (N j)) → S.X → Ω) (Ψ' : S.X → Ω) (l : Ω),
    IsGenericDivisionData (k := k) S p h n a a' B' N r ∧ MultiplePointsCompositum (k := k) T p n a B' ≤ L' ∧
    l ∈ L' ∧ l ≠ 0 ∧ (∀ j i, r j i ∈ L') ∧
    (∀ I x, Φ I x ∈ MultiplePointsCompositum (k := k) T p n a B' ⊔ S.E (k0 K k Ω) x) ∧
    IsSpecialGenerator S p h (k0 K k Ω) U n L' Ψ' ∧
    (∀ x, Ψ' x = ∑ I, l * (∏ j, r j (I j)) * Φ I x) ∧ Ψ₁ ∈ Submodule.span L' (Set.range Φ)

def GeneratorInSpanProductDecomposed : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U (p * n) L Ψ →
    ∃ L' : IntermediateField K Ω, L ≤ L' ∧ IsAlgClosedFiniteTrdeg L' ∧ G2 C₁ C₂ L' S.P₁ S.P₂ ∧
      Ψ ∈ Submodule.span L' {Ψ₁ | HasProductDecomposition (k := k) S p h U n L' Ψ₁} ∧
      ∀ x, Ψ x ∈ L ⊔ S.E (k0 K k Ω) x

theorem productDecomposition_cdF (hE : ProductsFreeOverCompositum) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hum : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (hS : S.IsAdmissible₂ k p)
    (hGd : Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U) (h8 : T8 T p h (k0 K k Ω)) {n : ℕ} (hn : 1 ≤ n) {L' : IntermediateField K Ω} {Ψ₁ : S.X → Ω}
    (hG : HasProductDecomposition (k := k) S p h U n L' Ψ₁) : HasFreeSpecialDecomposition (k := k) S p h U n L' Ψ₁ := by
  obtain ⟨a, a', B', N, r, Φ, Ψ', l, hH, hML', hl, hl0, hr, hΦ, hSp, hΨ', hspan⟩ := hG
  have hli := hE p K k Ω hp hum h T hT C₁ C₂ S hS h8 n a a' B' N r hH
  set M := MultiplePointsCompositum (k := k) T p n a B'
  let e := Fintype.equivFin (∀ j, Fin (N j))
  let f : Ω →ₗ[M] Ω := LinearMap.mulLeft M l
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u v huv
    exact mul_left_cancel₀ hl0 huv
  have hli2 := (hli.map' f hf).comp e.symm e.symm.injective
  refine ⟨M, Fintype.card (∀ j, Fin (N j)), fun i => l * ∏ j, r j (e.symm i j), fun i => Φ (e.symm i), Ψ',
    le_sup_left.trans le_sup_left, hML', ?_, fun i => L'.mul_mem hl (L'.prod_mem fun j _ => hr j _),
    fun i x => hΦ _ x, hSp, fun x => ?_, ?_⟩
  · have hfe : (fun i => l * ∏ j, r j (e.symm i j)) = ((f ∘ fun I => ∏ j, r j (I j)) ∘ e.symm) := by
      funext i; rfl
    rw [hfe]; exact hli2
  · rw [hΨ' x]
    exact (e.symm.sum_comp (fun I => l * (∏ j, r j (I j)) * Φ I x)).symm
  · have : Set.range (fun i => Φ (e.symm i)) = Set.range Φ := e.symm.surjective.range_comp Φ
    rw [this]
    exact hspan

theorem mem_span_of_hasFreeSpecialDecomposition (hA : RelationsSurviveProjection) (hB : SpecialGeneratorInSpanDescending) (h0 : N0a) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hum : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (hS : S.IsAdmissible₂ k p)
    (hGd : Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U) (h8 : T8 T p h (k0 K k Ω)) {n : ℕ} (hn : 1 ≤ n) {L' : IntermediateField K Ω}
    {Ψ₁ : S.X → Ω} (hG : HasFreeSpecialDecomposition (k := k) S p h U n L' Ψ₁) :
    Ψ₁ ∈ Submodule.span L' (MembersWithDescendingCoeffs S p h (k0 K k Ω) U n) := by
  obtain ⟨M, N, r, Φ, Ψ', hkM, hML', hli, hrL', hΦ, hSp, hΨ'eq, hΨspan⟩ := hG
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
  exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hΦi i)) hΨspan

theorem generatorInSpanDescending_of_productDecomposed (hA : RelationsSurviveProjection) (hB : SpecialGeneratorInSpanDescending) (hE : ProductsFreeOverCompositum) (hCD : GeneratorInSpanProductDecomposed) (h0 : N0a) :
    GeneratorInSpanDescending := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨L', hLL', hCl', hG2', hspan, hΨval⟩ := hCD p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos hn
  have hEx : ∀ γ ∈ MembersWithDescendingCoeffs S p h (k0 K k Ω) U n, ∀ x, γ x ∈ S.E (k0 K k Ω) x := fun γ hγ x =>
    ((h0 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd (p * n) hpn).1.1 γ hγ.1).1 x
  have hsm : ∀ (F : IntermediateField K Ω) (c : F) (φ : S.X → Ω) (x : S.X), (c • φ) x = (c : Ω) * φ x :=
    fun _ _ _ _ => rfl
  have hΨL' : Ψ ∈ Submodule.span L' (MembersWithDescendingCoeffs S p h (k0 K k Ω) U n) :=
    (Submodule.span_le.2 (fun Ψ₁ hG => mem_span_of_hasFreeSpecialDecomposition hA hB h0 hp hum hT S U hS hGd h8 hn
      (productDecomposition_cdF hE hp hum hT S U hS hGd h8 hn hG))) hspan
  obtain ⟨m2, f2, δ, hsum2⟩ := Submodule.mem_span_set'.1 hΨL'
  obtain ⟨π0, hπ0⟩ := exists_projection_one_eq_one L
  have hkL := baseField_le_of_closed hum hΨ.1
  have key2 : ∀ x, Ψ x = ∑ j, ((π0 (f2 j) : L) : Ω) * (δ j : S.X → Ω) x := by
    intro x
    have hrel := hA p K k Ω hp hum h T hT C₁ C₂ S hS L L' hkL hLL' hCl' hG2' π0 (Option (Fin m2))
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
