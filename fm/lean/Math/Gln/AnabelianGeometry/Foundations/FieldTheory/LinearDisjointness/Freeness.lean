import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part13

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def ClosedFieldFreeness : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂), S.IsAdmissible₂ k p → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (m : ℕ) (e δ : Fin m → Ω), (∀ j, e j ∈ L) →
      LinearIndependent (k0 K k Ω) e → (∀ j, IsAlgebraic (S.E₀ (k0 K k Ω)) (δ j)) →
      ∑ j, δ j * e j = 0 → ∀ j, δ j = 0

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem constantField_le_of_closed (hU : IsUniversalDomain p K k Ω) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) :
    k0 K k Ω ≤ L := by
  have : IsAlgClosed L := hL.1
  have : IsAlgClosure K k := hU.2.1
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  have hy : IsAlgebraic K y := Algebra.IsAlgebraic.isAlgebraic y
  have hx' : IsAlgebraic K (IsScalarTower.toAlgHom K k Ω y) :=
    hy.algHom (IsScalarTower.toAlgHom K k Ω)
  have hxL : IsIntegral L (IsScalarTower.toAlgHom K k Ω y) := (hx'.tower_top L).isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hxL)
  obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one L _ hdeg
  show (IsScalarTower.toAlgHom K k Ω) y ∈ L
  rw [← hz]
  exact z.2

theorem constants_le_surfaceField {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) :
    k0 K k Ω ≤ S.E₀ (k0 K k Ω) := by
  intro x hx
  have h1 : x ∈ C₁.ptF (k0 K k Ω) S.P₁ := IntermediateField.subset_adjoin _ _ (Or.inl hx)
  exact (le_sup_left : C₁.ptF (k0 K k Ω) S.P₁ ≤ S.E₀ (k0 K k Ω)) h1

end

theorem linearDisjoint_of_closedFieldFreeness (hF : ClosedFieldFreeness) : L2 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S hS L hL hG π r c γ hc hγ hsum
  let W : Submodule (k0 K k Ω) Ω := Submodule.span (k0 K k Ω) (Set.range c)
  have hWfin : FiniteDimensional (k0 K k Ω) W := FiniteDimensional.span_of_finite (k0 K k Ω) (Set.finite_range c)
  have : Module.Free (k0 K k Ω) W := Module.Free.of_divisionRing _ _
  let b := Module.finBasis (k0 K k Ω) W
  let m := Module.finrank (k0 K k Ω) W
  let e : Fin m → Ω := fun j => (b j : Ω)
  have hcW : ∀ i, c i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  let a : Fin r → Fin m → (k0 K k Ω) := fun i j => b.repr ⟨c i, hcW i⟩ j
  have hce : ∀ i, c i = ∑ j, (a i j : Ω) * e j := by
    intro i
    have := b.sum_repr ⟨c i, hcW i⟩
    have h2 := congrArg (fun w : W => (w : Ω)) this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    rfl
  have hk0L := constantField_le_of_closed hU hL
  have hWL : ∀ w ∈ W, w ∈ L := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hc i
    | zero => exact L.zero_mem
    | add x y _ _ hx hy => exact L.add_mem hx hy
    | smul t x _ hx =>
      rw [Algebra.smul_def]
      exact L.mul_mem (hk0L t.2) hx
  have heL : ∀ j, e j ∈ L := fun j => hWL _ (b j).2
  have hli : LinearIndependent (k0 K k Ω) e :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  let δ : Fin m → Ω := fun j => ∑ i, (a i j : Ω) * γ i
  have hE := constants_le_surfaceField (K := K) (k := k) (Ω := Ω) S
  have hδ : ∀ j, IsAlgebraic (S.E₀ (k0 K k Ω)) (δ j) := by
    intro j
    rw [← mem_algebraicClosure_iff]
    refine IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _ ?_ ?_
    · rw [mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨(a i j : Ω), hE (a i j).2⟩ : S.E₀ (k0 K k Ω))
    · rw [mem_algebraicClosure_iff]
      exact hγ i
  have hδs : ∑ j, δ j * e j = 0 := by
    have : ∑ j, δ j * e j = ∑ i, c i * γ i := by
      simp only [δ, Finset.sum_mul, hce, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hsum]
  have hz := hF p K k Ω hp hU h T hT C₁ C₂ S hS L hL hG m e δ heL hli hδ hδs
  have hπ : ∀ i, (π (c i) : Ω) = ∑ j, (a i j : Ω) * (π (e j) : Ω) := by
    intro i
    have h3 : c i = ∑ j, a i j • e j := by
      rw [hce i]; rfl
    rw [h3, map_sum]
    simp only [map_smul, IntermediateField.coe_sum, smul_eq_mul, IntermediateField.coe_mul]
  calc ∑ i, (π (c i) : Ω) * γ i = ∑ j, (π (e j) : Ω) * δ j := by
        simp only [hπ, δ, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by simp [hz]

end PadicSections.G
