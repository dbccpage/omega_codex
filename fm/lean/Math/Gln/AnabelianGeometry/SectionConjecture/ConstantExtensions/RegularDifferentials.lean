import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.TensorProduct

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces
open scoped IntermediateField Polynomial TensorProduct
open Module

variable {k L k' T : Type} [Field k] [Field L] [Field k'] [Field T] [Algebra k L] [Algebra k k']
    [Algebra k T] [Algebra k' T] [IsScalarTower k k' T] [Algebra L T] [IsScalarTower k L T]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem IsLinearlyDisjointIn.kaehler (H : IsLinearlyDisjointIn k L k' T) (top : IntermediateField.adjoin k' (Set.range (algebraMap L T)) = ⊤) {ι : Type}
    {ω : ι → Ω[L⁄k]} (hω : LinearIndependent k ω) : LinearIndependent k' fun i => KaehlerDifferential.map k k' L T (ω i) := by
  letI := (mu k L k' T).toAlgebra
  haveI := H.isFractionRing top
  haveI : IsDomain (k' ⊗[k] L) := H.injective.isDomain _
  haveI : IsScalarTower k' (k' ⊗[k] L) T := .of_algebraMap_eq fun c => ((mu k L k' T).commutes c).symm
  have hL (a : L) : algebraMap (k' ⊗[k] L) T (algebraMap L _ a) = algebraMap L T a := by
    change mu k L k' T (1 ⊗ₜ a) = _
    simp
  haveI : Module.Free (k' ⊗[k] L) Ω[k' ⊗[k] L⁄k'] := .of_equiv (KaehlerDifferential.tensorKaehlerEquiv k k' L (k' ⊗[k] L))
  have h1 := (Module.Flat.linearIndependent_one_tmul (S := k') hω).map'
    (KaehlerDifferential.tensorKaehlerEquivBase k k' L (k' ⊗[k] L)).toLinearMap (LinearEquiv.ker _)
  have h2 : LinearMap.ker ((KaehlerDifferential.map k' k' (k' ⊗[k] L) T).restrictScalars k') = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors (k' ⊗[k] L))
      (KaehlerDifferential.map k' k' (k' ⊗[k] L) T)).1 hx
    exact (smul_eq_zero.1 hs).resolve_left (nonZeroDivisors.coe_ne_zero s)
  have h3 (x : Ω[L⁄k]) : KaehlerDifferential.map k' k' (k' ⊗[k] L) T (KaehlerDifferential.map k k' L (k' ⊗[k] L) x) =
      KaehlerDifferential.map k k' L T x := by
    have hx : x ∈ Submodule.span L (Set.range (KaehlerDifferential.D k L)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D, hL]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul c x _ hx =>
      rw [map_smul, ← algebraMap_smul (k' ⊗[k] L) c, map_smul, hx, map_smul, ← algebraMap_smul T c,
        ← algebraMap_smul T (algebraMap L (k' ⊗[k] L) c), hL]
  convert h1.map' _ h2 using 1
  ext i
  simp [← h3]

theorem map_mem_regular {ω : Ω[L⁄k]} (hω : ω ∈ regular k L) : KaehlerDifferential.map k k' L T ω ∈ regular k' T := by
  simp only [regular, Submodule.mem_iInf] at hω ⊢
  intro w hw
  have h : ω ∈ Submodule.span k {ω | ∃ a ∈ w.comap (algebraMap L T), ∃ b ∈ w.comap (algebraMap L T),
      ω = a • KaehlerDifferential.D k L b} := by
    by_cases h : w.comap (algebraMap L T) = ⊤
    · rw [h]
      have hx : ω ∈ Submodule.span L (Set.range (KaehlerDifferential.D k L)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
      exact Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨_, trivial, b, trivial, rfl⟩
    · refine hω _ ⟨h, fun a => ?_⟩
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' T]
      exact hw.mem _
  clear hω
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact Submodule.subset_span ⟨_, ha, _, hb, by rw [map_smul, KaehlerDifferential.map_D, algebraMap_smul]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [← algebraMap_smul L c, map_smul, ← algebraMap_smul T, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k k' T, algebraMap_smul]
    exact Submodule.smul_mem _ _ hx

theorem IsLinearlyDisjointIn.genus_le (H : IsLinearlyDisjointIn k L k' T) (top : IntermediateField.adjoin k' (Set.range (algebraMap L T)) = ⊤) :
    genus k L ≤ genus k' T := by
  let b := Basis.ofVectorSpace k (regular k L)
  have h := H.kaehler top (b.linearIndependent.map' (regular k L).subtype (Submodule.ker_subtype _))
  unfold genus
  rw [← b.mk_eq_rank'']
  exact LinearIndependent.cardinal_le_rank (v := fun i => ⟨_, map_mem_regular (b i).2⟩)
    (LinearIndependent.of_comp (regular k' T).subtype h)

end SectionsAndComplements.FunctionField₂.ConstantExtensionPlaces
