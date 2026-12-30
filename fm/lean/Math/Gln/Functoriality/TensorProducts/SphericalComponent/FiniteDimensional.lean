import Gln.Functoriality.TensorProducts.ExactParameter.Defs
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac InducedModule.IsotypicModuleQuotient CompactSubgroupAverage
section fd
variable {G X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
theorem smoothVectors_eq_top {ρ : Representation ℂ G Y} (h : Smooth ρ) : SmV ρ = ⊤ :=
  eq_top_iff.2 fun y _ => show ∀ᶠ g in 𝓝 (1 : G), ρ g y = y from (h y).mem_nhds (by simp)
def lam (ρ : Representation ℂ G Y) {C L : Subgroup G} (hC : IsCompact (C : Set G)) (g : G) : fx ρ L →ₗ[ℂ] fx ρ C where
  toFun y := ⟨av ρ hC (ρ g y), fun c hc => apply_av_of_mem hC _ hc⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' a b := Subtype.ext (by simp)
theorem lam_ap (ρ : Representation ℂ G Y) {C L : Subgroup G} (hC : IsCompact (C : Set G)) (g : G) (y : fx ρ L) :
    ((lam ρ (L := L) hC g y : fx ρ C) : Y) = av ρ hC (ρ g y) := rfl
end fd
theorem fd : IdempotentOperatorsFiniteSpan := by
  intro G X Y _ _ _ _ _ _ _ τ ρ C L hC hL I hρ fC fL hI
  have tY : SmV ρ = ⊤ := smoothVectors_eq_top hρ
  set 𝒥 : Set (Y →ₗ[ℂ] X) := {j | ∀ g y, j (ρ g y) = τ g (j y)} with h𝒥
  have jsm : ∀ j ∈ 𝒥, ∀ y, j y ∈ SmV τ := fun j hj y => by
    have : ∀ᶠ g in 𝓝 (1 : G), ρ g y = y := (tY ▸ Submodule.mem_top : y ∈ SmV ρ)
    exact this.mono fun g e => by rw [← hj g y, e]
  have jav : ∀ j ∈ 𝒥, ∀ {D : Subgroup G} (hD : IsCompact (D : Set G)) (y), j (av ρ hD y) = av τ hD (j y) :=
    fun j hj D hD y => map_compactAverage_of_equivariant hD (A := ⊤) (linOn_lin ⊤ j) (fun c _ a _ => trivial) (by rw [tY])
      (fun a _ => jsm j hj a) (fun c _ a _ => hj c a) trivial
  have := fC; have := fL
  have hfin : (Submodule.span ℂ (Set.range (lam ρ (L := L) hC))).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfin
  obtain ⟨t, -, tf, hte⟩ := Set.Finite.exists_subset_finite_image_eq s'.finite_toSet (by rwa [← Set.image_univ] at hs')
  refine ⟨tf.toFinset, fun g => ?_⟩
  have hg : lam ρ (L := L) hC g ∈ Submodule.span ℂ (lam ρ hC '' t) := by
    rw [hte, ← e]; exact Submodule.subset_span ⟨g, rfl⟩
  obtain ⟨l, hl, hle⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 hg
  refine ⟨fun x => l x, ?_⟩
  have key : ∀ y (hy : y ∈ fx ρ L), av ρ hC (ρ g y) = ∑ x ∈ tf.toFinset, l x • av ρ hC (ρ x y) := fun y hy => by
    have h1 := congrArg (fun F : fx ρ L →ₗ[ℂ] fx ρ C => ((F ⟨y, hy⟩ : fx ρ C) : Y)) hle
    simp only [Finsupp.linearCombination_apply] at h1
    rw [Finsupp.sum_of_support_subset l (fun x hx => tf.mem_toFinset.2 (hl (Finset.mem_coe.2 hx)))
      (fun i a => a • lam ρ (L := L) hC i) (fun i _ => zero_smul ℂ _)] at h1
    rw [LinearMap.sum_apply, Submodule.coe_sum] at h1
    simp only [LinearMap.smul_apply, Submodule.coe_smul, lam_ap] at h1
    exact h1.symm
  set Λ : X →ₗ[ℂ] X := av τ hC ∘ₗ τ g - ∑ x ∈ tf.toFinset, l x • (av τ hC ∘ₗ τ x) with hΛ
  have ΛS : Submodule.span ℂ {z | ∃ j ∈ 𝒥, ∃ y ∈ fx ρ L, z = j y} ≤ LinearMap.ker Λ := Submodule.span_le.2 (by
    rintro _ ⟨j, hj, y, hy, rfl⟩
    have e1 : ∀ x, av τ hC (τ x (j y)) = j (av ρ hC (ρ x y)) := fun x => by rw [← hj, jav j hj]
    show Λ (j y) = 0
    rw [hΛ, LinearMap.sub_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, e1, key y hy, map_sum, map_smul, sub_self])
  have Ism : I ≤ SmV τ := hI.trans (Submodule.span_le.2 (by rintro _ ⟨j, hj, y, rfl⟩; exact jsm j hj y))
  intro φ hφ hfix
  have m : φ ∈ Submodule.span ℂ {z | ∃ j ∈ 𝒥, ∃ y ∈ fx ρ L, z = j y} := by
    rw [← compactAverage_eq_self_of_fixed hL (Ism hφ) hfix]
    have : (Submodule.span ℂ {x | ∃ j : Y →ₗ[ℂ] X, (∀ g y, j (ρ g y) = τ g (j y)) ∧ ∃ y, x = j y}).map (av τ hL) ≤
        Submodule.span ℂ {z | ∃ j ∈ 𝒥, ∃ y ∈ fx ρ L, z = j y} := by
      rw [Submodule.map_span_le]
      rintro _ ⟨j, hj, y, rfl⟩
      exact Submodule.subset_span ⟨j, hj, av ρ hL y, fun c hc => apply_av_of_mem hL _ hc, (jav j hj hL y).symm⟩
    exact this ⟨φ, hI hφ, rfl⟩
  have := ΛS m
  rw [LinearMap.mem_ker, hΛ, LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero] at this
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply] using this
end FontaineMazurTheory
