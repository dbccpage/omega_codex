import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.CoordinateProjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.TwistedDifferences

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorOnFunctions Module
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem smul_cyclotomicCharPow (τ σ : padicInertiaSubgroup p) (k : ℤ) : τ • cyclotomicCharPow p σ k = cyclotomicCharPow p σ k :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix _ τ _

theorem inertia_inv_smul_smul₂ (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ⁻¹ • σ • x = x := inv_smul_smul σ x

theorem inertia_smul_sum {ι : Type} (s : Finset ι) (σ : padicInertiaSubgroup p) (g : ι → ℂ_[p]) :
    σ • ∑ i ∈ s, g i = ∑ i ∈ s, σ • g i :=
  map_sum (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) g s

theorem twisted_action_sum_weightVectors {X ι : Type} [Fintype ι] (a : padicInertiaSubgroup p → X → X) (H : Subgroup (padicInertiaSubgroup p))
    (w : ι → X → ℂ_[p]) (kw : ι → ℤ) (hw : ∀ i, WtA p a H (kw i) (w i))
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ H) (c : ι → ℂ_[p]) :
    (fun y => σ⁻¹ • (∑ i, c i • w i) (a σ y)) =
      ∑ i, (σ⁻¹ • c i * cyclotomicCharPow p σ (kw i)) • w i := by
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw _ σ hσ]
  rw [inertia_smul_sum]
  simp only [AbsoluteGrothendieck.SenOperatorOnFunctions.Top.inertia_smul_mul₃, inertia_inv_smul_smul₂, smul_cyclotomicCharPow]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem stableSubspaceWeightBasis_holds : StableSubspaceWeightBasis p := by
  intro X a H K E hfin hWS hst
  classical
  let S : Set (X → ℂ_[p]) := {f | ∃ k ∈ K, WtA p a H k f}
  let bE := Module.finBasis ℂ_[p] E
  have hT : ∀ i, ∃ T : Finset (X → ℂ_[p]), ↑T ⊆ S ∧
      (bE i : X → ℂ_[p]) ∈ Submodule.span ℂ_[p] (T : Set (X → ℂ_[p])) :=
    fun i => Submodule.mem_span_finite_of_mem_span (hWS (bE i).2)
  choose T hTS hTm using hT
  let T0 : Finset (X → ℂ_[p]) := Finset.univ.biUnion T
  have hE0 : E ≤ Submodule.span ℂ_[p] (T0 : Set (X → ℂ_[p])) := by
    intro x hx
    have hx' : (⟨x, hx⟩ : E) ∈ Submodule.span ℂ_[p] (Set.range bE) := by
      rw [bE.span_eq]; trivial
    have hmap := Submodule.mem_map_of_mem (f := E.subtype) hx'
    rw [← Submodule.span_image, ← Set.range_comp] at hmap
    refine Submodule.span_le.2 ?_ hmap
    rintro _ ⟨i, rfl⟩
    exact Submodule.span_mono (fun z hz => Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_coe.1 hz⟩)) (hTm i)
  obtain ⟨κ, ai, hai, hsp, hli⟩ :=
    exists_linearIndependent' ℂ_[p] (fun z : T0 => (z : X → ℂ_[p]))
  have : Finite κ := Finite.of_injective ai hai
  let _ : Fintype κ := Fintype.ofFinite κ
  let w : κ → X → ℂ_[p] := fun t => ((ai t : T0) : X → ℂ_[p])
  have hwS : ∀ t, ∃ k ∈ K, WtA p a H k (w t) := fun t => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (ai t).2
    exact hTS i hi
  choose kw hkK hkw using hwS
  have hEw : E ≤ Submodule.span ℂ_[p] (Set.range w) := by
    have hr : Set.range (fun z : T0 => (z : X → ℂ_[p])) = (T0 : Set (X → ℂ_[p])) := by
      ext z; simp
    refine hE0.trans (le_of_eq ?_)
    rw [← hr, ← hsp]
    rfl
  obtain ⟨γ, hγ⟩ := exists_linear_coords_of_le_span (w := w) hli E hEw
  have hγi : Function.Injective γ := fun x y h => Subtype.ext (by rw [← hγ x, ← hγ y, h])
  obtain ⟨κ2, hκ2, q, hπ⟩ := exists_bijective_coord_projection γ hγi
  let eπ := LinearEquiv.ofBijective _ hπ
  let u : κ2 → E := fun t => eπ.symm (Pi.single t 1)
  have hcoef : ∀ σ (hσ : σ ∈ H) (x : E),
      γ ⟨fun y => σ⁻¹ • (x : X → ℂ_[p]) (a σ y), hst σ hσ x x.2⟩ =
        fun i => σ⁻¹ • γ x i * cyclotomicCharPow p σ (kw i) := by
    intro σ hσ x
    apply coords_unique_of_linearIndependent (w := w) hli
    rw [hγ, ← twisted_action_sum_weightVectors p a H w kw hkw σ hσ (γ x), hγ x]
  have h1 : ∀ σ : padicInertiaSubgroup p, σ⁻¹ • (1 : ℂ_[p]) = 1 :=
    fun σ => map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ⁻¹)
  have heig : ∀ σ ∈ H, ∀ t, (fun y => σ⁻¹ • (u t : X → ℂ_[p]) (a σ y)) =
      cyclotomicCharPow p σ (kw (q t)) • (u t : X → ℂ_[p]) := by
    intro σ hσ t
    have hu : ∀ s, γ (u t) (q s) = (Pi.single t (1 : ℂ_[p]) : κ2 → ℂ_[p]) s := fun s => by
      have h0 := congrFun (eπ.apply_symm_apply (Pi.single t (1 : ℂ_[p]))) s
      exact h0
    have hS : (⟨_, hst σ hσ _ (u t).2⟩ : E) = cyclotomicCharPow p σ (kw (q t)) • u t := by
      apply hπ.1
      funext s
      show γ _ (q s) = γ (cyclotomicCharPow p σ (kw (q t)) • u t) (q s)
      rw [hcoef σ hσ (u t), map_smul]
      simp only [Pi.smul_apply, smul_eq_mul, hu]
      by_cases hs : s = t
      · subst hs; simp [h1]
      · simp [hs, AbsoluteGrothendieck.SenOperatorOnFunctions.Top.inertia_smul_zero]
    exact congrArg Subtype.val hS
  have hwt : ∀ t, WtA p a H (kw (q t)) (u t) := by
    intro t σ hσ y
    have h := congrFun (heig σ hσ t) y
    simp only [Pi.smul_apply, smul_eq_mul] at h
    calc (u t : X → ℂ_[p]) (a σ y) = σ • (σ⁻¹ • (u t : X → ℂ_[p]) (a σ y)) :=
          (smul_inv_smul σ _).symm
      _ = σ • (cyclotomicCharPow p σ (kw (q t)) * (u t : X → ℂ_[p]) y) := congrArg (fun z => σ • z) h
      _ = _ := by rw [AbsoluteGrothendieck.SenOperatorOnFunctions.Top.inertia_smul_mul₃, smul_cyclotomicCharPow]
  let bu := (Pi.basisFun ℂ_[p] κ2).map eπ.symm
  have hbu : ∀ t, bu t = u t := fun t => by simp [bu, u]
  let e := Fintype.equivFin κ2
  refine ⟨Fintype.card κ2, fun i => (u (e.symm i) : X → ℂ_[p]), fun i => kw (q (e.symm i)),
    fun i => ⟨hkK _, hwt _⟩, ?_, ?_⟩
  · have h2 := (bu.linearIndependent.map' E.subtype (Submodule.ker_subtype E)).comp e.symm
      e.symm.injective
    have h3 : ((E.subtype ∘ bu) ∘ e.symm) = fun i => (u (e.symm i) : X → ℂ_[p]) :=
      funext fun i => by simp [hbu]
    rw [h3] at h2
    exact h2
  · have hr : Set.range (fun i => (u (e.symm i) : X → ℂ_[p])) = E.subtype '' Set.range bu := by
      rw [← Set.range_comp]
      have h2 : (E.subtype ∘ bu) = fun t => (u t : X → ℂ_[p]) := funext fun t => by simp [hbu]
      rw [h2]
      exact e.symm.surjective.range_comp (fun t => (u t : X → ℂ_[p]))
    rw [hr, Submodule.span_image, bu.span_eq, Submodule.map_subtype_top]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
