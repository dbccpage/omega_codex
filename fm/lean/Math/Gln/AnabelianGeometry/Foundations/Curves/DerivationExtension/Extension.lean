import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.UnitVectors
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExtension.RationalSpan

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derivationDescent_drE : PadicSections.G.DerivationDescentParts.DrE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L D δ X hD hL h0 hX hX0 hK a ha
  have hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0 :=
    fun π n a x hx h0 => placeDivisorFirstStatement_holds p K k Ω hp hU C hC L π n a x hx h0
  obtain ⟨s, hs, hb, hsp⟩ := PadicSections.G.RationalBasisExistence.basis_exists C hC
  have hs0 : s ⊆ (C.F₀ : Set C.F) := fun x hx => (hs hx).2
  haveI : FiniteDimensional Ω (C.RiemannRochProductSpace X) := by
    haveI := ((hC.2.1).1 (C.nInf (3 * C.g))).1
    exact Submodule.finiteDimensional_of_le (PadicSections.G.RationalBasisExistence.UX_le_riemannRochSpace C X)
  have hUs : C.RiemannRochProductSpace X ≤ Submodule.span Ω (Set.range ((↑) : s → C.F)) := by
    rw [hsp]; exact PadicSections.G.RationalBasisExistence.UX_le_riemannRochSpace C X
  obtain ⟨T, hT, ai, hbij⟩ := PadicSections.G.EchelonPivots.pivots (PadicSections.G.CoordinateSeparation.coordinateFunctional₂ hb (C.RiemannRochProductSpace X) hUs)
    (PadicSections.G.CoordinateSeparation.eq_zero_of_crd_eq_zero hb (C.RiemannRochProductSpace X) hUs)
  set ψ : C.RiemannRochProductSpace X →ₗ[Ω] (T → Ω) :=
    LinearMap.pi fun t => PadicSections.G.CoordinateSeparation.coordinateFunctional₂ hb (C.RiemannRochProductSpace X) hUs (ai t) with hψ
  have hψapp : ∀ (u : C.RiemannRochProductSpace X) t, ψ u t = hb.repr ⟨u, hUs u.2⟩ (ai t) := fun u t => rfl
  let W : Set (C.RiemannRochProductSpace X) := {u | (u : C.F) ∈ C.FunctionSubfieldOver L}
  have himg : (C.RiemannRochProductSpace X).subtype '' W = {f | f ∈ C.RiemannRochProductSpace X ∧ f ∈ C.FunctionSubfieldOver L} := by
    ext f
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨f, h1⟩, h2, rfl⟩
  have hspanW : ∀ z : C.RiemannRochProductSpace X, z ∈ Submodule.span Ω W := by
    intro z
    have h1 := le_span_functionsOver p K k Ω hp hU C hC L X hX z.2
    rw [← himg, ← Submodule.map_span] at h1
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.1 h1
    rwa [show w = z from Subtype.ext hwz] at hw
  have hWL : ∀ x ∈ W, ∀ t, ψ x t ∈ L := fun x hx t => by
    rw [hψapp]; exact (coord_mem_of_mem_span C L hLD hs0 hb hx (hUs x.2)).2 (ai t)
  have hW : ∀ y, ∃ z ∈ Submodule.span Ω W, ψ z = y := fun y =>
    let ⟨z, hz⟩ := hbij.2 y; ⟨z, hspanW z, hz⟩
  set L₀ := DerivationKernelField C hC L D δ hD hL h0 with hL₀
  have hyt : ∀ t, ∃ y : C.RiemannRochProductSpace X, (y : C.F) ∈ PadicSections.G.CoordinateSeparation.FbG hb L₀ ∧
      ψ y = fun t' => if t = t' then 1 else 0 := by
    intro t
    obtain ⟨n, c, x, hxW, hψx⟩ := exists_combination_eq_of_span L W ψ hW hWL (fun t' => if t = t' then 1 else 0)
    set y := ∑ j, (c j : Ω) • x j with hy
    have hψy : ψ y = fun t' => if t = t' then 1 else 0 := by
      rw [hψx]; funext t'; split_ifs <;> simp
    have hyL : (y : C.F) ∈ C.FunctionSubfieldOver L := by
      rw [hy, Submodule.coe_sum]
      refine Subfield.sum_mem _ fun j _ => ?_
      rw [Submodule.coe_smul, Algebra.smul_def]
      exact mul_mem (Subfield.subset_closure (Or.inr ⟨c j, (c j).2, rfl⟩)) (hxW j)
    have hyFb := coord_mem_of_mem_span C L hLD hs0 hb hyL (hUs y.2)
    obtain ⟨-, hδs, hδrep⟩ := repr_derivation_eq C L D δ hD hL h0 hs0 hb hyFb
    have hδU : δ y ∈ C.RiemannRochProductSpace X := hK _ y.2 hyL
    have hψδ : ψ ⟨δ y, hδU⟩ = 0 := by
      funext t'
      rw [hψapp, Pi.zero_apply]
      change hb.repr ⟨δ y, hδs⟩ (ai t') = 0
      rw [hδrep]
      have h2 := congrFun hψy t'
      rw [hψapp] at h2
      change hb.repr ⟨(y : C.F), hyFb.1⟩ (ai t') = _ at h2
      rw [h2]
      split_ifs
      · exact derivationOn_map_one hD
      · exact derOn_map_zero hD
    have hδ0 : δ y = 0 := by
      have h3 := hbij.1 (hψδ.trans (map_zero ψ).symm)
      exact congrArg Subtype.val h3
    have hrep0 : hb.repr ⟨δ y, hδs⟩ = 0 := by
      rw [show (⟨δ y, hδs⟩ : Submodule.span Ω (Set.range ((↑) : s → C.F))) = 0 from
        Subtype.ext hδ0, map_zero]
    refine ⟨y, ⟨hUs y.2, fun i => ?_⟩, hψy⟩
    rw [hL₀, mem_derivationKernelField]
    refine ⟨hyFb.2 i, ?_⟩
    have h4 := hδrep i
    rw [hrep0, Finsupp.zero_apply] at h4
    exact h4.symm
  choose y hyFb hψy using hyt
  have hspanY : ∀ z : C.RiemannRochProductSpace X, z ∈ Submodule.span Ω (Set.range y) := by
    intro z
    have hz : z = ∑ t, ψ z t • y t := by
      apply hbij.1
      rw [map_sum]
      funext t'
      simp only [map_smul, hψy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hz]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hUX : C.RiemannRochProductSpace X = Submodule.span Ω ((C.RiemannRochProductSpace X : Set C.F) ∩ C.RationalRiemannRochSpan L₀) := by
    rw [PadicSections.G.RationalBasisExistence.Fb_eq_FbG C hC hs hb hsp L₀]
    apply le_antisymm
    · intro f hf
      have h2 := Submodule.mem_map_of_mem (f := (C.RiemannRochProductSpace X).subtype) (hspanY ⟨f, hf⟩)
      rw [Submodule.map_span] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨(y t).2, hyFb t⟩
    · exact Submodule.span_le.2 Set.inter_subset_left
  have hle := ((curveWithFormSixthStatement_holds p K k Ω hp hU C hC L₀ X hX0).2).2 hUX
  exact ((mem_derivationKernelField C hC L D δ hD hL h0 a).1 (hle ha)).2

end PadicSections.G.Mv
